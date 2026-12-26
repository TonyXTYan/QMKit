"""Perturbation theory on both Python tracks: against the matrix itself, textbook series and what the coefficients have to obey."""

import math

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

FAST = settings(max_examples=25, deadline=None)


def random_pair(seed, n, levels=None):
    """H0 with these levels in a random basis, and V."""
    rng = np.random.default_rng(seed)
    draw = lambda: rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    levels = np.arange(n) + rng.uniform(-0.2, 0.2, n) if levels is None else np.array(levels, dtype=float)
    turn = np.linalg.qr(draw())[0]
    push = draw()
    V = push + push.conj().T
    return turn @ np.diag(levels) @ turn.conj().T, V / np.linalg.norm(V, 2)


@FAST
@given(st.integers(0, 2**31 - 1), st.integers(2, 6), st.integers(1, 5))
def test_each_order_closes_in_on_the_matrix(qm, seed, n, order):
    H0, V = random_pair(seed, n)
    level = seed % n
    series = qm.perturb.expand(H0, V, level, order)
    off = []
    for s in (0.04, 0.02):
        got, want = series.at(s), qm.matrix.eigh(H0 + s * V)
        off.append((abs(got["values"][0] - want["values"][level]), 1 - abs(np.vdot(got["vectors"][:, 0], want["vectors"][:, level]))))
    # ‖V‖ = 1 and the levels are 0.6 apart or more, so each order brings in at most a factor of 4·0.04/0.6.
    assert off[0][0] < 2 * (4 * 0.04 / 0.6) ** (order + 1) and off[1][0] < 2 * (4 * 0.02 / 0.6) ** (order + 1)
    assert off[0][1] < 2 * (4 * 0.04 / 0.6) ** (2 * order + 2) and abs(np.linalg.norm(got["vectors"][:, 0]) - 1) < 1e-13


@FAST
@given(st.integers(0, 2**31 - 1), st.sampled_from([(0.0, 0.0), (0.0, 0.03), (0.03, 0.03)]))
def test_equal_and_nearly_equal_levels_go_together(qm, seed, near):
    H0, V = random_pair(seed, 6, [-1.2, 0.0, near[0], near[1], 1.1, 2.3])
    series = qm.perturb.expand(H0, V, 1, 8, 0.05)
    assert list(series.levels) == [1, 2, 3] and series.order == 8 and np.shape(series.h) == (9, 3, 3) and np.shape(series.states) == (9, 6, 3)
    assert np.max(np.abs(series.h - np.conj(np.swapaxes(series.h, 1, 2)))) < 1e-13
    # The columns are orthonormal in every order: Σ_j U_j† U_{k−j} is 1 for k = 0 and 0 after.
    for k in range(9):
        total = sum(np.conj(series.states[j]).T @ series.states[k - j] for j in range(k + 1))
        assert np.max(np.abs(total - (np.eye(3) if k == 0 else 0))) < 1e-9 * max(1, np.max(np.abs(series.states)))**2
    # And (H0 + sV) U(s) = U(s) h(s), order by order.
    for k in range(9):
        left = H0 @ series.states[k] + (V @ series.states[k - 1] if k else 0)
        assert np.max(np.abs(left - sum(series.states[j] @ series.h[k - j] for j in range(k + 1)))) < 1e-9 * max(1, np.max(np.abs(series.states))) ** 2
    got, want = series.at(0.04), qm.matrix.eigh(H0 + 0.04 * V)
    assert np.max(np.abs(got["values"] - want["values"][1:4])) < 1e-6
    assert np.allclose(np.abs(np.sum(np.conj(got["vectors"]) * want["vectors"][:, 1:4], axis=0)), 1, atol=1e-6)


def test_textbook_series(qm):
    expand = qm.perturb.expand
    # Two levels: ½ − √(¼ + s²v²) = −s²v² + s⁴v⁴ − 2s⁶v⁶ + 5s⁸v⁸.
    assert np.allclose(expand(np.diag([0, 1]), [[0, 0.5], [0.5, 0]], 0, 8).energies, [0, 0, -1 / 4, 0, 1 / 16, 0, -2 / 64, 0, 5 / 256], atol=1e-15)
    # An oscillator with x⁴: Bender and Wu's numbers, ours ħ = m = ω = 1, so ¾, −21/8, 333/16, …. States up to 40 are more than order 5 can reach.
    a = qm.fock.lower(41).real
    x = (a + a.T) / math.sqrt(2)
    H0 = np.diag(np.arange(41) + 0.5)
    far = expand(H0[:36, :36], np.linalg.matrix_power(x, 4)[:36, :36], 0, 5).energies
    assert np.allclose(far, [0.5, 3 / 4, -21 / 8, 333 / 16, -30885 / 128, 916731 / 256], rtol=1e-12)
    # A steady force only moves an oscillator: −s²/2 in every level, and nothing after it.
    for level in (0, 3):
        tilted = expand(H0, x, level, 12).energies
        assert abs(tilted[2] + 0.5) < 1e-13 and np.max(np.abs(np.delete(tilted, [0, 2]))) < 1e-12
    # A box with a tilt: the first order vanishes, and the second is the known (15 − π²)/(24π⁴) of a unit force, m and ħ at 1 and L at 1, with the sign of a pull.
    n = np.arange(1, 121)
    odd = (n[:, None] + n) % 2 == 1
    with np.errstate(divide="ignore", invalid="ignore"):
        between = np.where(odd, -8 * n[:, None] * n / (math.pi**2 * (n[:, None] ** 2.0 - n**2) ** 2), 0.0)
    box = expand(np.diag((n * math.pi) ** 2 / 2), between, 0, 3).energies
    assert abs(box[1]) < 1e-15 and math.isclose(box[2], -(15 - math.pi**2) / (24 * math.pi**4), rel_tol=1e-9) and abs(box[3]) < 1e-15


@FAST
@given(st.integers(0, 2**31 - 1), st.integers(2, 6))
def test_what_mixes_in(qm, seed, n):
    H0, V = random_pair(seed, n)
    level = seed % n
    out, series = qm.perturb.mixing(H0, V, level), qm.perturb.expand(H0, V, level)
    assert list(out["levels"]) == [k for k in range(n) if k != level]
    assert math.isclose(np.sum(out["parts"]), series.energies[2], rel_tol=1e-9, abs_tol=1e-12)
    states = qm.matrix.eigh(H0)["vectors"]
    assert np.allclose(states[:, out["levels"]] @ out["amplitudes"], series.states[1][:, 0], atol=1e-12)
    if level == 0:
        assert np.all(out["parts"] <= 0)   # the lowest level is pushed down
    # Twice the V is half the strength.
    double = qm.perturb.expand(H0, 2 * V, level, 4)
    assert np.allclose(double.energies, qm.perturb.expand(H0, V, level, 4).energies * 2.0 ** np.arange(5), rtol=1e-9, atol=1e-11)


def test_how_far_a_series_reaches(qm):
    radius = qm.perturb.radius
    for seed in range(12):
        H0, V = random_pair(seed, 5)
        out = radius(qm.perturb.expand(H0, V, seed % 5, 80).energies)
        # At that complex strength two levels of the matrix meet, or all but. Near a square root they are 2√(off) apart, so the check is on the square.
        e = np.linalg.eigvals(H0 + out["radius"] * np.exp(1j * out["angle"]) * V)
        gaps = np.abs(np.subtract.outer(e, e))[np.triu_indices(5, 1)]
        assert np.min(gaps) ** 2 < 0.03 and out["error"] < 0.05 * out["radius"]
    # Where V moves the levels and does not mix them, the series ends and holds for every strength.
    assert radius(qm.perturb.expand(np.diag([0, 1, 3]), np.diag([1, 2, 2]), 1, 20).energies) == {"radius": math.inf, "angle": 0.0, "error": 0.0}
    # One singular point on the real line, on either side.
    k = np.arange(41)
    for way, angle in ((1, 0.0), (-1, math.pi)):
        out = radius(np.r_[0, (way / 0.7) ** k[1:] / k[1:] ** 1.5])
        assert math.isclose(out["radius"], 0.7, rel_tol=1e-9) and math.isclose(out["angle"], angle, abs_tol=1e-6)


def test_perturb_refuses_bad_input(qm):
    p, H0, V = qm.perturb, np.diag([0.0, 1.0, 1.0]), np.ones((3, 3))
    fine = p.expand(H0, V, 0)
    for bad in (lambda: p.expand([[0, 1], [0, 0]], np.eye(2), 0), lambda: p.expand(H0, [[0, 1, 0], [0, 0, 0], [0, 0, 0]], 0), lambda: p.expand(H0, np.eye(2), 0),
                lambda: p.expand(H0, V, 3), lambda: p.expand(H0, V, -1), lambda: p.expand(H0, V, 0.5), lambda: p.expand(H0, V, 0, -1), lambda: p.expand(H0, V, 0, 201),
                lambda: p.expand(H0, V, 0, 2, -1.0), lambda: p.expand(H0, V, 0, 2, math.nan), lambda: p.expand(H0, 1e200 * V, 0, 4),
                lambda: fine.at(math.inf), lambda: fine.at(0.1, 3), lambda: fine.at(0.1, -1), lambda: p.mixing(H0, V, 1), lambda: p.mixing(H0, V, 3),
                lambda: p.radius([1.0] * 8), lambda: p.radius([1.0] * 9 + [math.nan])):
        with pytest.raises(ValueError):
            bad()
