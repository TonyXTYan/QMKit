"""Properties that hold on every track: transforms, solvers and evolution checked against closed forms."""

import cmath
import itertools
import math

import numpy as np
import pytest
from hypothesis import given, settings
from hypothesis import strategies as st

FAST = settings(max_examples=25, deadline=None)


# --- grid and transforms --------------------------------------------------------------------------------------------------
@pytest.mark.parametrize("n", [64, 100, 101, 128])
def test_grid_axes(qm, n):
    g = qm.Grid.periodic(n, 10.0, center=1.0)
    assert np.allclose(np.diff(g.x), g.dx) and math.isclose(g.x[0], 1.0 - 5.0)
    assert np.allclose(np.diff(g.k), 2 * math.pi / 10.0) and g.k[n // 2] == 0.0
    d = qm.Grid.dirichlet(n, -1.0, 2.0)
    assert math.isclose(d.dx, 3.0 / (n + 1)) and math.isclose(d.x[0], -1.0 + d.dx) and math.isclose(d.x[-1], 2.0 - d.dx)


def test_integral_of_a_complex_function(qm):
    # The sum of ψe^{−ikx} over x is the wavefunction's transform at k, with a real and an imaginary part.
    gx, gy = qm.Grid.periodic(96, 30.0), qm.Grid.periodic(64, 24.0)
    fx, fy = qm.packets.free_gaussian(1.3, 0.9, 0.8), qm.packets.free_gaussian(1.1, -0.4, -0.6)
    want = [math.sqrt(2 * math.pi) * complex(f.phi(0.5)) for f in (fx, fy)]
    psi = fx.psi(gx.x) * np.exp(-0.5j * gx.x)
    assert abs(want[0].imag) > 0.2 and abs(gx.integrate(psi) - want[0]) < 1e-12
    assert abs(gx.integrate(list(psi)) - want[0]) < 1e-12
    assert not isinstance(gx.integrate(np.real(psi)), complex) and math.isclose(gx.integrate(np.real(psi)), want[0].real, rel_tol=1e-12)
    assert abs(gx.overlap(psi, 2j * psi) - 2j) < 1e-12
    g = qm.Grid2D.periodic((96, 64), (30.0, 24.0))
    assert abs(g.integrate(g.product(psi, fy.psi(gy.x) * np.exp(-0.5j * gy.x))) - want[0] * want[1]) < 1e-12
    for grid, bad in ((gx, psi[1:]), (gx, np.ones(97)), (gx, np.ones((96, 1))), (qm.Grid.dirichlet(10, 0, 1), np.ones(9)), (g, psi)):
        with pytest.raises(ValueError):
            grid.integrate(bad)


@FAST
@given(st.integers(8, 300), st.floats(0.5, 50), st.floats(-5, 5), st.integers(0, 2**31 - 1))
def test_transform_parseval_and_round_trip(qm, n, length, center, seed):
    g = qm.Grid.periodic(n, length, center)
    rng = np.random.default_rng(seed)
    psi = rng.normal(size=n) + 1j * rng.normal(size=n)
    phi = np.asarray(g.to_k(psi))
    assert math.isclose(np.sum(abs(phi) ** 2) * g.dk, np.sum(abs(psi) ** 2) * g.dx, rel_tol=1e-12)
    assert np.allclose(np.asarray(g.from_k(phi)), psi, atol=1e-12 * np.max(abs(psi)))


@pytest.mark.parametrize("n", [256, 255])
def test_transform_matches_gaussian_closed_form(qm, n):
    g = qm.Grid.periodic(n, 40.0, center=0.7)
    pk = qm.packets.free_gaussian(1.3, x0=0.9, k0=1.5)
    phi = np.asarray(g.to_k(pk.psi(g.x)))
    assert np.max(abs(phi - pk.phi(g.k))) < 1e-12
    m = g.moments_k(phi)
    assert math.isclose(m["mean"], 1.5, rel_tol=1e-10) and math.isclose(m["sigma"], pk.sigma_k, rel_tol=1e-10)


def test_moments_and_overlap(qm):
    g = qm.Grid.periodic(512, 60.0)
    pk = qm.packets.free_gaussian(2.0, x0=-3.0, k0=0.5)
    m = g.moments(pk.psi(g.x))
    assert math.isclose(m["norm"], 1, rel_tol=1e-12) and math.isclose(m["mean"], -3, rel_tol=1e-12)
    assert math.isclose(m["sigma"], 2.0, rel_tol=1e-12)
    w = qm.wells.infinite(3.0)
    d = qm.Grid.dirichlet(400, 0.0, 3.0)
    assert abs(g.overlap(pk.psi(g.x), pk.psi(g.x)) - 1) < 1e-12
    assert abs(d.overlap(w.psi(1, d.x), w.psi(2, d.x))) < 1e-12
    assert math.isclose(d.norm(w.psi(3, d.x)), 1, rel_tol=1e-12)


# --- wells ------------------------------------------------------------------------------------------------------------
def test_infinite_well_matches_its_own_quadrature(qm):
    w = qm.wells.infinite(2.0, m=0.5, hbar=1.5)
    d = qm.Grid.dirichlet(4000, 0.0, 2.0)
    for n in (1, 2, 5):
        m = d.moments(w.psi(n, d.x))
        assert math.isclose(m["mean"], w.mean_x(n), rel_tol=1e-9)
        assert math.isclose(m["sigma"], w.sigma_x(n), rel_tol=1e-6)
    assert math.isclose(d.integrate(w.psi(1, d.x) * d.x * w.psi(2, d.x)), w.x_matrix(1, 2), rel_tol=1e-6)


@FAST
@given(st.floats(0.05, 200), st.floats(0.1, 5), st.floats(0.2, 3), st.floats(0.5, 2))
def test_finite_well_states(qm, V0, a, m, hbar):
    w = qm.wells.finite(V0, a, m=m, hbar=hbar)
    states = w.bound_states()
    assert len(states) == w.count == math.ceil(2 * w.gamma0 / math.pi) >= 1
    for s in states:
        assert -V0 < s["E"] < 0
        assert s["parity"] == ("even" if s["n"] % 2 else "odd")
        # The matching condition, in the form the oracle uses rather than the γ form.
        l, kap = s["l"], s["kappa"]
        resid = l * math.sin(l * a) - kap * math.cos(l * a) if s["parity"] == "even" else l * math.cos(l * a) + kap * math.sin(l * a)
        assert abs(resid) < 1e-9 * (l + kap + 1)
    energies = [s["E"] for s in states]
    assert energies == sorted(energies)


def test_finite_well_that_hardly_holds(qm):
    # E is then −2(V0 a)² for m = ħ = 1, far smaller than V0: it has to keep its digits.
    for V0 in (1e-4, 1e-8, 1e-12, 1e-16, 1e-20):
        w = qm.wells.finite(V0, 1.0)
        assert w.count == 1 and w.energy(1) == pytest.approx(-2 * V0**2, rel=4 * V0 + 1e-13)
        assert w.psi(1, 0.0) == pytest.approx(math.sqrt(2 * V0), rel=4 * V0 + 1e-13)


def test_finite_well_where_a_level_just_fits(qm):
    # The root is then a quarter turn or more to the last digit, where a tangent may have either sign.
    for quarters in range(1, 7):
        for more in (0, 1e-16, 2.3e-16, 1e-15, 1e-12):
            w = qm.wells.finite((quarters * math.pi / 2) ** 2 / 2 * (1 + more), 1.0)
            assert all(s["kappa"] > 0 and s["E"] < 0 for s in w.bound_states()) and np.all(np.isfinite(w.psi(w.count, np.array([0.0, 0.5, 4.0]))))


def test_finite_well_psi_normalised_and_orthogonal(qm):
    w = qm.wells.finite(20.0, 1.0)
    d = qm.Grid.dirichlet(60000, -80.0, 80.0)   # the top state is barely bound: κ ≈ 0.23
    psis = [np.asarray(w.psi(n, d.x)) for n in range(1, w.count + 1)]
    for i, a in enumerate(psis):
        for j, b in enumerate(psis):
            assert abs(d.integrate(a * b) - (i == j)) < 1e-6


def test_deep_finite_well_approaches_infinite(qm):
    a, V0 = 1.0, 1e6
    fin, inf = qm.wells.finite(V0, a), qm.wells.infinite(2 * a)
    for n in (1, 2, 3):
        assert math.isclose(fin.energy(n) + V0, inf.energy(n), rel_tol=3e-3)


# --- scattering ----------------------------------------------------------------------------------------------------------
@FAST
@given(st.floats(0.1, 20), st.floats(0.05, 3), st.floats(0.01, 40))
def test_barrier_and_well_against_piecewise(qm, V0, a, E):
    b = qm.scatter.barrier(V0, a)
    s = qm.scatter.piecewise([0, a], [0, V0, 0]).solve(E)
    assert math.isclose(s.T, b.T(E), rel_tol=1e-9, abs_tol=1e-300) and math.isclose(s.T + s.R, 1, rel_tol=1e-9)
    w = qm.scatter.well(V0, a)
    s = qm.scatter.piecewise([-a, a], [0, -V0, 0]).solve(E)
    assert math.isclose(s.T, w.T(E), rel_tol=1e-9) and math.isclose(w.T(E) + w.R(E), 1, rel_tol=1e-12)


@FAST
@given(st.floats(-10, 10), st.floats(0.01, 30))
def test_step_against_piecewise(qm, V0, E):
    s = qm.scatter.piecewise([0.0], [0, V0]).solve(E)
    assert math.isclose(s.T, qm.scatter.step(V0).T(E), rel_tol=1e-9, abs_tol=1e-15)
    assert math.isclose(s.T + s.R, 1, rel_tol=1e-9)


def test_piecewise_psi_is_continuous_and_solves_tise(qm):
    edges, V, E = [-1.0, 0.0, 0.7], [0.0, -2.0, 3.0, 0.5], 1.4
    sol = qm.scatter.piecewise(edges, V).solve(E)
    for e in edges:
        lo, hi = sol.psi(e - 1e-9), sol.psi(e + 1e-9)
        assert abs(lo - hi) < 1e-7
    h = 1e-4
    for x, v in [(-3.0, 0.0), (-0.5, -2.0), (0.35, 3.0), (2.0, 0.5)]:
        d2 = (sol.psi(x + h) - 2 * sol.psi(x) + sol.psi(x - h)) / h**2
        assert abs(-0.5 * d2 + (v - E) * sol.psi(x)) < 1e-5
    assert abs(sol.psi(edges[0]) - (1 + sol.r)) < 1e-12 and abs(sol.psi(edges[-1]) - sol.t) < 1e-12
    arr = np.asarray(sol.psi(np.array([-2.0, 0.3, 5.0])))
    assert arr.shape == (3,)


def test_scatter_errors(qm):
    with pytest.raises(ValueError):
        qm.scatter.well(1.0, 1.0).T(0.0)
    with pytest.raises(ValueError):
        qm.scatter.piecewise([0.0, 1.0], [0.0, 1.0])


# --- packets, Fourier, superpositions --------------------------------------------------------------------------------------
@FAST
@given(st.floats(0.2, 3), st.floats(-3, 3), st.floats(-3, 3), st.floats(0, 4))
def test_gaussian_moments_follow_closed_form(qm, s0, x0, k0, t):
    pk = qm.packets.free_gaussian(s0, x0, k0)
    L = 24 * pk.sigma(t) + 2 * abs(pk.mean_x(t))
    g = qm.Grid.periodic(2048, L)
    m = g.moments(pk.psi(g.x, t))
    assert math.isclose(m["norm"], 1, rel_tol=1e-9)
    assert math.isclose(m["mean"], pk.mean_x(t), rel_tol=1e-8, abs_tol=1e-8)
    assert math.isclose(m["sigma"], pk.sigma(t), rel_tol=1e-8)


def test_box_series_merges_into_transform(qm):
    b = qm.fourier.box(1.0)
    # Σ|c_n|² = 1 for the normalised box, for any period that covers it.
    for L in (2.0, 5.0, 40.0):
        total = sum(b.series_coeff(n, L) ** 2 for n in range(-4000, 4001))
        assert abs(total - 1) < 2e-3 * L / 40 + 1e-4
    with pytest.raises(ValueError):
        b.series_coeff(1, 1.0)


def test_superposition_example(qm):
    w = qm.wells.infinite(1.0)
    s = qm.superpose(w, [1, 2**0.5])
    E1 = w.energy(1)
    assert np.allclose(s.probabilities, [1 / 3, 2 / 3])
    assert math.isclose(s.mean_energy, 3 * E1) and math.isclose(s.delta_energy, math.sqrt(2) * E1)
    T = s.beat_period(1, 2)
    for t in (0.0, 0.3 * T, T):
        want = 0.5 - 32 * math.sqrt(2) / (27 * math.pi**2) * math.cos(2 * math.pi * t / T)
        assert math.isclose(s.mean_x(t), want, rel_tol=1e-12)
    d = qm.Grid.dirichlet(3000, 0.0, 1.0)
    assert math.isclose(d.integrate(np.asarray(s.density(d.x, 0.123))), 1, rel_tol=1e-9)
    assert math.isclose(d.moments(s.psi(d.x, 0.3 * T))["mean"], s.mean_x(0.3 * T), rel_tol=1e-6)


def test_superposition_on_finite_well(qm):
    w = qm.wells.finite(10.0, 1.0)
    s = qm.superpose(w, [1, 1j])
    assert math.isclose(s.mean_energy, (w.energy(1) + w.energy(2)) / 2)
    with pytest.raises(ValueError):
        s.mean_x(0.0)
    with pytest.raises(ValueError):
        qm.superpose(w, [0, 0])


# --- solvers ---------------------------------------------------------------------------------------------------------------
def test_eigen_infinite_well_converges_at_second_order(qm):
    w = qm.wells.infinite(1.0)
    errs = []
    for n in (99, 199, 399):
        d = qm.Grid.dirichlet(n, 0.0, 1.0)
        r = qm.solve1d.eigen(np.zeros(n), d, count=3)
        errs.append(abs(r["energies"][2] - w.energy(3)))
        for i, psi in enumerate(r["states"], 1):
            assert math.isclose(np.sum(np.asarray(psi) ** 2) * d.dx, 1, rel_tol=1e-12)
            assert np.max(abs(np.asarray(psi) - w.psi(i, d.x))) < 0.05
    assert 3.8 < errs[0] / errs[1] < 4.2 and 3.8 < errs[1] / errs[2] < 4.2


def test_eigen_finite_well(qm):
    w = qm.wells.finite(10.0, 1.0)
    d = qm.Grid.dirichlet(1999, -8.0, 8.0)
    V = np.where(np.abs(d.x) < 1.0, -10.0, 0.0)
    r = qm.solve1d.eigen(V, d, count=w.count)
    for E, s in zip(r["energies"], w.bound_states()):
        assert abs(E - s["E"]) < 0.05      # first order: the step in V sits between grid points


def test_eigen_harmonic_oscillator(qm):
    d = qm.Grid.dirichlet(1500, -10.0, 10.0)
    r = qm.solve1d.eigen(0.5 * np.asarray(d.x) ** 2, d, count=4)
    assert np.allclose(r["energies"], [0.5, 1.5, 2.5, 3.5], rtol=1e-4)
    ho = qm.wells.harmonic(1.0)
    for n, s in enumerate(r["states"]):
        exact = ho.psi(n, d.x)
        # eigen makes the leftmost lobe positive; the Hermite functions are positive at large x, so odd n differ.
        assert np.max(np.abs(s - (-1) ** n * exact)) < 1e-3


def test_eigen_gives_every_level_a_state_of_its_own(qm):
    """Two wells with a high wall between them have levels closer than rounding, and in an empty box one falls on the diagonal to the last bit."""
    grid = lambda n: qm.Grid.dirichlet(n, -5.0, 5.0)
    wells = [np.where(np.abs(grid(199).x) < 1.0, wall, 0.0) for wall in (100.0, 400.0, 1e4)]
    alone = [(np.arange(n) % 2 * wall, (n + 1) // 2) for n in (5, 9, 19) for wall in (1e8, 1e12, 1e16)]       # points shut off from each other
    for V, count in [(V, 6) for V in wells] + alone + [(np.zeros(n), n) for n in (1, 2, 3, 4, 5, 7, 40, 41)]:
        d = grid(len(V))
        states = np.array(qm.solve1d.eigen(V, d, count=count)["states"])
        assert np.allclose(states @ states.T * d.dx, np.eye(count), rtol=0, atol=1e-12)


def box_levels(n, length, count, m=1.0, hbar=1.0):
    """What the five-point stencil gives in a box from one end of the grid to the other: sums of two closed forms."""
    along = [hbar**2 / (m * (s / k) ** 2) * (1 - np.cos(np.pi * np.arange(1, k) / k)) for k, s in zip(n, length)]
    return np.sort(np.add.outer(*along).ravel())[:count]


@pytest.mark.parametrize("n, length", [((24, 24), (3.0, 3.0)), ((36, 25), (3.0, 1.7)), ((20, 60), (1.0, 4.0)), ((5, 4), (1.0, 1.0))])
def test_eigen_2d_in_a_box_has_the_levels_of_the_stencil(qm, n, length):
    g = qm.Grid2D.periodic(n, length)
    count = min(20, (n[0] - 1) * (n[1] - 1))
    r = qm.solve2d.eigen(np.zeros(n), g, m=0.7, hbar=1.3, count=count)
    assert np.allclose(r["energies"], box_levels(n, length, count, 0.7, 1.3), rtol=1e-11, atol=0)     # those of a square come in pairs, and none is missing
    overlaps = np.array([[g.overlap(a, b).real for a in r["states"]] for b in r["states"]])
    assert np.allclose(overlaps, np.eye(count), atol=1e-10)


def test_eigen_2d_between_slanted_and_round_walls(qm):
    """The disc has the zeros of the Bessel functions, a square its closed form however it is turned, and half of it some of the same."""
    pi, h = np.pi, 1 / 45
    zeros = np.array([2.404825557695773, 3.831705970207512, 3.831705970207512, 5.135622301840683, 5.135622301840683, 5.520078110286311])
    square = np.array([2, 5, 5, 8, 10, 10]) * pi**2 / 2
    c, s = np.cos(0.4), np.sin(0.4)
    shapes = {
        "disc": (lambda x, y: 1 - np.hypot(x, y), zeros**2 / 2),
        "turned square": (lambda x, y: 0.5 - np.maximum(abs(c * x + s * y), abs(c * y - s * x)), square),
        "right triangle": (lambda x, y: np.minimum(np.minimum(x + 0.5, y + 0.5), -(x + y) / np.sqrt(2)), np.array([5, 10, 13, 17, 20, 25]) * pi**2 / 2),
    }
    for name, (inside, want) in shapes.items():
        step = 2 * h if name == "disc" else h
        g = qm.Grid2D.periodic(70, 70 * step, (0.31 * step, 0.17 * step))
        region = inside(np.asarray(g.x)[:, None], np.asarray(g.y)[None, :])
        r = qm.solve2d.eigen(0 * region, g, region, count=6)
        off = r["energies"] / want - 1
        assert np.abs(off).max() < 0.007 and abs(off[0]) < 0.0015, (name, off)
        assert all(np.all(psi[region <= 0] == 0) and math.isclose(g.norm(psi), 1, rel_tol=1e-12) for psi in r["states"])


def test_eigen_2d_with_a_potential_and_with_two_rooms(qm):
    g = qm.Grid2D.periodic((60, 50), (12.0, 10.0))
    x, y = np.asarray(g.x)[:, None], np.asarray(g.y)[None, :]
    r = qm.solve2d.eigen(0.5 * (x**2 + y**2), g, count=6)                 # the oscillator needs no walls
    assert np.allclose(r["energies"], [1, 2, 2, 3, 3, 3], rtol=0.02)
    V, i, j = 0.5 * (x**2 + y**2), slice(1, -1), slice(1, -1)
    for E, psi in zip(r["energies"], r["states"]):                          # each solves its equation, where the grid does not close on itself
        around = (psi[2:, j] - 2 * psi[i, j] + psi[:-2, j]) / g.dx**2 + (psi[i, 2:] - 2 * psi[i, j] + psi[i, :-2]) / g.dy**2
        assert np.abs(-around / 2 + (V - E)[i, j] * psi[i, j]).max() < 1e-6
    rooms = 2 - np.hypot(np.abs(x + 0.1) - 3, y)
    r = qm.solve2d.eigen(0 * rooms, g, rooms, count=8)
    left = np.broadcast_to(x < -0.1, g.shape)
    for psi in r["states"]:                                                 # a state lives in one room and is not in the other at all
        assert (psi[left] == 0).all() or (psi[~left] == 0).all()
    assert np.allclose(r["energies"][::2], r["energies"][1::2], rtol=0.01)


def test_eigen_2d_rejects_bad_input(qm):
    g, zero = qm.Grid2D.periodic((8, 6), 4.0), np.zeros((8, 6))
    for bad in (lambda: qm.solve2d.eigen(np.zeros((6, 8)), g), lambda: qm.solve2d.eigen(zero, g, np.ones((6, 8))), lambda: qm.solve2d.eigen(zero, g, m=0),
                lambda: qm.solve2d.eigen(zero, g, count=0), lambda: qm.solve2d.eigen(zero, g, count=36), lambda: qm.solve2d.eigen(zero, g, -np.ones((8, 6)), count=1),
                lambda: qm.solve2d.eigen(np.zeros(8), qm.Grid.periodic(8, 1.0))):
        with pytest.raises(ValueError):
            bad()


def test_harmonic_states(qm):
    ho = qm.wells.harmonic(2.0, m=0.5, hbar=1.3)
    d = qm.Grid.dirichlet(8000, -12 * ho.x0, 12 * ho.x0)
    states = [ho.psi(n, d.x) for n in (0, 1, 7, 30)]
    gram = np.array([[d.integrate(a * b) for b in states] for a in states])
    assert np.allclose(gram, np.eye(4), atol=1e-9)
    # The ground state is the minimum-uncertainty packet: σx σp = ħ/2.
    assert math.isclose(ho.sigma_x(0) * ho.sigma_p(0), 0.65, rel_tol=1e-14)
    with pytest.raises(ValueError):
        ho.energy(-1)


def test_high_harmonic_states_do_not_vanish(qm):
    ho = qm.wells.harmonic(1.0)
    # The Gaussian alone is 0 at these places. The values are mpmath's, by mp.hermite and by the recurrence, with 60 digits or more.
    for n, x, want in [(1000, 40.0, 0.17225052073279226983), (1000, 39.0, -0.12534735198805574693), (2000, 60.5, -0.047914834383356318152),
                       (5000, -70.25, -0.0011406003494685790334)]:
        assert math.isclose(ho.psi(n, x), want, rel_tol=1e-11), (n, x)
    wide = qm.wells.harmonic(2.0, m=0.5, hbar=1.3)
    d = qm.Grid.dirichlet(20000, -55 * wide.x0, 55 * wide.x0)
    a, b = wide.psi(1000, d.x), wide.psi(998, d.x)
    assert abs(d.integrate(a * a) - 1) < 1e-10 and abs(d.integrate(a * b)) < 1e-10
    # Far outside, where the state is smaller than the smallest number, it is still 0.
    assert np.all(np.asarray(wide.psi(1000, np.array([-1e150, -1e3, 1e3, 1e150]))) == 0)


def test_harmonic_superposition_swings_at_omega(qm):
    ho = qm.wells.harmonic(3.0)
    s = qm.superpose(ho, [1, 1])
    assert math.isclose(s.mean_energy, 3.0, rel_tol=1e-14)        # ħω(0 + ½ + 1 + ½)/2
    assert math.isclose(s.beat_period(0, 1), 2 * math.pi / 3.0, rel_tol=1e-14)
    assert math.isclose(s.mean_x(0.0), ho.x0 / math.sqrt(2), rel_tol=1e-14)
    assert math.isclose(s.mean_x(math.pi / 3.0), -ho.x0 / math.sqrt(2), rel_tol=1e-12)


def test_shoot_mismatch_changes_sign_at_eigenvalues(qm):
    w = qm.wells.infinite(1.0)
    d = qm.Grid.dirichlet(400, 0.0, 1.0)
    V = np.zeros(400)
    for n in (1, 2, 3):
        E = w.energy(n)
        lo = qm.solve1d.shoot(V, d, E * 0.99)["mismatch"]
        hi = qm.solve1d.shoot(V, d, E * 1.01)["mismatch"]
        assert lo * hi < 0
    r = qm.solve1d.shoot(V, d, w.energy(2))
    assert abs(r["mismatch"]) < 1e-6 and len(r["psi"]) == 400


# --- evolution -------------------------------------------------------------------------------------------------------------
def test_split_step_free_gaussian_matches_closed_form(qm):
    g = qm.Grid.periodic(1024, 80.0)
    pk = qm.packets.free_gaussian(1.0, x0=-10.0, k0=2.0)
    stepper = qm.evolve1d.split_step(g, np.zeros(g.n), dt=0.01)
    psi = stepper.step(pk.psi(g.x), 300)
    assert np.max(abs(np.asarray(psi) - pk.psi(g.x, 3.0))) < 1e-10      # free evolution is exact per step


def test_split_step_rejects_wrong_shapes(qm):
    grid = qm.Grid.periodic(4, 4.0)
    V = np.zeros(4)
    stepper = qm.evolve1d.split_step(grid, V, dt=0.01, mask=np.full(4, 0.5))
    for bad in (np.zeros(3), np.zeros(5), np.zeros((1, 4)), np.zeros((4, 1)), 0.5):
        with pytest.raises(ValueError):
            qm.evolve1d.split_step(grid, bad, dt=0.01)
        with pytest.raises(ValueError):
            qm.evolve1d.split_step(grid, V, dt=0.01, mask=bad)
        with pytest.raises(ValueError):
            stepper.step(bad)
        with pytest.raises(ValueError):
            qm.evolve1d.coupled(grid, [[0]], dt=0.01, mask=bad)
    assert np.allclose(stepper.step(np.full(4, 1 + 1j), 2), 0.25 * (1 + 1j))


def test_split_step_norm_reversibility_and_order(qm):
    g = qm.Grid.periodic(512, 40.0)
    V = 0.5 * 0.3 * np.asarray(g.x) ** 2
    psi0 = qm.packets.free_gaussian(1.0, x0=3.0).psi(g.x)
    fwd = qm.evolve1d.split_step(g, V, dt=0.01).step(psi0, 200)
    assert math.isclose(g.norm(fwd), 1, rel_tol=1e-12)
    back = qm.evolve1d.split_step(g, V, dt=-0.01).step(fwd, 200)
    assert np.max(abs(np.asarray(back) - psi0)) < 1e-11
    # Strang is second order: halving dt cuts the error by about four.
    ref = qm.evolve1d.split_step(g, V, dt=0.0005).step(psi0, 4000)
    e1 = np.max(abs(np.asarray(qm.evolve1d.split_step(g, V, dt=0.02).step(psi0, 100)) - ref))
    e2 = np.max(abs(np.asarray(qm.evolve1d.split_step(g, V, dt=0.01).step(psi0, 200)) - ref))
    assert 3.5 < e1 / e2 < 4.5


def test_packet_on_barrier_transmits_about_T(qm):
    """A packet hitting a barrier: the transmitted fraction is near T(E) for a narrow-k packet."""
    g = qm.Grid.periodic(4096, 800.0)
    V0, a, k0 = 1.0, 1.0, 1.2
    V = np.where((np.asarray(g.x) > 0) & (np.asarray(g.x) < a), V0, 0.0)
    mask = qm.evolve1d.absorbing_mask(g, 40.0)
    pk = qm.packets.free_gaussian(25.0, x0=-150.0, k0=k0)
    psi = qm.evolve1d.split_step(g, V, dt=0.05, mask=mask).step(pk.psi(g.x), 4000)
    x = np.asarray(g.x)
    transmitted = np.sum(abs(np.asarray(psi)[x > a]) ** 2) * g.dx
    assert abs(transmitted - qm.scatter.barrier(V0, a).T(k0**2 / 2)) < 0.01
    m = np.asarray(mask)
    assert m.max() == 1.0 and m[0] < 0.02 and m[g.n // 2] == 1.0


# --- 2D ----------------------------------------------------------------------------------------------------------------------
def _packet2d(qm, g, t=0.0, x=(1.2, -4.0, 2.0), y=(1.5, 1.0, -1.0), m=1.0, hbar=1.0):
    """The product of two free 1D packets, (σ₀, start, k₀) along each axis: a closed form at every t."""
    fx, fy = (qm.packets.free_gaussian(s, x0=c, k0=k, m=m, hbar=hbar) for s, c, k in (x, y))
    return g.product(fx.psi(g.x, t), fy.psi(g.y, t))


def test_grid_coverage(qm):
    errs = []
    for n in (64, 128, 256):
        g = qm.Grid.periodic(n, 16.0)
        x, worst = np.asarray(g.x), 0.0
        for a in np.linspace(-1.5, -1.2, 23):                               # edges anywhere between grid points
            b = a + 3.47
            c = np.asarray(g.coverage(a, b))
            assert math.isclose(np.sum(c) * g.dx, b - a, rel_tol=1e-13)     # the width survives whatever the spacing
            assert np.allclose(c[(x > a + 2 * g.dx) & (x < b - 2 * g.dx)], 1)
            assert np.all(c[(x < a - 2 * g.dx) | (x > b + 2 * g.dx)] == 0)
            exact = (math.sin(1.3 * b) - math.sin(1.3 * a)) / 1.3
            worst = max(worst, abs(np.sum(c * np.cos(1.3 * x)) * g.dx - exact))
        errs.append(worst)
    assert errs[0] < 1e-3 and errs[0] / errs[1] > 6 and errs[1] / errs[2] > 6       # third order
    with pytest.raises(ValueError):
        g.coverage(1.0, 1.0)


def test_grid2d_measures(qm):
    g = qm.Grid2D.periodic((64, 128), (24.0, 30.0), (0.5, 0.0))
    psi = _packet2d(qm, g)
    assert psi.shape == g.shape == (64, 128)
    m = g.moments(psi)
    want = {"norm": 1, "mean_x": -4, "sigma_x": 1.2, "mean_y": 1, "sigma_y": 1.5}
    for key, v in want.items():
        assert math.isclose(m[key], v, rel_tol=1e-8), key
    d = g.marginals(psi)
    fx = qm.packets.free_gaussian(1.2, x0=-4.0, k0=2.0)
    assert np.allclose(d["x"], fx.density(g.x), atol=1e-9)
    assert math.isclose(np.sum(d["y"]) * g.dy, 1, rel_tol=1e-9)
    assert math.isclose(g.norm(g.normalize(3 * psi)), 1, rel_tol=1e-13)
    assert abs(g.overlap(psi, 2j * psi) - 2j * g.norm(psi) ** 2) < 1e-13
    assert math.isclose(g.integrate(np.abs(psi) ** 2), g.norm(psi) ** 2, rel_tol=1e-13)
    for bad in (np.zeros((128, 64)), np.zeros(64 * 128 + 1)):
        with pytest.raises(ValueError):
            g.norm(bad)


def test_evolve2d_free_packet_matches_closed_form(qm):
    for m, hbar in ((1.0, 1.0), (0.7, 1.3)):
        g = qm.Grid2D.periodic((128, 256), (56.0, 64.0))
        psi0 = _packet2d(qm, g, m=m, hbar=hbar)
        psi = qm.evolve2d.split_step(g, np.zeros(g.shape), dt=0.02, m=m, hbar=hbar).step(psi0, 50)
        assert np.max(abs(psi - _packet2d(qm, g, 1.0, m=m, hbar=hbar))) < 1e-9


def test_evolve2d_norm_reversibility_and_order(qm):
    g = qm.Grid2D.periodic((64, 64), (20.0, 20.0))
    X, Y = np.meshgrid(g.x, g.y, indexing="ij")
    V = 0.3 * X**2 + 0.2 * Y**2 + 2.0 * np.exp(-((X - 1) ** 2) - Y**2)      # not separable
    psi0 = _packet2d(qm, g, x=(1.0, -2.0, 1.0), y=(1.0, 0.5, 0.0))
    n0 = g.norm(psi0)
    fwd = qm.evolve2d.split_step(g, V, dt=0.01).step(psi0, 100)
    assert math.isclose(g.norm(fwd), n0, rel_tol=1e-12)
    assert np.max(abs(qm.evolve2d.split_step(g, V, dt=-0.01).step(fwd, 100) - psi0)) < 1e-11
    ref = qm.evolve2d.split_step(g, V, dt=0.001).step(psi0, 1000)
    e1 = np.max(abs(qm.evolve2d.split_step(g, V, dt=0.02).step(psi0, 50) - ref))
    e2 = np.max(abs(fwd - ref))
    assert 3.5 < e1 / e2 < 4.5


def test_evolve2d_absorbed_density_closes_the_books(qm):
    """What the mask removes is counted exactly: |ψ|² left on the grid plus the absorbed density stays 1."""
    g = qm.Grid2D.periodic((64, 64), (24.0, 24.0))
    mask = qm.evolve2d.absorbing_mask(g, (6.0, 4.0))
    assert np.allclose(mask, np.multiply.outer(qm.evolve1d.absorbing_mask(g.gx, 6.0),
                                               qm.evolve1d.absorbing_mask(g.gy, 4.0)), rtol=1e-15)
    psi0 = g.normalize(_packet2d(qm, g, x=(1.2, 0.0, 3.0), y=(1.5, 0.0, 1.0)))
    s = qm.evolve2d.split_step(g, np.zeros(g.shape), dt=0.02, mask=mask)
    lost = np.zeros(g.shape)
    psi = s.step(psi0, 150, lost)
    psi = s.step(psi, 100, lost)                                            # adds to what is there
    left = g.norm(psi) ** 2
    assert left < 0.2 and lost.min() >= 0
    assert math.isclose(left + g.integrate(lost), 1, rel_tol=1e-12)
    assert np.sum(lost[np.asarray(g.x) > 6]) > 0.9 * np.sum(lost)           # it was moving to the right
    again = psi0
    for _ in range(3):
        again = s.step(again)
    assert np.max(abs(s.step(psi0, 3) - again)) < 1e-14                     # one call of n steps is n calls of one


def test_evolve2d_transmission_through_a_wall(qm):
    """A straight wall separates: transmission is the closed form averaged over the packet's spread of k_x."""
    g = qm.Grid2D.periodic((256, 32), (64.0, 40.0))
    V0, a, k0, sx = 6.0, 0.5, 3.0, 2.0
    V = V0 * np.multiply.outer(g.gx.coverage(0.0, a), np.ones(g.ny))
    px = qm.packets.free_gaussian(sx, x0=-14.0, k0=k0)
    py = qm.packets.free_gaussian(3.0)
    psi = qm.evolve2d.split_step(g, V, dt=0.01).step(g.product(px.psi(g.x), py.psi(g.y)), 900)
    through = np.sum(g.marginals(psi)["x"][np.asarray(g.x) > a]) * g.dx
    k = np.linspace(0.02, 6, 3000)
    T = np.array([qm.scatter.barrier(V0, a).T(q * q / 2) for q in k])
    want = np.sum(np.abs(px.phi(k)) ** 2 * T) * (k[1] - k[0])
    assert abs(through - want) < 0.005


def test_evolve2d_rejects_bad_input(qm):
    g = qm.Grid2D.periodic(16, 8.0)
    zero = np.zeros(g.shape)
    for call in (lambda: qm.evolve2d.split_step(g, np.zeros(256), dt=0.1),
                 lambda: qm.evolve2d.split_step(g, zero, dt=0.1, m=0.0),
                 lambda: qm.evolve2d.split_step(g, zero, dt=0.1).step(zero, 0),
                 lambda: qm.evolve2d.split_step(g, zero, dt=0.1).step(np.zeros((8, 32))),
                 lambda: qm.evolve2d.split_step(qm.Grid2D.periodic((12, 16), 8.0), np.zeros((12, 16)), dt=0.1),
                 lambda: qm.evolve2d.split_step(qm.Grid.periodic(16, 8.0), zero, dt=0.1),
                 lambda: qm.evolve2d.absorbing_mask(g, 0.0),
                 lambda: qm.Grid2D.periodic((16, 16, 16), 8.0)):
        with pytest.raises(ValueError):
            call()


# --- the quantum carpet ------------------------------------------------------------------------------------------------------
def test_psi_map_and_revivals(qm):
    w = qm.wells.infinite(2.0, m=1.5, hbar=0.8)
    s = qm.superpose(w, [0.3, 0, 1j, -0.5, 0.2 + 0.1j, 0.7])
    x = np.linspace(0, 2, 41)
    T = 2 * math.pi * w.hbar / w.energy(1)                                  # every phase returns: E_n = n² E_1
    t = np.array([0.0, 0.137, T / 2, T])
    rows = s.psi_map(x, t)
    assert rows.shape == (4, 41)
    for r, tr in zip(rows, t):
        assert np.max(abs(r - s.psi(x, tr))) < 1e-12
    assert np.max(abs(rows[3] - rows[0])) < 1e-11                           # full revival
    assert np.max(abs(rows[2] + rows[0][::-1])) < 1e-11                     # mirror image at half time


# --- evolution with a vector potential -----------------------------------------------------------------------------------------
def test_evolve2d_pure_gauge_changes_only_the_phase(qm):
    """A = ħ∇χ has no field: evolving e^{iχ}ψ in it gives e^{iχ} times the free evolution."""
    g = qm.Grid2D.periodic((128, 64), (30.0, 24.0))
    X, Y = np.meshgrid(g.x, g.y, indexing="ij")
    hbar, m = 1.3, 0.8
    kx, ky = 2 * math.pi / 30, 2 * math.pi / 24
    chi = 1.5 * np.sin(kx * X) * np.cos(ky * Y) + 2 * np.pi * X / 30
    A = (hbar * (1.5 * kx * np.cos(kx * X) * np.cos(ky * Y) + 2 * np.pi / 30), -hbar * 1.5 * ky * np.sin(kx * X) * np.sin(ky * Y))
    psi0 = _packet2d(qm, g, x=(1.2, -2.0, 1.5), y=(1.5, 0.5, -1.0), m=m, hbar=hbar)
    zero = np.zeros(g.shape)
    free = qm.evolve2d.split_step(g, zero, dt=0.02, m=m, hbar=hbar).step(psi0, 60)
    got = qm.evolve2d.split_step(g, zero, dt=0.02, m=m, hbar=hbar, A=A).step(np.exp(1j * chi) * psi0, 60)
    assert np.max(abs(got - np.exp(1j * chi) * free)) < 2e-5
    none = qm.evolve2d.split_step(g, zero, dt=0.02, m=m, hbar=hbar, A=(zero, zero)).step(psi0, 60)
    assert np.max(abs(none - free)) < 1e-12


def test_evolve2d_cyclotron_motion(qm):
    """In a uniform field the mean position runs round a circle at qB/m, whatever the packet's shape."""
    g = qm.Grid2D.periodic((128, 128), (32.0, 32.0))
    X, Y = np.meshgrid(g.x, g.y, indexing="ij")
    B, m, v = 1.5, 1.2, 2.0
    psi = _packet2d(qm, g, x=(0.8, 0.0, m * v), y=(0.8, 0.0, 0.0), m=m)      # A = 0 at the start, so mv = ħk
    s = qm.evolve2d.split_step(g, np.zeros(g.shape), dt=0.01, m=m, A=(-B * Y / 2, B * X / 2))
    w = B / m
    for steps in (100, 100):
        psi = s.step(psi, steps)
    mean = g.moments(psi)
    # m dv/dt = v × B with B along z: clockwise.
    assert abs(mean["mean_x"] - v / w * math.sin(2 * w)) < 1e-4
    assert abs(mean["mean_y"] + v / w * (1 - math.cos(2 * w))) < 1e-4
    assert math.isclose(mean["norm"], 1, rel_tol=1e-9)
    ref = g.normalize(_packet2d(qm, g))
    fwd = s.step(ref, 40)
    back = qm.evolve2d.split_step(g, np.zeros(g.shape), dt=-0.01, m=m, A=(-B * Y / 2, B * X / 2)).step(fwd, 40)
    assert np.max(abs(back - ref)) < 1e-12


def test_flux_tube_and_the_aharonov_bohm_effect(qm):
    """A shielded tube: one flux quantum changes nothing, and half of one darkens the axis behind it."""
    g = qm.Grid2D.periodic((128, 128), (32.0, 30.0))
    X, Y = np.meshgrid(g.x, g.y, indexing="ij")
    # Round a loop outside the tube the integral of A is ħ·2π·flux, wherever the loop's centre is.
    Ax, Ay = qm.evolve2d.flux_tube(g, 0.3, 0.5, center=(1.0, -0.5), hbar=1.1)
    i, j = np.argmin(abs(g.x - 5)), np.argmin(abs(g.y + 6))
    r2 = (g.x[i] - 1) ** 2 + (g.y[j] + 0.5) ** 2
    assert math.isclose(Ax[i, j], -1.1 * 0.3 * (g.y[j] + 0.5) / r2, rel_tol=1e-12)
    assert math.isclose(Ay[i, j], 1.1 * 0.3 * (g.x[i] - 1) / r2, rel_tol=1e-12)
    inside = np.argmin(abs(g.x - 1)), np.argmin(abs(g.y + 0.5))
    assert abs(Ax[inside]) <= 1.1 * 0.3 * abs(g.y[inside[1]] + 0.5) / 0.25 + 1e-15

    shield = 60.0 / (1 + np.exp((np.hypot(X, Y) - 2.0) / 0.3))             # an edge the grid resolves
    packet = _packet2d(qm, g, x=(1.2, -5.0, 3.0), y=(2.2, 0.0, 0.0))
    mask = qm.evolve2d.absorbing_mask(g, 4.0)
    turn = np.mod(np.arctan2(Y, X), 2 * math.pi) - math.pi                   # smooth where the packet starts
    dens = {}
    for flux in (0.0, 0.5, 1.0):
        A = qm.evolve2d.flux_tube(g, flux, 0.6)
        s = qm.evolve2d.split_step(g, shield, dt=0.01, mask=mask, A=A)
        dens[flux] = np.abs(s.step(np.exp(1j * flux * turn) * packet, 350)) ** 2
    assert np.max(abs(dens[1.0] - dens[0.0])) < 4e-3 * np.max(dens[0.0])          # falls with the grid spacing
    behind = (np.asarray(g.x) > 3) & (np.asarray(g.x) < 9)
    axis = np.argmin(abs(np.asarray(g.y)))
    assert g.y[axis] == 0
    assert np.sum(dens[0.5][behind, axis]) < 1e-3 * np.sum(dens[0.0][behind, axis])


def test_vector_potential_rejects_bad_input(qm):
    g = qm.Grid2D.periodic(16, 8.0)
    zero = np.zeros(g.shape)
    for call in (lambda: qm.evolve2d.split_step(g, zero, dt=0.1, A=(zero, np.zeros((8, 32)))),
                 lambda: qm.evolve2d.split_step(g, zero, dt=0.1, A=(zero,)),
                 lambda: qm.evolve2d.flux_tube(g, 1.0, 0.0),
                 lambda: qm.evolve2d.flux_tube(g, 1.0, 1.0, hbar=-1.0)):
        with pytest.raises(ValueError):
            call()


# --- phase space -----------------------------------------------------------------------------------------------------------------
def test_wigner_of_a_packet_and_its_marginals(qm):
    g = qm.Grid.periodic(128, 24.0, center=0.5)
    hbar = 1.2
    pk = qm.packets.free_gaussian(0.9, x0=1.0, k0=-0.8, hbar=hbar)
    p = np.linspace(-6, 6, 121)
    W = qm.phase_space.wigner(pk.psi(g.x), g, p, hbar=hbar)
    want = np.exp(-(np.asarray(g.x)[:, None] - 1) ** 2 / (2 * 0.81) - 2 * 0.81 * (p[None, :] / hbar + 0.8) ** 2) / (math.pi * hbar)
    assert W.shape == (128, 121) and np.max(abs(W - want)) < 1e-9
    # Any state: ∫W dp = |ψ|² and ∫∫W² = 1/(2πħ), and an excited state goes negative.
    ho = qm.wells.harmonic(1.0, hbar=hbar)
    W = qm.phase_space.wigner(ho.psi(3, g.x - 0.5), g, p, hbar=hbar)
    dp = p[1] - p[0]
    assert np.max(abs(W.sum(1) * dp - ho.psi(3, g.x - 0.5) ** 2)) < 1e-6
    assert math.isclose(np.sum(W**2) * dp * g.dx, 1 / (2 * math.pi * hbar), rel_tol=1e-6)
    assert math.isclose(W[64, 60], -1 / (math.pi * hbar), rel_tol=1e-9)      # parity at the centre: (−1)³


def test_cat_state(qm):
    c = qm.phase_space.cat(1.5 - 0.6j, phase=0.8, kappa=0.0, omega=1.3, m=0.7, hbar=1.1)
    g = qm.Grid.periodic(256, 24.0)
    p = np.linspace(-6, 6, 61)
    b = c.amplitude(0.0)
    xi0, eta0 = math.sqrt(2) * b.real, math.sqrt(2) * b.imag
    xi = np.asarray(g.x) / c.x0
    psi = np.exp(-(xi - xi0) ** 2 / 2 + 1j * eta0 * xi) + np.exp(0.8j - (xi + xi0) ** 2 / 2 - 1j * eta0 * xi)
    assert np.max(abs(c.wigner(g.x, p) - qm.phase_space.wigner(g.normalize(psi), g, p, hbar=1.1))) < 1e-10
    # Losing energy: the coherence dies 2|α|² times faster than the energy, and the total stays 1.
    d = qm.phase_space.cat(2.0, kappa=0.1)
    assert math.isclose(d.coherence(0.01), math.exp(-8 * (1 - math.exp(-0.001))), rel_tol=1e-12)
    x, q = np.linspace(-9, 9, 181), np.linspace(-9, 9, 181)
    for t in (0.0, 1.0, 30.0):
        W = d.wigner(x, q, t)
        assert math.isclose(W.sum() * 0.01, 1, rel_tol=1e-9)
        assert np.max(abs(W.sum(1) * 0.1 - d.density(x, t))) < 1e-9
        assert math.isclose(2 * math.pi * np.sum(W**2) * 0.01, d.purity(t), rel_tol=1e-9)
        n = (np.sum(W * (x[:, None] ** 2 + q[None, :] ** 2)) * 0.01 - 1) / 2
        assert math.isclose(n, d.mean_n(t), rel_tol=1e-9)
    assert math.isclose(qm.phase_space.cat(1.7, phase=1.0).purity(), 1, rel_tol=1e-12)
    for call in (lambda: qm.phase_space.cat(0.0, phase=math.pi), lambda: qm.phase_space.cat(1.0, kappa=-0.1),
                 lambda: qm.phase_space.wigner(np.ones(256), g, [100.0]), lambda: qm.phase_space.wigner(np.ones(8), g, [0.0]),
                 lambda: qm.phase_space.wigner(np.ones(16), qm.Grid.dirichlet(16, 0, 1), [0.0])):
        with pytest.raises(ValueError):
            call()


# --- hydrogen ----------------------------------------------------------------------------------------------------------------------
def test_hydrogen_states_are_orthonormal_and_solve_the_equation(qm):
    h = qm.hydrogen()
    n_, edge = 60, 30.0                                                      # midpoints of a cube round the nucleus
    ax = (np.arange(n_) + 0.5) * 2 * edge / n_ - edge
    X, Y, Z = np.meshgrid(ax, ax, ax, indexing="ij")
    dv = (2 * edge / n_) ** 3
    states = [(2, 1, 1), (2, 1, 0), (2, 1, -1), (3, 2, 2), (3, 2, -1), (3, 1, 1)]
    psis = [h.psi(s, X, Y, Z) for s in states]
    for i, a in enumerate(psis):
        for j, b in enumerate(psis):
            assert abs(np.sum(np.conj(a) * b) * dv - (i == j)) < 2e-3, (states[i], states[j])
    # ⟨1s|z|2p₀⟩ from the sum over space, against the matrix element.
    assert abs(np.sum(np.conj(psis[0]) * X * h.psi((3, 2, 2), X, Y, Z)) * dv - h.position_matrix((2, 1, 1), (3, 2, 2))[0]) < 3e-3
    d = 1e-3                                                                 # Hψ = Eψ by finite differences
    for s in [(1, 0, 0), (3, 1, -1), (4, 2, 1)]:
        x, y, z = 0.9, -1.4, 1.1
        f = lambda *at: h.psi(s, *at)
        lap = sum(f(x + a, y + b, z + c) for a, b, c in ((d, 0, 0), (-d, 0, 0), (0, d, 0), (0, -d, 0), (0, 0, d), (0, 0, -d))) - 6 * f(x, y, z)
        got = -lap / d**2 / 2 - f(x, y, z) / math.sqrt(x * x + y * y + z * z)
        assert abs(got - h.energy(s[0]) * f(x, y, z)) < 1e-6


def test_hydrogen_numbers(qm):
    h = qm.hydrogen()
    assert h.energy(1) == -0.5 and h.mean_r(1, 0) == 1.5 and h.a == 1
    assert math.isclose(h.position_matrix((2, 1, 0), (1, 0, 0))[2].real, 128 * math.sqrt(2) / 243, rel_tol=1e-12)
    a, b = h.position_matrix((2, 1, 1), (1, 0, 0)), h.position_matrix((1, 0, 0), (2, 1, 1))
    assert np.allclose(a, np.conj(b)) and abs(a[1]) == abs(a[0]) > 0
    assert np.allclose(h.position_matrix((3, 2, 0), (1, 0, 0)), 0)           # Δl = 2 is forbidden
    assert math.isclose(h.r_matrix(8, 3, 8, 3), h.mean_r(8, 3), rel_tol=1e-12)
    for call in (lambda: h.energy(0), lambda: h.radial(2, 2, 1.0), lambda: h.polar(1, 2, 0.0), lambda: h.psi((1, 0, 1), 0, 0, 0),
                 lambda: qm.hydrogen(Z=0.0)):
        with pytest.raises(ValueError):
            call()


def test_high_hydrogen_states_do_not_vanish(qm):
    h = qm.hydrogen()
    # Here the factorials alone are 0, or a power is infinite. The values are mpmath's closed forms with 60 digits.
    for n, l, r, want in [(100, 99, 1e4, 2.3747727337966815135e-6), (100, 60, 9e3, 1.6339991056696856978e-7),
                          (400, 399, 1.6e5, 5.2483759432948114609e-8), (400, 3, 2.5e5, 3.0001453397358349793e-9)]:
        assert math.isclose(h.radial(n, l, r), want, rel_tol=1e-11), (n, l)
    # And here sin^m θ alone is 0: the explicit sum for the associated Legendre function, with 2200 digits.
    for l, m, u, want in [(2500, 900, 0.93, -0.45980766206068064027), (3000, -1000, 0.94, -1.1119164334222027167)]:
        assert math.isclose(h.polar(l, m, u), want, rel_tol=1e-11), (l, m)
    # The states with many nodes swing fast. ⟨n l|r|n l−1⟩ = −(3/2) n √(n² − l²).
    for n, l in [(100, 99), (150, 20), (200, 1), (400, 4), (400, 200), (400, 399)]:
        assert math.isclose(h.r_matrix(n, l, n, l), h.mean_r(n, l), rel_tol=1e-10), (n, l)
        assert math.isclose(h.r_matrix(n, l, n, l - 1), -1.5 * n * math.sqrt(n * n - l * l), rel_tol=1e-10), (n, l)
    assert np.all(np.asarray(h.radial(100, 99, np.array([0.0, 1e-300, 1e7, 1e300]))) == 0)


# --- a driven qubit, and a Bell test --------------------------------------------------------------------------------------------------
@FAST
@given(st.floats(0.1, 5), st.floats(-5, 5), st.floats(0, 6), st.floats(0, 4))
def test_qubit_closed_forms_follow_from_rotations(qm, omega, delta, phase, t):
    q = qm.qubit
    v = q.rotate((0, 0, 1), omega, delta, phase, t)
    assert math.isclose(math.hypot(*v), 1, rel_tol=1e-12)
    assert math.isclose(q.p1(v), q.rabi(omega, delta, t), abs_tol=1e-12)
    half = math.pi / (2 * omega)
    v = q.rotate((0, 0, 1), omega, delta, 0, half)
    v = q.rotate(q.rotate(v, 0, delta, 0, t), omega, delta, 0, half)
    assert math.isclose(q.p1(v), q.ramsey(omega, delta, t), abs_tol=1e-11)


def test_qubit_directions(qm):
    q = qm.qubit
    assert np.allclose(q.bloch(1, 1j), (0, 1, 0)) and np.allclose(q.bloch(0, 3), (0, 0, -1))
    assert np.allclose(q.rotate((0, 0, 1), 1, 0, 0, math.pi / 2), (0, -1, 0))   # a quarter turn about x
    assert np.allclose(q.rotate((1, 0, 0), 0, 1, 0, math.pi / 2), (0, 1, 0))    # waiting turns x towards y
    assert q.rotate((0.1, 0.2, 0.3), 0, 0, 0, 9) == (0.1, 0.2, 0.3) and q.rabi(0, 0, 1) == 0
    with pytest.raises(ValueError):
        q.bloch(0, 0)
    with pytest.raises(ValueError):
        q.ramsey(0, 1, 1)


def test_bell(qm):
    b = qm.bell
    settings_ = [(0, math.pi / 4), (0, 3 * math.pi / 4), (math.pi / 2, math.pi / 4), (math.pi / 2, 3 * math.pi / 4)]
    assert math.isclose(b.chsh([b.correlation(*s) for s in settings_]), 2 * math.sqrt(2), rel_tol=1e-12)
    assert math.isclose(b.chsh([b.local_correlation(*s) for s in settings_]), 2, rel_tol=1e-12)
    rng = np.random.default_rng(1)
    for _ in range(300):                                                     # neither model passes its own bound
        a0, a1, b0, b1 = rng.uniform(-7, 7, 4)
        pairs = [(a0, b0), (a0, b1), (a1, b0), (a1, b1)]
        assert b.chsh([b.correlation(*s) for s in pairs]) <= 2 * math.sqrt(2) + 1e-12
        assert b.chsh([b.local_correlation(*s) for s in pairs]) <= 2 + 1e-12
    p = b.probabilities(0.4, 1.0, 0.7)
    assert math.isclose(sum(p.values()), 1, rel_tol=1e-12)
    assert math.isclose(p["pp"] + p["mm"] - p["pm"] - p["mp"], b.correlation(0.4, 1.0, 0.7), rel_tol=1e-12)
    # The quoted error is the real one: over many runs of 200 pairs, S scatters by about sigma_S.
    runs = [b.estimate([rng.multinomial(50, list(b.probabilities(*s).values())).tolist() for s in settings_]) for _ in range(2000)]
    S = np.array([r["S"] for r in runs])
    assert abs(S.mean() - 2 * math.sqrt(2)) < 0.02 and abs(S.std() / np.mean([r["sigma_S"] for r in runs]) - 1) < 0.08
    none = b.estimate([[0, 0, 0, 0]] * 4)
    assert none["S"] == 0 and math.isclose(none["sigma_S"], 2 / math.sqrt(3))
    for call in (lambda: b.correlation(0, 1, 1.5), lambda: b.estimate([[1, 2, 3, 4]]), lambda: b.estimate([[1, 2, 3, -4]] * 4),
                 lambda: b.chsh([1, 2])):
        with pytest.raises(ValueError):
            call()


# --- the quantum eraser -----------------------------------------------------------------------------------------------------------------
@FAST
@given(st.floats(0.05, 1), st.floats(-7, 7), st.floats(-7, 7), st.floats(0, 1))
def test_eraser_never_signals(qm, ratio, theta, phase, coherence):
    """Whatever is asked of the partner, the two sorted patterns add up to the same one, and neither answer is favoured."""
    s = qm.eraser.slits(0.4, 0.4 * ratio, 8.1e-4, 1000.0)
    x = np.linspace(-40, 40, 8001)
    p = s.joint(x, theta, phase, coherence)
    assert np.all(p["plus"] >= 0) and np.all(p["minus"] >= 0)
    assert np.max(abs(p["plus"] + p["minus"] - s.total(x))) < 1e-15 * 1000
    v, d = qm.eraser.visibility(theta, coherence), qm.eraser.distinguishability(theta)
    assert v * v + d * d <= 1 + 1e-12
    assert math.isclose(qm.eraser.visibility(theta) ** 2 + d * d, 1, rel_tol=1e-12)


def test_eraser_pattern(qm):
    s = qm.eraser.slits(3.0, 1.0)
    assert math.isclose(s.fringe, 1 / 3) and math.isclose(s.total(0.0), 1.0)
    x = np.linspace(-400, 400, 1_600_001)
    p = s.joint(x, 1.1, 0.6)
    dx = x[1] - x[0]
    assert abs(np.sum(p["plus"]) * dx - 0.5) < 1e-3 and abs(np.sum(p["minus"]) * dx - 0.5) < 1e-3
    # The contrast of the sorted fringes, read off the curve near the middle, and where the bright ones stand.
    near = np.linspace(-0.5, 0.5, 100_001)
    ratio = 2 * s.joint(near, 1.1, 0.6)["plus"] / s.total(near) - 1
    assert math.isclose(ratio.max(), qm.eraser.visibility(1.1), rel_tol=1e-6) and math.isclose(ratio.min(), -ratio.max(), rel_tol=1e-6)
    assert math.isclose(2 * s.joint(0.6 / (2 * math.pi) * s.fringe, 1.1, 0.6)["plus"], s.total(0.6 / (2 * math.pi) * s.fringe) * (1 + math.sin(1.1)))
    path = s.joint(x, 0.0, 2.0)
    assert np.allclose(path["plus"], path["minus"], rtol=0, atol=1e-16)
    for call in (lambda: qm.eraser.slits(1.0, 1.5), lambda: qm.eraser.slits(1.0, 0.0), lambda: s.joint(0.0, 1.0, 0.0, 1.2),
                 lambda: qm.eraser.visibility(1.0, -0.1)):
        with pytest.raises(ValueError):
            call()


# --- ghost imaging ------------------------------------------------------------------------------------------------------------------------
SOURCES = ("entangled", "classical", "thermal")


@pytest.mark.parametrize("plane", ["position", "momentum"])
@pytest.mark.parametrize("kind", SOURCES)
def test_ghost_densities_belong_together(qm, kind, plane):
    s = getattr(qm.ghost, kind)(0.4, 0.8)
    parts = s.parts(plane)
    assert math.isclose(sum(p["weight"] for p in parts), 1, rel_tol=1e-14)
    reach = 9 * math.sqrt(max(p["var"] for p in parts))
    x = np.linspace(-reach, reach, 401)
    dA = (x[1] - x[0]) ** 2
    unit = math.sqrt(parts[0]["var"])
    rects = np.array([[-0.8, -0.2, -1.1, 0.9], [0.1, 1.0, -0.3, 0.4]]) * unit
    beam, image = s.beam(plane, x, x), s.image(plane, rects, x, x)
    assert math.isclose(beam.sum() * dA, 1, rel_tol=1e-9)
    assert math.isclose(image.sum() * dA, s.click(plane, rects), rel_tol=1e-9)
    assert np.allclose(s.image(plane, [[-9 * reach, 9 * reach, -9 * reach, 9 * reach]], x, x), beam, rtol=1e-12, atol=1e-14)
    # What the camera sees does not depend on the object: with it and with its complement add up to the bare beam.
    far = 9 * reach
    hole, rest = [[-0.8, 0.5, -1.0, 0.3]], [[-far, -0.8, -far, far], [0.5, far, -far, far], [-0.8, 0.5, -far, -1.0], [-0.8, 0.5, 0.3, far]]
    assert np.allclose(s.image(plane, hole, x, x) + s.image(plane, rest, x, x), beam, rtol=1e-12, atol=1e-14)
    # The image is the joint density added up over the openings.
    fine = 201
    total = 0.0
    for x0, x1, y0, y1 in rects:
        w = np.ones(fine)
        w[1:-1:2], w[2:-1:2] = 4, 2
        u, v = np.linspace(x0, x1, fine), np.linspace(y0, y1, fine)
        for p in parts:
            c, left = p["cov"] / p["var"], p["var"] - p["cov"] ** 2 / p["var"]
            g = lambda q, var: np.exp(-q * q / (2 * var)) / math.sqrt(2 * math.pi * var)
            fx = np.sum(w * g(u, p["var"]) * g(0.3 * unit - c * u, left)) * (x1 - x0) / (3 * (fine - 1))
            fy = np.sum(w * g(v, p["var"]) * g(-0.5 * unit - c * v, left)) * (y1 - y0) / (3 * (fine - 1))
            total += p["weight"] * fx * fy
    assert math.isclose(total, s.image(plane, rects, 0.3 * unit, -0.5 * unit)[0, 0], rel_tol=1e-8)


@FAST
@given(st.floats(0.02, 1), st.floats(0.1, 3))
def test_ghost_bound(qm, ratio, spread):
    delta = 2 * spread * ratio
    g = qm.ghost
    assert math.isclose(g.entangled(delta, spread).product, ratio, rel_tol=1e-9)
    assert math.isclose(g.classical(delta, spread).product, 1, rel_tol=1e-9)
    assert g.thermal(delta, spread).product >= 1
    one, other = g.entangled(delta, spread).parts("position")[0], g.classical(delta, spread).parts("position")[0]
    assert all(math.isclose(one[k], other[k], rel_tol=1e-12) for k in one)


def test_ghost_directions_and_errors(qm):
    g = qm.ghost
    F = [[0.2, 0.6, 0.1, 0.9]]
    for kind, plane, where in [("entangled", "position", 1), ("entangled", "momentum", -1), ("thermal", "momentum", 1), ("classical", "momentum", 0)]:
        s = getattr(g, kind)(0.1, 1.0)
        unit = 1 if plane == "position" else 5
        x = np.linspace(-1.5, 1.5, 61) * unit
        extra = s.image(plane, np.array(F) * unit, x, x) / s.click(plane, np.array(F) * unit) - s.beam(plane, x, x)
        i, j = np.unravel_index(np.argmax(extra), extra.shape)
        if where:
            assert 0.2 <= where * x[i] / unit <= 0.6 and 0.1 <= where * x[j] / unit <= 0.9
        else:
            assert abs(extra).max() < 1e-12
    s = g.entangled(0.1, 1.0)
    for call in (lambda: g.entangled(0, 1), lambda: g.classical(2.1, 1), lambda: g.thermal(1, -1), lambda: s.parts("time"),
                 lambda: s.click("position", [[1, 0, 0, 1]]), lambda: s.image("position", [[0, 1, 0]], 0.0, 0.0)):
        with pytest.raises(ValueError):
            call()


# --- paths --------------------------------------------------------------------------------------------------------------------
def test_paths_add_up_to_the_propagator(qm):
    k = qm.paths.kinked(0.8, 1.7, 1.2, 0.4)
    a, b = 0.3, -0.9
    want = k.whole.kernel(a, b)
    assert abs(k.opening(a, b, -math.inf, math.inf) - want) < 1e-13 * abs(want)
    # Arrows on a grid of kinks, faded out softly far from the straight path. A sharp end leaves an error that dies only as 1/reach.
    at = k.straight(a, b)
    errors = []
    for reach in (6, 12, 24):
        y = at + k.zone * np.arange(-reach, reach, 0.004)
        fade = np.cos(math.pi * (y - at) / (2 * reach * k.zone)) ** 2
        errors.append(abs(np.sum(k.arrow(a, y, b) * fade) * 0.004 * k.zone / want - 1))
        sharp = abs(k.opening(a, b, at - reach * k.zone, at + reach * k.zone) / want - 1)
        assert 0.15 / reach < sharp < 0.35 / reach
    assert errors[2] < 1e-3 and errors[0] > 3 * errors[1] > 9 * errors[2]
    # Two openings are the sum of two, and the straight path has the least action.
    parts = k.opening(a, b, -2, 0.1) + k.opening(a, b, 0.1, 3)
    assert abs(parts - k.opening(a, b, -2, 3)) < 1e-14
    assert k.action(a, at, b) == pytest.approx(k.whole.action(a, b), rel=1e-14) and k.action(a, at + k.zone, b) == pytest.approx(k.whole.action(a, b) + math.pi * 0.4)


def test_random_paths_average_to_the_closed_form(qm):
    kinks, spread, hbar, m, dt = 5, 0.7, 0.3, 1.4, 0.2
    r = np.random.default_rng(11)
    t = np.arange(kinks + 2) * dt
    straight = 0.4 + (1.1 - 0.4) * t / t[-1]
    total = 0
    N = 4000
    for _ in range(N):
        walk = np.concatenate([[0], np.cumsum(r.normal(size=kinks + 1))]) * math.sqrt(hbar * spread * dt / m)
        x = straight + walk - walk[-1] * t / t[-1]
        extra = qm.paths.action(x, dt, m) - qm.paths.action(straight, dt, m)
        assert extra >= 0
        total += np.exp(1j * extra / hbar)
    assert abs(total / N - qm.paths.mean_arrow(kinks, spread)) < 4 / math.sqrt(N)


def test_action_of_a_fine_zigzag_in_a_spring(qm):
    omega, T, n = 1.3, 0.9, 2000
    t = np.linspace(0, T, n + 1)
    x = (0.5 * np.sin(omega * (T - t)) - 0.8 * np.sin(omega * t)) / math.sin(omega * T)
    want = omega / (2 * math.sin(omega * T)) * ((0.5**2 + 0.8**2) * math.cos(omega * T) + 2 * 0.5 * 0.8)
    assert qm.paths.action(x, T / n, V=omega**2 * x**2 / 2) == pytest.approx(want, rel=1e-6)


# --- two particles at a beam splitter -----------------------------------------------------------------------------------------
@FAST
@given(st.floats(0, 1), st.floats(0, 1))
def test_beam_splitter_outcomes(qm, overlap, R):
    for statistics in ("bosons", "fermions"):
        p = qm.hom.probabilities(overlap, R, statistics)
        assert min(p.values()) >= -1e-15 and math.isclose(sum(p.values()), 1, rel_tol=1e-14)
    p, plain = (qm.hom.probabilities(o, R)["coincidence"] for o in (overlap, 0))
    assert math.isclose(p, plain * (1 - qm.hom.visibility(overlap, R)), abs_tol=1e-14)
    # Pulses with a random phase never dip below a half.
    assert 0.5 <= qm.hom.classical(overlap, R) <= 1


def test_the_dip_is_as_deep_as_the_photons_are_alike(qm):
    h = qm.hom
    assert h.probabilities(h.overlap(0, 2.0))["coincidence"] == 0
    assert h.probabilities(1, statistics="fermions")["coincidence"] == 1
    assert h.visibility(h.overlap(0, 1.0, purity=0.6)) == pytest.approx(0.6)
    assert h.visibility(h.overlap(0, 1.0, angle=math.pi / 3)) == pytest.approx(0.25)
    assert h.classical(1) == 0.5
    # A less pure photon of the same colour is longer, so its dip is wider as well as shallower.
    assert h.overlap(1.0, 1.0, purity=0.5) / 0.5 == pytest.approx(h.overlap(0.5, 1.0))
    for call in (lambda: h.overlap(0, 0), lambda: h.overlap(0, 1, purity=1.2), lambda: h.probabilities(1.1), lambda: h.probabilities(1, 2),
                 lambda: h.probabilities(1, 0.5, "anyons"), lambda: h.visibility(-0.1), lambda: h.classical(0.5, -1)):
        with pytest.raises(ValueError):
            call()


# --- quantum reference frames ---------------------------------------------------------------------------------------------------
def _spread(psi, dx, distance):
    """How likely each value of an integer combination of the two positions is."""
    n = psi.shape[0]
    i, j = np.meshgrid(np.arange(n) - n // 2, np.arange(n) - n // 2, indexing="ij")
    return np.bincount((distance(i, j) % n).ravel(), (abs(psi) ** 2).ravel(), n)


def test_jumping_between_frames(qm):
    r = np.random.default_rng(2)
    n = 32
    psi = r.normal(size=(n, n)) + 1j * r.normal(size=(n, n))
    seen = qm.frames.change(psi)
    assert math.isclose(np.sum(abs(seen) ** 2), np.sum(abs(psi) ** 2), rel_tol=1e-13)
    # From the lab to A, on to B, and back to the lab.
    assert np.array_equal(qm.frames.change(qm.frames.change(seen)), psi)
    # Every distance is as likely in one frame as in the other: B from A, and A from the lab.
    assert np.allclose(_spread(psi, 1, lambda a, b: b - a), _spread(seen, 1, lambda b, c: b), rtol=1e-12)
    assert np.allclose(_spread(psi, 1, lambda a, b: a), _spread(seen, 1, lambda b, c: -c), rtol=1e-12)
    assert np.allclose(_spread(psi, 1, lambda a, b: b), _spread(seen, 1, lambda b, c: b - c), rtol=1e-12)


def test_superposition_and_entanglement_trade_places(qm):
    g = qm.Grid2D.periodic(128, 16.0)
    lump = lambda at: qm.packets.free_gaussian(0.3, at).psi(g.x)
    # A in two places and B in one: no entanglement in the lab, and B entangled with the lab as seen from A.
    psi = g.normalize(g.product(lump(-2) + lump(2), lump(1)))
    seen = qm.frames.change(psi)
    assert qm.frames.purity(psi) == pytest.approx(1, rel=1e-12)
    assert qm.frames.purity(seen) < 0.5
    # A and B in two places together: entangled in the lab. A finds B in one place, and only the lab in two.
    sharp = np.zeros((128, 128))
    sharp[64 - 16, 64 - 8] = sharp[64 + 16, 64 + 24] = 1
    assert qm.frames.purity(sharp) == pytest.approx(0.5)
    seen = qm.frames.change(sharp)
    assert qm.frames.purity(seen) == pytest.approx(1)
    assert seen[64 + 8, 64 + 16] == seen[64 + 8, 64 - 16] == 1
    for bad in (np.ones((3, 3)), np.ones((4, 6)), np.zeros((4, 4))):
        with pytest.raises(ValueError):
            qm.frames.purity(bad)


# --- a lattice, and a force along it ----------------------------------------------------------------------------------------------
def test_lattice_bands(qm):
    free, deep = qm.lattice.optical(0.0), qm.lattice.optical(30 * math.pi**2 / 2)
    k = np.linspace(-3, 3, 13)
    assert np.allclose(free.energy(k), k**2 / 2, rtol=1e-12, atol=1e-12) and free.gap < 1e-12
    # Deep wells are nearly springs, and nearly flat bands.
    assert deep.energy(0.0) == pytest.approx(math.sqrt(30) * deep.recoil, rel=0.06) and deep.width < 1e-2 * deep.recoil
    l = qm.lattice.optical(12.0, 1.3, 0.8, 1.1)
    h = 1e-5
    for band in (0, 1):
        slope = (l.energy(0.9 + h, band) - l.energy(0.9 - h, band)) / (2 * h)
        assert l.velocity(0.9, band) == pytest.approx(slope / 1.1, rel=1e-7)
        assert l.energy(0.9, band) == pytest.approx(l.energy(0.9 + 4 * math.pi / 1.3, band), rel=1e-12)
    g = qm.Grid.periodic(1024, 64 * 1.3)
    for band in (0, 1):
        psi = l.packet(g, 1.3 * 4, 3.0, 0.2, band)
        assert g.norm(psi) == pytest.approx(1) and l.populations(psi, g, 3)[band] == pytest.approx(1, abs=1e-12)
    m = g.moments(l.packet(g, 1.3 * 4, 3.0))
    assert m["mean"] == pytest.approx(5.2, abs=1e-9) and m["sigma"] == pytest.approx(3.0, rel=0.02)


def test_lattice_at_the_edge_of_the_zone(qm):
    # The lowest crystal momentum of an even number of cells is −π/d. Rounding must not take it for +π/d, whose plane waves have other numbers.
    # A packet so wide that it has this momentum alone is then a state of the lattice, with the energy of the band there.
    for d in (0.35, 0.7, 1.0, 1.1, 1.7):
        for cells in (2, 6, 8, 10, 12, 18, 20):
            l, g = qm.lattice.optical(10 * (math.pi / d) ** 2 / 2, d), qm.Grid.periodic(32 * cells, cells * d)
            psi = l.packet(g, 0.0, 3 * cells * d, math.pi / d)
            moved = g.from_k(g.to_k(psi) * g.k**2 / 2) + l.potential(g.x) * psi
            assert g.norm(moved - l.energy(math.pi / d) * psi) < 1e-9 * l.depth, (d, cells)
            assert np.max(np.abs(l.populations(psi, g, 3) - [1, 0, 0])) < 1e-12, (d, cells)


@pytest.mark.parametrize("push", [0.1, 0.3, 1.0])
def test_bloch_oscillation_and_zener_tunnelling(qm, push):
    """A wave packet carried by the full Schrödinger equation, against the band's own predictions."""
    l = qm.lattice.optical(math.pi**2)
    force = push * l.gap**2 / 4
    period, n = l.bloch_period(force), 1500
    g = qm.Grid.periodic(2048, 128.0)
    psi = l.packet(g, 0.0, 3.0)
    s = qm.evolve1d.split_step(g, l.potential(g.x) - force * g.x, period / n)
    half = s.step(psi, n // 2)
    end = s.step(half, n // 2)
    lost = 1 - l.populations(end, g, 1)[0]
    assert lost == pytest.approx(l.zener(force), abs=0.004)
    if push == 0.1:   # hardly anything tunnels, so it swings out by width/force and comes back
        assert g.moments(half)["mean"] == pytest.approx(l.swing(force), rel=0.05)
        assert abs(g.moments(end)["mean"]) < 0.02 * l.swing(force)


def test_lattice_errors(qm):
    l, g = qm.lattice.optical(5.0), qm.Grid.periodic(64, 8.0)
    for call in (lambda: qm.lattice.optical(-1), lambda: qm.lattice.optical(1, 0), lambda: l.energy(0.0, -1), lambda: l.energy(0.0, 13), lambda: l.zener(0),
                 lambda: l.packet(qm.Grid.periodic(64, 8.5)), lambda: l.packet(qm.Grid.dirichlet(64, 0, 8)), lambda: l.packet(g, 0, 0), lambda: l.populations(np.ones(64), g, 0)):
        with pytest.raises(ValueError):
            call()


# --- Grover's search ---------------------------------------------------------------------------------------------------------------
@pytest.mark.parametrize("n, places", [(6, [37]), (8, [3, 77, 200]), (10, [0])])
def test_grover_against_a_circuit(qm, n, places):
    """The whole register, with Hadamards on every qubit instead of a reflection written down."""
    def spread(psi):
        for q in range(n):
            a = psi.reshape(-1, 2, 2**q)
            psi = (np.stack([a[:, 0] + a[:, 1], a[:, 0] - a[:, 1]], axis=1) / math.sqrt(2)).reshape(-1)
        return psi

    s = qm.grover.search(2**n, len(places))
    psi = spread(np.eye(2**n)[0])
    other = next(i for i in range(2**n) if i not in places)
    for k in range(s.best + 4):
        v = s.amplitudes(k)
        assert abs(v["marked"] - psi[places[0]]) < 1e-12 and abs(v["rest"] - psi[other]) < 1e-12
        assert s.success(k) == pytest.approx(np.sum(psi[places] ** 2), abs=1e-12)
        psi[places] *= -1
        psi = spread(psi)
        psi[1:] *= -1
        psi = spread(psi)


@FAST
@given(st.integers(2, 5000), st.data())
def test_grover_between_steps_and_at_its_best(qm, items, data):
    s = qm.grover.search(items, data.draw(st.integers(1, items)))
    for steps in (0.2, 0.5, 0.8, 1, 3.7):
        v = s.amplitudes(steps)
        assert s.marked * abs(v["marked"]) ** 2 + (items - s.marked) * abs(v["rest"]) ** 2 == pytest.approx(1)
    top = s.success(s.best)
    assert top >= s.success(s.best + 1) - 1e-9 and top >= max(s.marked / items, 1 - s.marked / items) - 1e-9
    assert s.best <= math.pi / 4 * math.sqrt(items / s.marked) + 1e-9
    assert s.classical(items) == 1 and s.classical(1) == pytest.approx(s.marked / items)


# --- Shor's algorithm ----------------------------------------------------------------------------------------------------------------
@pytest.mark.parametrize("base, modulus", [(2, 15), (2, 21), (3, 35), (5, 33)])
def test_shor_register_against_numpy(qm, base, modulus):
    t = qm.shor.qubits(modulus)
    size = 2**t
    assert size >= modulus**2 > size / 2
    values = np.array([pow(base, x, modulus) for x in range(size)])
    r = len(set(values))
    assert qm.shor.order(base, modulus) == r
    reg = qm.shor.register(r, t)
    total = np.zeros(size)
    for x0 in range(r):
        comb = values == values[x0]
        assert reg.teeth(x0) == comb.sum()
        psi = np.fft.ifft(comb / math.sqrt(comb.sum()), norm="ortho")
        total += comb.mean() * abs(psi) ** 2
        for c in (0, 1, size // r, size - 1):
            assert abs(reg.amplitude(c, x0) - psi[c]) < 1e-12
    assert np.allclose(reg.probabilities(), total, atol=1e-14) and total.sum() == pytest.approx(1)


def test_shor_reads_every_good_peak(qm):
    """At the reading nearest to s/r, with s and r without a common factor, the period always comes out."""
    for base, modulus in [(2, 15), (2, 21), (2, 35), (3, 91)]:
        r, t = qm.shor.order(base, modulus), qm.shor.qubits(modulus)
        reg = qm.shor.register(r, t)
        for s in range(r):
            c = round(s * 2**t / r) % 2**t
            assert reg.probability(c) > 4 / math.pi**2 / r - 1e-3
            found = qm.shor.period(c, t, base, modulus)
            assert found == r if math.gcd(s, r) == 1 else found in (0, r)
    assert qm.shor.factors(7, 4, 15) == [3, 5] and qm.shor.factors(2, 12, 91) == [7, 13]
    assert qm.shor.factors(14, 2, 15) == [] and qm.shor.factors(4, 3, 21) == [] and qm.shor.factors(2, 0, 21) == []
    # The best period at a perfect length of register: the peaks sit on whole readings, and half of them carry the period 4.
    assert qm.shor.chance(7, 15) == pytest.approx(0.5) and qm.shor.chance(14, 15) == 0


def test_grover_and_shor_errors(qm):
    s, r = qm.grover.search(16), qm.shor.register(6, 9)
    for call in (lambda: qm.grover.search(0), lambda: qm.grover.search(4, 5), lambda: qm.grover.search(4, 0), lambda: s.amplitudes(-1), lambda: s.classical(-1),
                 lambda: qm.shor.order(6, 21), lambda: qm.shor.order(2, 1), lambda: qm.shor.qubits(10**4), lambda: qm.shor.register(0, 4), lambda: qm.shor.register(17, 4),
                 lambda: qm.shor.register(2, 27), lambda: r.teeth(6), lambda: r.amplitude(512), lambda: r.amplitude(0, 0, 87), lambda: r.probability(-1),
                 lambda: qm.shor.convergents(512, 9, 21), lambda: qm.shor.factors(2, -1, 21), lambda: qm.shor.power(2, -1, 21)):
        with pytest.raises(ValueError):
            call()


# --- two trapped ions ------------------------------------------------------------------------------------------------------------------
@pytest.mark.parametrize("loops", [1, 2, 5])
def test_ion_gate_closes_its_loops(qm, loops):
    d = qm.ions.design(0.3, loops)
    for nbar in (0, 4, 50):    # how warm the ions start does not matter at the end
        g = qm.ions.gate(0.3, d["detuning"], nbar)
        assert g.loop_time * loops == pytest.approx(d["time"]) and g.phase(d["time"]) == pytest.approx(math.pi / 2)
        assert abs(g.displacement(d["time"])) < 1e-12 and g.fidelity(d["time"]) == pytest.approx(1)
        assert g.fidelity(0) == pytest.approx(0.5) and g.populations(0)["both0"] == 1
    small = 1e-3 / d["time"]
    hot = qm.ions.gate(0.3, d["detuning"], 0, small)
    assert 1 - hot.fidelity(d["time"]) == pytest.approx(small * d["time"] / (2 * loops), rel=1e-2)   # Γ T/2K for K loops


def test_ion_gate_with_a_noisy_field(qm):
    """The master equation for one block of the state at a time, with the motion in its number basis."""
    g, delta, nbar, rate, t, n = 0.4, 0.9, 0.3, 0.15, 5.0, 26
    a = np.diag(np.sqrt(np.arange(1, n)), 1)
    up = a.T
    loss = (a.T @ a + a @ a.T) / 2
    loss[-1, -1] = (n - 1) / 2     # the last level cannot be raised
    start = np.diag((nbar / (nbar + 1)) ** np.arange(n) / (nbar + 1)).astype(complex)
    push = lambda s: g * (up * np.exp(1j * delta * s) + a * np.exp(-1j * delta * s))
    traces = {}
    for m, k in ((1, 0), (1, -1)):
        def f(s, r):
            H = push(s)
            return -1j * (m * H @ r - k * r @ H) + rate * (a @ r @ up + up @ r @ a - loss @ r - r @ loss)
        r, steps = start.copy(), 500
        h = t / steps
        for i in range(steps):
            s = i * h
            k1 = f(s, r); k2 = f(s + h / 2, r + h / 2 * k1); k3 = f(s + h / 2, r + h / 2 * k2); k4 = f(s + h, r + h * k3)
            r = r + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
        traces[m - k] = np.trace(r)
    gate = qm.ions.gate(g, delta, nbar, rate)
    assert traces[1] == pytest.approx(np.exp(1j * gate.phase(t) - gate.blur(t)), abs=2e-5)
    assert traces[2] == pytest.approx(math.exp(-4 * gate.blur(t)), abs=2e-5)


def test_ion_errors(qm):
    for call in (lambda: qm.ions.gate(0, 1), lambda: qm.ions.gate(1, 0), lambda: qm.ions.gate(1, 1, -1), lambda: qm.ions.gate(1, 1, 0, -1), lambda: qm.ions.design(1, 0), lambda: qm.ions.design(-1)):
        with pytest.raises(ValueError):
            call()


# --- the quantum Zeno effect -------------------------------------------------------------------------------------------------------
def test_watching_a_driven_atom(qm):
    z = qm.zeno
    assert z.driven(1) == pytest.approx(0, abs=1e-15) and z.population(1) == pytest.approx(0, abs=1e-15)
    for n in (2, 5, 64, 10**6):
        assert z.driven(n) == pytest.approx(math.cos(math.pi / (2 * n)) ** (2 * n), rel=1e-9)
        assert z.driven(n) == pytest.approx(math.exp(-(math.pi**2) / (4 * n)), rel=1.1 / n)   # 1 − π²/4n for many looks
        assert z.population(n) >= z.driven(n) - 1e-9   # some leave and come back


def test_watching_a_decay(qm):
    # Slow looks change nothing; looks inside the memory of the band slow the decay in proportion to their spacing.
    d = qm.zeno.decay(1.0, 200.0)
    assert d.watched(2.0, 10) == pytest.approx(d.survival(2.0), rel=0.06) and d.survival(2.0) == pytest.approx(math.exp(-2), rel=0.02)
    t = 1e-3 / 200
    assert d.watched_rate(t) == pytest.approx(200 * t / 2, rel=1e-2)
    assert 1 - d.survival(t) == pytest.approx((t / d.zeno_time) ** 2, rel=1e-2)
    # Off resonance, looking at the right pace speeds the decay up.
    off = qm.zeno.decay(0.2, 1.0, 5.0)
    assert off.watched_rate(0.4) > 3 * off.golden > 0 and off.watched_rate(1e-3) < off.golden
    # Critical damping, where the two rates of the closed form meet.
    c = qm.zeno.decay(0.5, 1.0)
    assert c.amplitude(3.0) == pytest.approx(math.exp(-1.5) * 2.5, rel=1e-12)
    assert qm.zeno.decay(0.5 * (1 + 1e-9), 1.0).amplitude(3.0) == pytest.approx(c.amplitude(3.0), rel=1e-8)
    for call in (lambda: qm.zeno.driven(0), lambda: qm.zeno.population(1.5), lambda: qm.zeno.decay(0, 1), lambda: qm.zeno.decay(1, -1),
                 lambda: d.watched(1, 0), lambda: d.watched_rate(0)):
        with pytest.raises(ValueError):
            call()


def test_a_slow_decay_and_close_looks(qm):
    # Where the rate, or what one look finds gone, is lost beside 1. The values are mpmath's, with 80 digits.
    z = qm.zeno
    assert z.decay(1e-12, 1).amplitude(1e12) == pytest.approx(0.60653065971278506, rel=1e-14)
    assert z.decay(1e-9, 2, -3000).survival(5e15) == pytest.approx(0.10836813025204759, rel=1e-11)
    for rate, width, detuning, interval, want in [(0.5, 1, 0, 1e-3, 2.4991669790417188e-4), (1e-12, 1, 0, 1, 3.6787944117146191e-13), (1, 1, 5, 1e-7, 4.9999998333332373e-8),
                                                  (1e-9, 2, -3000, 1e-3, 4.4218312328891555e-13), (1, 1, 0, 1e-10, 4.9999999998333335e-11), (1e-12, 1, 0, 1e12, 9.9999999999949998e-13)]:
        d = z.decay(rate, width, detuning)
        assert d.watched_rate(interval) == pytest.approx(want, rel=1e-11)
        assert d.watched(1e9 * interval, 10**9) == pytest.approx(math.exp(-1e9 * interval * want), rel=1e-10)
    # One formula holds through critical damping, and on both sides of where its parts change over from a series.
    for rate in (0.3, 0.5, 0.5 + 1e-13, 0.7, 40.0):
        d = z.decay(rate, 1.0)
        for t in (0.0, 1e-9, 0.2, 0.5, 1.0, 1.5, 4.0):
            g = cmath.sqrt(1 - 2 * rate)
            want = cmath.exp(-t / 2) * (cmath.cosh(g * t / 2) + (cmath.sinh(g * t / 2) / g if g else t / 2))
            assert d.amplitude(t) == pytest.approx(want, abs=1e-14)
            assert d.watched(t, 1) == pytest.approx(d.survival(t), abs=1e-14)
    assert z.decay(3, 1).watched(0, 5) == 1
    # A band so narrow that the level swings back and forth many times: a cosine that dies off slowly.
    narrow = z.decay(2.0**60, 2.0**-60)
    assert narrow.amplitude(1e3) == pytest.approx(math.cos(1e3 / math.sqrt(2)), abs=1e-12)
    assert narrow.watched(1e3, 1) == pytest.approx(narrow.survival(1e3), rel=1e-11)
    for rate in (0.6, 7.0, 1e6, 2.0**104):       # with no detuning the amplitude is real, however fast it swings
        assert all(abs(z.decay(rate, 1.0).amplitude(t).imag) < 1e-15 for t in (0.1, 1.0, 2.7))
    fast = z.decay(2.0**105, 1.0)
    assert fast.survival(1.0) == pytest.approx(math.exp(-1) * math.cos(2.0**52) ** 2, rel=1e-9)
    assert fast.watched(1.0, 1) == pytest.approx(fast.survival(1.0), rel=1e-9)


# --- atoms that arrive together or apart --------------------------------------------------------------------------------------------
def test_bunching(qm):
    h = qm.hbt
    # Metastable helium from a source 12 µm across, 0.36 s later: half a millimetre, and a third more for the lighter isotope.
    hbar, m4 = 1.054571817e-34, 6.6464731e-27
    four = h.length(12e-6, 0.358, m4, hbar)
    assert four == pytest.approx(0.47e-3, rel=0.01) and h.length(12e-6, 0.358, 0.75 * m4, hbar) == pytest.approx(4 / 3 * four)
    assert h.g2(0.0, 1.0) == 2 and h.g2(0.0, 1.0, "fermions") == 0 and h.g2(0.3, 1.0, "coherent") == 1
    # A blurred detector keeps the area under the bump, in one dimension and in two.
    d = np.linspace(-20, 20, 4001)
    for axes, weight in ((1, np.ones_like(d)), (2, np.abs(d))):
        area = [np.sum((h.g2(d, 1.0, "bosons", blur, axes) - 1) * weight) for blur in (0.0, 1.5)]
        assert area[1] == pytest.approx(area[0], rel=1e-4)
    for call in (lambda: h.length(0, 1), lambda: h.g2(0, 0), lambda: h.g2(0, 1, "anyons"), lambda: h.g2(0, 1, "bosons", -1), lambda: h.g2(0, 1, "bosons", 0, 0),
                 lambda: h.filling(-1, 1)):
        with pytest.raises(ValueError):
            call()


# --- a spin of any size -------------------------------------------------------------------------------------------------------------
@pytest.mark.parametrize("j", [0, 0.5, 1, 7.5, 40])
def test_turning_a_spin(qm, j):
    n = int(2 * j + 1)
    d, e = qm.spin.rotation(j, 0.9), qm.spin.rotation(j, 0.4)
    assert np.allclose(d @ d.T, np.eye(n), atol=1e-12)
    assert np.allclose(d @ e, qm.spin.rotation(j, 1.3), atol=1e-12)
    m = j - np.arange(n)
    assert np.allclose((d**2).T @ m, m * math.cos(0.9), atol=1e-11)      # the mean of what is found turns like an arrow
    k = qm.spin.kernel(j)
    assert np.sum(k) == pytest.approx(1)
    # The kernel is a traceable operator with Tr Δ² = 2j + 1, which is what makes overlaps of states overlaps of pictures.
    assert np.sum(k**2) == pytest.approx(n)


def test_pictures_of_a_spin_from_husimi_to_p(qm):
    kernel = qm.spin.kernel
    for n in (1, 2, 7, 40, 400):
        q, p = kernel(n / 2, -1), kernel(n / 2, 1)
        assert np.allclose(q, np.eye(n + 1)[0], atol=1e-14)                                         # the chance to find all of them up
        want = [(-1) ** i * math.comb(n + 1, i + 1) for i in range(n + 1)]
        assert np.allclose(p / np.array(want, dtype=float), 1, atol=1e-12)
        assert np.array_equal(kernel(n / 2), kernel(n / 2, 0))
    for s in (-0.7, 0.2, 0.9):
        # Overlaps come from one picture at s and the other at −s: Tr Δ(s)Δ(−s) = 2j + 1.
        assert kernel(20, s) @ kernel(20, -s) == pytest.approx(41)
        assert np.sum(kernel(20, s)) == pytest.approx(1, abs=1e-15 * np.abs(kernel(20, s)).max() + 1e-12)
    for call in (lambda: kernel(1, 1.01), lambda: kernel(1, -2), lambda: kernel(1, math.nan)):
        with pytest.raises(ValueError):
            call()


ONE, TWO = [[0, 0, 0], [0, 0, 0], [0, 0, 1]], [[0, 0, 0], [0, 0, 1], [0, 1, 0]]


def test_evolving_a_spin(qm):
    s = qm.spin
    start = s.twisted(30, 0)
    assert np.allclose(s.evolve(start, 0.3, twist=ONE), s.twisted(30, 0.3), atol=1e-13)
    assert np.allclose(np.abs(s.evolve(start, math.pi / 2, field=(0, 1, 0))), np.eye(31)[-1], atol=1e-12)          # about y, from x to −z
    b, x = np.array([0.3, -1.0, 0.4]), np.array([[0.1, 0.02, 0.05], [0.02, -0.03, 0.01], [0.05, 0.01, 0.07]])
    there = s.evolve(start, 0.7, b, x)
    assert np.allclose(s.evolve(s.evolve(start, 0.3, b, x), 0.4, b, x), there, atol=1e-12)
    assert np.allclose(s.evolve(there, -0.7, b, x), start, atol=1e-12)
    for n, angle in ((2, 0.3), (9, 0.25), (200, 0.03)):
        want, got = s.twist(n, angle), s.squeezing(s.twisted(n, angle))
        for key in want:
            assert got[key] == pytest.approx(want[key], rel=1e-10)
    # Turning the whole thing changes none of its figures but the tilt.
    turned = s.evolve(s.twisted(9, 0.25), 1.0, field=(0.3, 0.7, -0.4))
    a, c = s.squeezing(turned), s.squeezing(s.twisted(9, 0.25))
    assert all(a[key] == pytest.approx(c[key], rel=1e-10) for key in ("mean", "least", "most", "wineland", "fisher"))


def test_the_best_that_each_way_of_squeezing_does(qm):
    s = qm.spin
    n = 400
    start = s.twisted(n, 0)
    # Two axes: Heisenberg's scaling. Kajtoch and Witkowska, Physical Review A 92, 013623 (2015), put the largest Fisher information at
    # χt = ln(2πn)/2n with about 0.67 n², and the best squeezing goes as 1/n; the variance stops near ½ (Kitagawa and Ueda).
    late = math.log(2 * math.pi * n) / (2 * n)
    f = [s.squeezing(s.evolve(start, late * v, twist=TWO))["fisher"] / n for v in (0.9, 1.0, 1.1)]
    assert f[1] == max(f) and f[1] == pytest.approx(0.67, rel=0.06)
    def best(size):
        at = s.twisted(size, 0)
        return min((s.squeezing(s.evolve(at, math.log(2 * math.pi * size) / (2 * size) * v, twist=TWO)) for v in np.linspace(0.6, 0.8, 21)), key=lambda q: q["wineland"])
    small, large = best(100), best(400)
    assert math.log(small["wineland"] / large["wineland"]) / math.log(4) == pytest.approx(1, abs=0.03)
    assert large["least"] * n / 4 == pytest.approx(0.5, abs=0.06)
    # Rings: all spins half up and half down know n²/2 + n of an angle about an axis across z, and have no arrow.
    ring = s.squeezing(np.eye(41)[20])
    assert ring["fisher"] == pytest.approx(20 + 1) and ring["wineland"] == math.inf and ring["least"] == 0
    assert s.squeezing([1, 0, 0, 0, 0, 0, 1])["fisher"] == pytest.approx(6)      # a cat
    psi = [1, 1j]
    for call in (lambda: s.evolve(psi, 1, (0, 0)), lambda: s.evolve(psi, 1, twist=[[0, 1, 0], [0, 0, 0], [0, 0, 0]]), lambda: s.evolve(psi, math.inf), lambda: s.evolve(psi, 1e7, (0, 0, 1)),
                 lambda: s.evolve([1], 1), lambda: s.moments([0, 0]), lambda: s.squeezing([1]), lambda: s.moments(np.ones(1002)), lambda: s.moments([math.nan, 1])):
        with pytest.raises(ValueError):
            call()


def test_twisting(qm):
    s = qm.spin
    for n in (2, 5, 40):
        z = n / 2 - np.arange(n + 1)
        flat = np.abs(s.twisted(n, 0.3)) ** 2
        assert np.sum(flat) == pytest.approx(1) and flat @ z**2 == pytest.approx(n / 4)
        t = s.twist(n, 0.0)
        assert (t["mean"], t["least"], t["most"], t["wineland"]) == (1, 1, 1, 1)
    assert s.twist(1000, 0.9)["wineland"] == math.inf  # a mean so small that its square is no double
    assert s.twist(2, math.pi / 2)["wineland"] == pytest.approx(0.5)
    # The best that twisting does falls as n^(−2/3): Kitagawa and Ueda find (n/3)^(−2/3)/2 for many spins, at an angle 12^(1/6) (n/2)^(−2/3)/2.
    n = 1000
    a = np.linspace(0.005, 0.03, 500)
    best = min(a, key=lambda v: s.twist(n, v)["least"])
    assert s.twist(n, best)["least"] == pytest.approx((n / 3) ** (-2 / 3) / 2, rel=0.08)
    assert best == pytest.approx(12 ** (1 / 6) * (n / 2) ** (-2 / 3) / 2, rel=0.02)
    for call in (lambda: s.rotation(0.3, 1), lambda: s.rotation(-1, 1), lambda: s.kernel(201), lambda: s.twisted(1, 1), lambda: s.twist(2.5, 1), lambda: s.twist(1001, 1)):
        with pytest.raises(ValueError):
            call()


# --- a condensate --------------------------------------------------------------------------------------------------------------------
def test_condensation(qm):
    c = qm.condensate
    ideal, real = c.trap(1e5, 0.25, 1.0), c.trap(1e5, 0.25, 1.0, 0.002)
    assert ideal.fraction(0.5) == 0.875 and ideal.fraction(1.0) == ideal.fraction(1.4) == 0
    assert real.eta == pytest.approx(1.57 * (1e5 ** (1 / 6) * 0.002 / real.length) ** 0.4, rel=0.002)
    assert 0 < real.fraction(0.5) < 0.875 and real.fraction(0.999) < 0.01
    assert c.polylog(3, ideal.fugacity(1.3)) == pytest.approx(c.polylog(3, 1.0) / 1.3**3)
    for trap in (ideal, real):
        for t in (0.4, 1.2):
            for flight in (0.0, 9.0):
                (sa, sr), (ra, rr) = trap.cloud(t, flight), trap.core(min(t, 0.9), flight)
                x, y = np.linspace(-8 * sa, 8 * sa, 401), np.linspace(-8 * sr, 8 * sr, 401)
                cell = (x[1] - x[0]) * (y[1] - y[0])
                assert np.sum(trap.column(x, y, t, flight)["thermal"]) * cell == pytest.approx((1 - trap.fraction(t)) * 1e5, rel=1e-6)
                x, y = np.linspace(-7 * ra, 7 * ra, 1401), np.linspace(-7 * rr, 7 * rr, 1401)
                cell = (x[1] - x[0]) * (y[1] - y[0])
                assert np.sum(trap.column(x, y, t, flight)["core"]) * cell == pytest.approx(trap.fraction(t) * 1e5, rel=1e-4)
        # In the trap the long axis is the weak one. After a long flight the core is longer across it, and the cloud is round.
        assert trap.core(0.5)[0] > trap.core(0.5)[1] and trap.core(0.5, 400.0)[0] < trap.core(0.5, 400.0)[1]
        cloud = trap.cloud(0.5, 400.0)
        assert cloud[0] == pytest.approx(cloud[1], rel=1e-3)
    # Castin and Dum for a long cigar: b_radial = √(1 + ω²t²), and the axis hardly grows.
    cigar = c.trap(1e5, 0.001, 1.0, 0.002)
    assert np.allclose(cigar.scales(30.0), [1, math.hypot(1, 30)], rtol=2e-3)
    for call in (lambda: c.trap(0, 1, 1), lambda: c.trap(1, 1, 1, -1), lambda: ideal.fraction(0), lambda: ideal.scales(-1), lambda: ideal.cloud(0.5, -1), lambda: ideal.column([0.0], [0.0], 2, -1), lambda: c.polylog(5, 0.5), lambda: c.polylog(2, 1.1)):
        with pytest.raises(ValueError):
            call()


def test_interactions_push_atoms_out_of_the_condensate(qm):
    """The first-order term against the integral it comes from: thermal atoms in the trap plus twice the mean field of the core."""
    c = qm.condensate
    g32 = lambda z: sum(z**k / k**1.5 for k in range(1, 4001))
    v = (np.arange(6000) + 0.5) * 40 / 6000
    lost = lambda mu: 2 / math.sqrt(math.pi) * np.sum(np.sqrt(v) * g32(np.exp(-np.abs(v - mu)))) * 40 / 6000
    small = 0.004
    # The part inside the core adds a term of order mu^(3/2), so mu has to be small to see the slope ζ(2) alone.
    slope = (lost(small) - lost(0.0)) / small
    assert slope == pytest.approx(math.pi**2 / 6, rel=0.2)
    t = 0.6
    trap = c.trap(1e6, 1.0, 1.0, 1e-9)
    f = trap.fraction(t)
    assert (1 - f) == pytest.approx(t**3 + math.pi**2 / 6 / c.polylog(3, 1.0) * trap.chemical(f) / trap.kTc * t**2, rel=1e-9)


# --- a Fermi gas ---------------------------------------------------------------------------------------------------------------------------
def test_a_fermi_gas(qm):
    f, c = qm.fermi, qm.condensate
    for order in (2, 3, 4):       # both ways to add it up meet at 0, and each order is the slope of the next
        assert f.integral(order, 1e-9) == pytest.approx(f.integral(order, -1e-9), rel=1e-8)
        assert f.integral(order, -30) == pytest.approx(math.exp(-30), rel=1e-12)
    for u in (-3.0, -0.2, 0.4, 6.0):
        for order in (2, 3):
            slope = (f.integral(order + 1, u + 1e-4) - f.integral(order + 1, u - 1e-4)) / 2e-4
            assert slope == pytest.approx(f.integral(order, u), rel=1e-7)
    gas = f.trap(1e5, 0.25, 1.0, 0.8, 1.3)
    assert gas.chemical(0) == gas.EF and gas.energy(0) == 0.75 * gas.EF
    assert gas.occupation(0.5 * gas.EF, 0) == 1 and gas.occupation(gas.EF, 0) == 0.5 and gas.occupation(2 * gas.EF, 0) == 0
    # Sommerfeld's expansion for a trap, close to absolute zero.
    t = 0.02
    assert gas.chemical(t) / gas.EF == pytest.approx(1 - (math.pi * t) ** 2 / 3, abs=2e-6)
    assert gas.energy(t) / gas.EF == pytest.approx(0.75 + (math.pi * t) ** 2 / 2, abs=2e-5)
    # Never below what it has at absolute zero nor below that of a classical gas, and close to the latter when it is hot.
    hot = [gas.energy(t) / gas.EF for t in (0.05, 0.2, 0.5, 1.0, 4.0)]
    assert all(e > max(0.75, 3 * t) for e, t in zip(hot, (0.05, 0.2, 0.5, 1.0, 4.0))) and hot[-1] < 12.01
    for t in (0.0, 0.1, 1.2):
        for flight in (0.0, 9.0):
            size = np.maximum(gas.cloud(t, flight), gas.edge(flight) / 6)
            x, y = np.linspace(-9 * size[0], 9 * size[0], 401), np.linspace(-9 * size[1], 9 * size[1], 401)
            cell = (x[1] - x[0]) * (y[1] - y[0])
            seen = gas.column(x, y, t, flight)
            assert np.sum(seen) * cell == pytest.approx(1e5, rel=2e-6)
            assert np.sum(seen * x[:, None] ** 2) * cell / 1e5 == pytest.approx(gas.cloud(t, flight)[0] ** 2, rel=1e-5)
    # As many bosons at the same temperature, both hot: the same cloud, but for one part in some hundreds to either side.
    bosons, t = c.trap(1e5, 0.25, 1.0, 0.0, 0.8, 1.3), 3.0
    share = t * gas.EF / bosons.kTc
    top = [gas.column([0.0], [0.0], t)[0, 0], bosons.column([0.0], [0.0], share)["thermal"][0, 0]]
    assert top[0] < top[1] < 1.01 * top[0]
    for call in (lambda: f.trap(0, 1, 1), lambda: gas.chemical(-0.1), lambda: gas.energy(math.inf), lambda: gas.edge(-1), lambda: gas.cloud(0.5, -1), lambda: gas.column([0.0], [0.0], -1), lambda: f.integral(1, 0.5), lambda: f.integral(2, math.nan)):
        with pytest.raises(ValueError):
            call()


# --- teleportation -----------------------------------------------------------------------------------------------------------------------
def test_teleportation(qm):
    v = [0.36, -0.48, 0.8]
    got = qm.teleport.arrows(v)
    assert np.allclose(np.mean(got, axis=0), 0, atol=1e-16)       # until the bits arrive Bob's qubit says nothing
    for answer in range(4):
        assert np.allclose(qm.teleport.fix(got[answer], answer), v)
        noisy = qm.teleport.fix(qm.teleport.arrows(v, 0.6)[answer], answer)
        assert (1 + np.dot(noisy, v)) / 2 == pytest.approx(qm.teleport.fidelity(0.6))
    assert qm.teleport.fidelity(1 / 3) == pytest.approx(2 / 3)    # as well as measuring and telling does
    for call in (lambda: qm.teleport.arrows([1, 1, 0]), lambda: qm.teleport.arrows([1, 0]), lambda: qm.teleport.arrows(v, 1.1), lambda: qm.teleport.fix(v, 4), lambda: qm.teleport.fidelity(-0.1)):
        with pytest.raises(ValueError):
            call()


def test_teleporting_a_register_and_swapping(qm):
    rng = np.random.default_rng(4)
    psi = rng.normal(size=16) + 1j * rng.normal(size=16)
    psi /= np.linalg.norm(psi)
    seen = np.zeros((16, 16), dtype=complex)
    for answers in itertools.product(range(4), repeat=4):
        there = qm.teleport.register(psi, answers)
        assert np.allclose(qm.teleport.register(there, answers), psi)              # the same half turns again
        seen += np.outer(there, there.conj()) / 256
    assert np.allclose(seen, np.eye(16) / 16)                                      # without the bits Bob has nothing
    pauli = [np.eye(2), np.diag([1, -1]), np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]])]
    assert np.allclose(qm.teleport.register(psi, [3, 1, 0, 2]), np.kron(np.kron(pauli[3], pauli[1]), np.kron(pauli[0], pauli[2])) @ psi)
    v = [0.36, 0.48, 0.8]                                                          # one qubit: the arrow turns as `arrows` says
    one = np.array([np.sqrt(0.9), (0.36 + 0.48j) / 2 / np.sqrt(0.9)])
    for answer in range(4):
        a, b = qm.teleport.register(one, [answer])
        assert np.allclose([2 * (np.conj(a) * b).real, 2 * (np.conj(a) * b).imag, abs(a) ** 2 - abs(b) ** 2], qm.teleport.arrows(v)[answer])
    both = qm.teleport.swap(0.9, 0.7)
    assert np.allclose(np.mean(both, axis=0), 0) and np.allclose(np.abs(both), 0.63)   # nothing shows until the runs are sorted
    assert qm.teleport.intact(1, 12) == 1 and qm.teleport.intact(0, 2) == pytest.approx(1 / 16)
    assert qm.teleport.fidelity(0.4) == pytest.approx((2 * qm.teleport.intact(0.4) + 1) / 3)       # over all states of one qubit
    for call in (lambda: qm.teleport.register(psi, [0, 1, 2]), lambda: qm.teleport.register(psi, [0, 1, 2, 4]), lambda: qm.teleport.register([1.0], []), lambda: qm.teleport.intact(0.5, 0),
                 lambda: qm.teleport.intact(1.5, 1), lambda: qm.teleport.swap(-0.1, 1)):
        with pytest.raises(ValueError):
            call()


# --- Bragg pulses -----------------------------------------------------------------------------------------------------------------------
@pytest.mark.parametrize("order", [1, 2, 3])
def test_a_long_weak_bragg_pulse_has_two_states(qm, order):
    """Where the lattice is weak, the closed form for two states holds, off resonance too."""
    b = qm.bragg
    rabi = [0.05, 0.3, 0.8][order - 1]
    w = b.effective_rabi(order, rabi)
    p = b.pulse(order, rabi, math.pi / w, "square", step=0.1)
    offsets = np.array([0.0, 0.5, 1.0]) * w / (4 * order)
    assert np.allclose(p.transfer(offsets), b.two_level(order, rabi, p.width, offsets), atol=0.02)
    assert b.two_level(order, rabi, p.width) == pytest.approx(1)
    if order == 1:                                             # the area is all that counts, whatever the shape
        for shape, share in (("gaussian", 1 / math.sqrt(2 * math.pi)), ("sine", 2), ("square", 1)):
            half = b.pulse(1, rabi, share * math.pi / 2 / rabi, shape, step=0.2)
            assert half.area == pytest.approx(math.pi / 2)
            assert half.transfer() == pytest.approx(0.5, abs=2e-3)


def test_a_short_bragg_pulse_is_a_phase_grating(qm):
    """With no time to move, every state fills as a Bessel function of the area (Raman-Nath)."""
    area, order = 1.7, 2
    out = qm.bragg.pulse(order, area / 1e-4, 1e-4, "square", step=1e-5).amplitudes()
    bessel = lambda n: np.mean(np.cos(n * (t := (np.arange(4000) + 0.5) * math.pi / 4000) - area * np.sin(t)))
    for m, c in zip(out["orders"], out["psi"]):
        if abs(m) < 9:
            assert abs(c) ** 2 == pytest.approx(bessel(abs(m + order) // 2) ** 2, abs=1e-5)


def test_bragg_symmetries_and_errors(qm):
    b = qm.bragg
    p = b.pulse(3, 15.0, 0.4)
    shares = np.abs(p.amplitudes(0.17)["psi"]) ** 2
    assert shares.sum() == pytest.approx(1, abs=1e-12)
    assert p.transfer(0.17) == pytest.approx(p.transfer(-0.17), abs=1e-12)     # mirrored in space and in time
    path = p.trace([-1, 0, p.end], 0.17)
    assert np.allclose(path["rows"][-1], shares, atol=1e-5) and np.allclose(path["rows"].sum(axis=1), 1)
    assert p.envelope(0.0) == 15 and p.envelope(9.0) == 0
    # Fourth order: half the step, a sixteenth of the error.
    exact = b.pulse(1, 6.0, 0.4, step=0.005).transfer(0.1)
    far, near = (abs(b.pulse(1, 6.0, 0.4, step=s).transfer(0.1) - exact) for s in (0.08, 0.04))
    assert 11 < far / near < 24
    # A pulse much shorter than a step is resolved too, and a stop on the way changes nothing.
    for shape, width in (("sine", 0.01), ("gaussian", 0.002)):
        quick = b.pulse(1, 200.0, width, shape)
        assert quick.transfer() == pytest.approx(b.pulse(1, 200.0, width, shape, step=1e-5).transfer(), abs=1e-6)
        assert quick.trace(np.linspace(quick.start, quick.end, 41))["rows"][-1].tolist() == pytest.approx(np.abs(quick.amplitudes()["psi"]) ** 2, abs=1e-6)
    # Far off resonance nothing happens, however far apart in energy the neighbours are.
    assert b.pulse(1, 300.0, 0.1).transfer(150.0) < 1e-9
    # Strong light shortens the steps by itself: nothing is lost, and the shares stay right.
    for step in (0.2, 1.0):
        strong = np.abs(b.pulse(1, 1000.0, 0.03, step=step).amplitudes(0.1)["psi"]) ** 2
        assert strong.sum() == pytest.approx(1, abs=1e-10)
        assert np.allclose(strong, np.abs(b.pulse(1, 1000.0, 0.03, step=0.01).amplitudes(0.1)["psi"]) ** 2, atol=1e-3)
    for call in (lambda: b.pulse(0, 1, 1), lambda: b.pulse(1, -1, 1), lambda: b.pulse(1, 1, 0), lambda: b.pulse(1, 1, 1, "round"), lambda: p.trace([0, -1]), lambda: b.effective_rabi(0, 1)):
        with pytest.raises(ValueError):
            call()


def test_tones_of_a_bragg_pulse(qm):
    """One pulse with several resonances (arXiv:2411.09284 and 2609.02009)."""
    b = qm.bragg
    rate, phase = 1.2, 0.7
    # A cosine is two tones, and shifting a single one moves its resonance by a quarter of its rate and its phase into the state it reaches.
    p = b.pulse(1, 0.8, 5.0, tones=[(0.5, rate, phase), (0.5, -rate, -phase)])
    at = np.array([-3.0, 0.0, 1.1])
    assert np.allclose(p.drive(at), p.envelope(at) * np.cos(rate * at + phase), atol=1e-15)
    assert p.drive(0.0) == pytest.approx(0.8 * math.cos(phase), abs=1e-15)
    plain, moved = b.pulse(1, 0.4, 5.0), b.pulse(1, 0.4, 5.0, tones=[(1, rate, phase)])
    for q in (-0.05, 0.0, 0.03):
        # Alike but for the momentum of a neighbour much further off: in long pulses the two are the same.
        assert moved.transfer(rate / 4 + q) == pytest.approx(plain.transfer(q), abs=3e-3)
    def imprint(pulse, q):
        out = pulse.amplitudes(q)
        m, c = out["orders"], out["psi"] * np.exp(1j * pulse.end * ((out["orders"] + q) ** 2 + (1 - q) ** 2))
        return -np.angle(1j * c[m == 1][0])
    assert imprint(plain, 0.0) == pytest.approx(0, abs=0.06)          # the pull of the next orders
    assert imprint(moved, rate / 4) - imprint(b.pulse(1, 0.4, 5.0, tones=[(1, rate, 0)]), rate / 4) == pytest.approx(phase, abs=1e-9)
    # Both ends of the same light: started the other way round, the shares swap and nothing is lost.
    shares = np.abs(p.amplitudes(0.3)["psi"]) ** 2
    assert shares.sum() == pytest.approx(1, abs=1e-12)
    mirror = b.pulse(1, 0.8, 5.0, tones=[(0.5, -rate, -phase), (0.5, rate, phase)])
    assert mirror.transfer(-0.3) == pytest.approx(p.transfer(0.3), abs=1e-9)
    # The area of a sinc and of a reburp, for a pulse too weak to do anything else.
    for shape, zeros in (("sinc", 3), ("sinc", 0.4), ("reburp", 3)):
        weak = b.pulse(1, 1e-3, 2.0, shape, zeros=zeros)
        t = np.linspace(weak.start, weak.end, 4001)
        assert weak.area == pytest.approx(np.trapezoid(weak.envelope(t), t), rel=1e-5)
        assert weak.envelope(0.0) == pytest.approx(1e-3, rel=1e-12)
    # Tones that are resonant one after the other carry atoms far up. The states kept reach that far, and nothing gets to the last of them.
    ladder = b.pulse(1, 0.15, 60.0, "square", tones=[(1, 8 * i, 0) for i in range(8)]).amplitudes()
    far = np.abs(ladder["psi"]) ** 2
    assert far[ladder["orders"] > 11].sum() > 0.05 and far[-1] < 1e-12
    # The same ladder as atoms with an offset see it goes as far, though it lies elsewhere among the states.
    pulse, seen = (b.pulse(1, 0.15, 60.0, "square", tones=[(1, 8 * i - shift, 0) for i in range(8)]) for shift in (0, 60))
    assert seen.transfer(-15) == pytest.approx(pulse.transfer(), abs=1e-7)
    far = np.abs(b.pulse(1, 0.15, 60.0, "square", tones=[(1, 8 * i + 4 - 60, 0) for i in range(16)]).amplitudes(-15)["psi"]) ** 2
    assert far[0] < 1e-12 and far[-1] < 1e-12
    # A time too short for a step, and light too weak to square.
    brief = b.pulse(1, 1, 1, "square")
    faint = [b.pulse(1, 1, 1, "square", tones=[(share, 0, phase)]).amplitudes() for share, phase in ((1e-320, math.pi / 2), (3e-162, math.pi / 4), (1e-323, 0.6))]
    for out in (brief.amplitudes(0, brief.start + 1e-13), *faint):
        assert np.linalg.norm(out["psi"]) == pytest.approx(1, abs=1e-12)
    for kw in ({"tones": []}, {"tones": [(1, 0)]}, {"tones": [(1, math.nan, 0)]}, {"zeros": 0}):
        with pytest.raises(ValueError):
            b.pulse(1, 1, 1, **kw)


def test_bragg_against_mueller_chiow_and_chu(qm):
    """Physical Review A 77, 023609 (2008), section V D: order 5, a peak of 38 ω_r. Their populations are met at half of the widths they print."""
    for width, stays, goes in ((0.26, 0.0035, 0.89), (0.29, 0.029, 0.94)):
        out = qm.bragg.pulse(5, 38.0, width).amplitudes()
        at = {m: abs(c) ** 2 for m, c in zip(out["orders"].tolist(), out["psi"])}
        assert at[-5] == pytest.approx(stays, abs=1e-3) and at[5] == pytest.approx(goes, abs=7e-3)


# --- small systems --------------------------------------------------------------------------------------------------------
def some_matrix(rng, n):
    return rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))


def some_hermitian(rng, n):
    a = some_matrix(rng, n)
    return a + a.conj().T


@pytest.mark.parametrize("n", [1, 2, 3, 8, 60])
def test_eigenvectors_of_a_hermitian_matrix(qm, n):
    rng = np.random.default_rng(n)
    H = some_hermitian(rng, n)
    for M in (H, H.real, 1e200 * H, 1e-200 * H):
        out = qm.matrix.eigh(M)
        w, v = out["values"], out["vectors"]
        assert np.all(np.diff(w) >= 0) and np.allclose(v.conj().T @ v, np.eye(n), atol=1e-13)
        assert np.max(np.abs(M @ v - v * w)) < 1e-13 * n * np.max(np.abs(M))
        for x in v.T:
            lead = x[np.argmax(np.abs(x) > (1 - 1e-6) * np.max(np.abs(x)))]
            assert lead.real > 0 and abs(lead.imag) < 1e-15


def test_equal_levels_have_orthogonal_states(qm):
    x, y, z = np.array([[0, 1], [1, 0]]), np.array([[0, -1j], [1j, 0]]), np.diag([1, -1])
    out = qm.matrix.eigh(sum(qm.matrix.kron(s, s) for s in (x, y, z)))
    assert np.allclose(out["values"], [-3, 1, 1, 1]) and np.allclose(out["vectors"].conj().T @ out["vectors"], np.eye(4))
    assert np.allclose(qm.matrix.eigh(y)["values"], [-1, 1])
    assert np.allclose(qm.matrix.eigh(np.zeros((3, 3)))["vectors"], np.eye(3))
    # A small turn of the matrix turns its vectors by little: their phases don't jump, though two entries are equally large.
    near = [qm.matrix.eigh([[0, np.exp(1j * a)], [np.exp(-1j * a), 1e-9 * a]])["vectors"] for a in (0.3, 0.3 + 1e-9)]
    assert np.max(np.abs(near[0] - near[1])) < 1e-8


def test_small_evolution(qm):
    rng = np.random.default_rng(1)
    H, psi = some_hermitian(rng, 5), some_matrix(rng, 5)[0]
    ways = qm.matrix.evolve(H, psi, [0, 0.4, 1.1], 1.3)
    assert ways.shape == (3, 5) and np.allclose(ways[0], psi) and np.allclose(np.linalg.norm(ways, axis=1), np.linalg.norm(psi))
    assert np.allclose(qm.matrix.evolve(H, ways[1], 0.7, 1.3), ways[2], atol=1e-13)
    drive = [[0.5 * 0.6, 0.5 * 1.1], [0.5 * 1.1, -0.5 * 0.6]]              # as in `qubit`: the light's frequency less the atom's is 0.6
    assert abs(qm.matrix.evolve(drive, [1, 0], 2.0)[1]) ** 2 == pytest.approx(qm.qubit.rabi(1.1, 0.6, 2.0), abs=1e-14)
    arrow = qm.qubit.rotate((0.0, 0.6, 0.8), 1.1, 0.6, 0.0, 2.0)
    start = [math.cos(math.atan2(0.6, 0.8) / 2), 1j * math.sin(math.atan2(0.6, 0.8) / 2)]
    assert np.allclose(qm.qubit.bloch(*qm.matrix.evolve(drive, start, 2.0)), arrow)


def test_parts_of_a_state(qm):
    rng, d = np.random.default_rng(2), qm.density
    psi = some_matrix(rng, 24).ravel()[:24]
    psi = psi / np.linalg.norm(psi)
    rho = d.pure(psi)
    for keep in (0, [1], [2, 0], [0, 1, 2], [2, 1, 0]):
        a, b = d.reduce(psi, [2, 3, 4], keep), d.partial_trace(rho, [2, 3, 4], keep)
        assert np.allclose(a, b, atol=1e-14) and np.trace(a) == pytest.approx(1) and np.min(np.linalg.eigvalsh(a)) > -1e-14
    one, rest = d.reduce(psi, [2, 3, 4], [1]), d.reduce(psi, [2, 3, 4], [0, 2])
    assert d.purity(one) == pytest.approx(d.purity(rest)) and d.entropy(one) == pytest.approx(d.entropy(rest))
    assert d.purity(one) == pytest.approx(qm.frames.purity(np.pad(psi.reshape(2, 3, 4).transpose(1, 0, 2).reshape(3, 8), ((0, 5), (0, 0)))))
    A = some_hermitian(rng, 3)
    whole = qm.matrix.kron(qm.matrix.kron(np.eye(2), A), np.eye(4))
    assert d.expect(one, A) == pytest.approx(d.expect(psi, whole)) and d.expect(rho, whole) == pytest.approx(d.expect(psi, whole))
    lower = qm.fock.lower(3)
    assert d.expect([1, 1j, 0], lower) == pytest.approx(1j) and d.expect(d.pure([1, 1j, 0]), lower) == pytest.approx(1j)     # not Hermitian, so the order counts
    # A product state, a pair that shares everything, and the numbers of a pair that is not normalised.
    product = np.kron([1, 2j], [3, 1])
    assert d.concurrence(product) == pytest.approx(0, abs=1e-15) and d.entropy(d.reduce(product, [2, 2], 0)) == pytest.approx(0, abs=1e-14)
    bell = [1, 0, 0, 1]
    assert d.concurrence(bell) == pytest.approx(1) and d.entropy(d.reduce(bell, [2, 2], 0)) == pytest.approx(1) and d.entropy(np.eye(8)) == pytest.approx(3)
    pair = [2, 1, 1, 2]
    assert np.allclose(d.reduce(pair, [2, 2], 1), [[5, 4], [4, 5]]) and d.purity(d.reduce(pair, [2, 2], 1)) == pytest.approx(0.82)


@settings(max_examples=10, deadline=None)
@given(n=st.integers(2, 6), seed=st.integers(0, 10**6), t=st.floats(0.01, 20))
def test_a_density_matrix_stays_one(qm, n, seed, t):
    rng = np.random.default_rng(seed)
    H, jumps = some_hermitian(rng, n), [some_matrix(rng, n) / 2, np.diag(rng.normal(size=n))]
    psi = some_matrix(rng, n)[0]
    psi = psi / np.linalg.norm(psi)
    first, last = qm.lindblad.evolve(H, jumps, psi, [t / 3, t])
    assert np.trace(last) == pytest.approx(1, abs=1e-12) and np.allclose(last, last.conj().T, atol=1e-13) and np.min(np.linalg.eigvalsh(last)) > -1e-12
    assert np.allclose(qm.lindblad.evolve(H, jumps, first, [2 * t / 3])[0], last, atol=1e-12)
    assert np.allclose(qm.lindblad.stepper(H, jumps, t / 3).step(qm.density.pure(psi), 3), last, atol=1e-12)
    still = qm.lindblad.steady(H, jumps)
    assert np.allclose(qm.lindblad.evolve(H, jumps, still, [t])[0], still, atol=1e-11) and np.trace(still) == pytest.approx(1)
    assert np.allclose(qm.lindblad.evolve(H, jumps, psi, [400.0])[0], still, atol=1e-9)
    alone = qm.lindblad.evolve(H, [], psi, [t], 1.3)[0]                   # with no jumps it is Schrödinger's equation
    assert np.allclose(alone, qm.density.pure(qm.matrix.evolve(H, psi, t, 1.3)), atol=1e-11)


def test_an_atom_that_glows(qm):
    lower, even = qm.fock.lower(2), np.full((2, 2), 0.5)
    lb = qm.lindblad
    assert np.allclose(lb.evolve(np.zeros((2, 2)), [lower], even, [1.0])[0], [[1 - math.exp(-1) / 2, math.exp(-0.5) / 2], [math.exp(-0.5) / 2, math.exp(-1) / 2]])
    assert np.allclose(lb.evolve(np.zeros((2, 2)), [np.diag([1, -1]) / math.sqrt(2)], even, [1.0])[0], [[0.5, math.exp(-1) / 2], [math.exp(-1) / 2, 0.5]])
    assert np.allclose(lb.steady(np.zeros((2, 2)), [math.sqrt(1.5) * lower, math.sqrt(0.5) * lower.T]), np.diag([0.75, 0.25]))
    for omega, delta, gamma in ((1.0, 0.0, 1.0), (1.0, 1.0, 1.0), (3.0, 0.0, 1.0), (0.01, 2.0, 0.5)):
        rho = lb.steady([[delta / 2, omega / 2], [omega / 2, -delta / 2]], [math.sqrt(gamma) * lower])
        up = omega**2 / 4 / (delta**2 + gamma**2 / 4 + omega**2 / 2)
        assert rho[1, 1].real == pytest.approx(up, rel=1e-10)
        assert rho[0, 1] == pytest.approx(omega / 2 * (delta + 0.5j * gamma) / (delta**2 + gamma**2 / 4 + omega**2 / 2), rel=1e-9)
    # Two beams on two lower levels: on resonance nothing is left in the upper one.
    H, jumps = np.array([[0, 0, 0.05], [0, 0, 0.5], [0.05, 0.5, 0]]), [np.zeros((3, 3)), np.zeros((3, 3))]
    jumps[0][0, 2] = jumps[1][1, 2] = math.sqrt(0.5)
    dark = lb.steady(H, jumps)
    assert np.allclose(dark, np.array([[1, -0.1, 0], [-0.1, 0.01, 0], [0, 0, 0]]) / 1.01, atol=1e-10)


def test_a_cat_that_leaks(qm):
    f, n = qm.fock, np.diag(np.arange(30.0))
    for alpha, phase, turning in ((1.5, 0.0, 0.0), (1.1 + 0.6j, 1.2, 0.8)):
        cat = f.coherent(alpha, 30)["psi"] + np.exp(1j * phase) * f.coherent(-alpha, 30)["psi"]
        rho = qm.lindblad.evolve(turning * n, [f.lower(30)], cat / np.linalg.norm(cat), [0.5])[0]
        closed = qm.phase_space.cat(alpha, phase, kappa=1.0)
        assert qm.density.expect(rho, n).real == pytest.approx(closed.mean_n(0.5), abs=1e-10)
        assert qm.density.purity(rho) == pytest.approx(closed.purity(0.5), abs=1e-10)


SWAP, FLIP = np.array([[0, 1], [1, 0]]), np.diag([1, -1])


@pytest.mark.parametrize("H, jumps", [
    (np.zeros((2, 2)), [np.diag([1, -1])]), ([[0, 1], [1, 0]], []), (np.zeros((3, 3)), []),
    (np.zeros((4, 4)), [np.kron([[0, 1], [0, 0]], np.eye(2))]), (np.diag([0.0, 1, 2]), [np.array([[0, 1, 0], [0, 0, 0], [0, 0, 0]])]),
    (np.kron(SWAP, SWAP), [0.3 * np.kron(FLIP, np.eye(2)), 0.4 * np.kron(np.eye(2), FLIP)]),
], ids=["dephasing", "a bare drive", "nothing", "one atom of two", "a level cut off", "two qubits of one parity"])
def test_more_than_one_steady_state_is_refused(qm, H, jumps):
    with pytest.raises(ValueError, match="more than one"):
        qm.lindblad.steady(H, jumps)


@pytest.mark.parametrize("n", range(2, 9))
def test_however_the_states_fall_into_two_sets_it_is_noticed(qm, n):
    """Chances spread evenly over each of two sets of states, and nothing goes from one to the other."""
    for inside in range(1, 2 ** (n - 1)):
        sets = [[i for i in range(n) if (inside >> i & 1) == one] for one in (0, 1)]
        jumps = [np.outer(np.eye(n)[a], np.eye(n)[b]) for own in sets for a, b in zip(own, own[1:] + own[:1])]
        with pytest.raises(ValueError, match="more than one"):
            qm.lindblad.steady(np.zeros((n, n)), jumps)


def test_steady_states_are_counted_in_any_basis(qm):
    """Dephasing along an axis where the populations of both starts are alike, which only a count tells, and the like for every other pair of starts."""
    z = (1 - math.sqrt(2)) / (1 + math.sqrt(2))
    axes = [(math.cos(1), z)] + [(math.cos(a), math.sin(a)) for a in np.linspace(0, math.pi, 25)]
    for x, d in axes:
        with pytest.raises(ValueError, match="more than one"):
            qm.lindblad.steady(np.zeros((2, 2)), [[[x, d], [d, -x]]])
    # Slow rates do not count as steady states, however many there are: levels that each leak into the first, far slower than the last does.
    for n, slow in ((10, 1e-9), (22, 5e-10)):
        fall = [math.sqrt(1 if k == n - 1 else slow) * np.outer(np.eye(n)[0], np.eye(n)[k]) for k in range(1, n)]
        assert np.allclose(qm.lindblad.steady(np.zeros((n, n)), fall), np.outer(np.eye(n)[0], np.eye(n)[0]), atol=1e-6)


def test_a_list_for_a_single_number_is_no_answer(qm):
    """Either each of them is answered, or the call is refused. What must not come back is one number."""
    three = np.array([0.1, 0.2, 0.3])
    for call in (lambda: qm.scatter.barrier(6, 0.5).T(three), lambda: qm.scatter.well(6, 0.5).R(three), lambda: qm.bell.correlation(three, 0.5),
                 lambda: qm.qubit.rabi(1, three, 1), lambda: qm.hom.visibility(three), lambda: qm.wells.infinite(1).energy(np.array([1, 2, 3])),
                 lambda: qm.packets.free_gaussian(1, 0, 1).mean_x(three), lambda: qm.packets.free_gaussian(1, 0, 1).psi(0.5, three)):
        try:
            assert np.shape(call()) == (3,)
        except (ValueError, TypeError):
            pass


def test_eigenstates_need_finite_numbers(qm):
    grid = qm.Grid2D.periodic(16, 1)
    for at in range(2):
        V, region = np.zeros(grid.shape), np.ones(grid.shape)
        (V, region)[at][6, 4] = np.nan
        with pytest.raises(ValueError):
            qm.solve2d.eigen(V, grid, region=region, count=1)


def test_steady_state_of_a_driven_cavity(qm):
    """Light that is driven and leaks settles in a coherent state, α = −2iε/(κ + 2iΔ), whatever the size of the space above it."""
    size, eps, kappa, delta = 24, 0.7, 1.0, 0.4
    a = qm.fock.lower(size)
    rho = qm.lindblad.steady(eps * (a + a.T) + delta * a.T @ a, [math.sqrt(kappa) * a])
    want = qm.fock.coherent(-2j * eps / (kappa + 2j * delta), size)["psi"]
    assert np.allclose(rho, qm.density.pure(want), atol=1e-9)


def test_single_runs(qm):
    lower, rng = qm.fock.lower(2), np.random.default_rng(3)
    run = lambda psi, times, draws, H=np.zeros((2, 2)), jumps=(lower,): qm.lindblad.trajectory(H, jumps, psi, times, iter(draws).__next__)
    out = run([1, 1], [1.0], [0.6])                                         # the norm squared falls to (1 + 1/e)/2 = 0.684 by then
    assert out["clicks"] == [] and abs(out["states"][0][1]) ** 2 == pytest.approx(1 / (1 + math.e))
    out = run([1, 1], [0.5, 1.0], [0.7, 0.4, 0.0])                          # and passes 0.7 on the way
    assert [c["jump"] for c in out["clicks"]] == [0] and out["clicks"][0]["t"] == pytest.approx(-math.log(0.4))
    assert abs(out["states"][0][1]) ** 2 == pytest.approx(1 / (1 + math.exp(0.5))) and np.allclose(np.abs(out["states"][1]), [1, 0])
    # A state that cannot click never does, though round-off makes its norm waver.
    out = run([1, 0], np.arange(1, 200.0), [1 - 2.0**-53], H=np.diag([3.0, -1]))
    assert out["clicks"] == [] and np.allclose(out["states"][:, 0], np.exp(-3j * np.arange(1, 200.0)))
    # With 0 drawn there is no click, however long the run and however little is left of the norm.
    out = run([0, 1], [700.0, 5000.0], [0.0])
    assert out["clicks"] == [] and np.allclose(np.abs(out["states"]), [[0, 1], [0, 1]])
    # With no jumps it is the plain evolution, phase and all.
    H = some_hermitian(rng, 4)
    assert np.allclose(qm.lindblad.trajectory(H, [], [1, 2j, 0, 1], [2.0], rng.random)["states"][0], qm.matrix.evolve(H, np.array([1, 2j, 0, 1]) / math.sqrt(6), 2.0))
    # On average the runs are the density matrix.
    H, jumps = np.array([[0.5, 0.5], [0.5, -0.5]]), [lower, 0.6 * lower.T]
    runs = 1500
    mean = sum(qm.density.pure(qm.lindblad.trajectory(H, jumps, [1, 0], [2.0], rng.random)["states"][0]) for _ in range(runs)) / runs
    assert np.max(np.abs(mean - qm.lindblad.evolve(H, jumps, [1, 0], [2.0])[0])) < 4 * 0.5 / math.sqrt(runs)
    for bad in (1.0, -0.1, math.nan):
        with pytest.raises(ValueError):
            run([1, 1], [1.0], [bad])


def test_number_states(qm):
    f = qm.fock
    a = f.lower(5)
    assert np.allclose(a @ a.T - a.T @ a, np.diag([1, 1, 1, 1, -4])) and f.lower(1).tolist() == [[0.0]]
    assert f.poisson(4, 4) == pytest.approx(0.1953668148) and np.sum(f.poisson(100, np.arange(400))) == pytest.approx(1)
    assert f.poisson(0, [0, 3]).tolist() == [1, 0] and f.poisson(2, [[1, 2]]).shape == (1, 2)
    for alpha, size in ((2, 10), (0, 3), (1.2 - 0.4j, 40), (5, 8)):
        light = f.coherent(alpha, size)
        assert np.sum(np.abs(light["psi"]) ** 2) + light["lost"] == pytest.approx(1, abs=1e-14)
        assert np.allclose((f.lower(size) @ light["psi"])[:-1], alpha * light["psi"][:-1], atol=1e-14)
    assert f.coherent(0.1, 5)["lost"] == pytest.approx(8.2641856e-13, rel=1e-6)
    many = f.modes([2, 3, 2])
    for i, b in enumerate(many):
        assert np.allclose(b, np.kron(np.kron(*[f.lower(s) if k == i else np.eye(s) for k, s in enumerate((2, 3))]), f.lower(2) if i == 2 else np.eye(2)))
    # The average over the phase of a coherent state has nothing off its diagonal.
    rho = sum(qm.density.pure(f.coherent(1.5 * np.exp(2j * np.pi * k / 32), 8)["psi"]) for k in range(32)) / 32
    assert np.allclose(rho, np.diag(f.poisson(2.25, np.arange(8))))
    # An energy that goes with n(n − 1) makes the light collapse and come back.
    size, start = 40, f.coherent(math.sqrt(2), 40)["psi"]
    U = np.diag(np.arange(size) * (np.arange(size) - 1) / 2)
    for t in (0.5, math.pi, 2 * math.pi):
        want = math.sqrt(2) * cmath.exp(2 * (cmath.exp(-1j * t) - 1))
        assert qm.density.expect(qm.matrix.evolve(U, start, t), f.lower(size)) == pytest.approx(want, abs=1e-12)


def test_beat_weight_from_two_padded_ladders(qm):
    # Both ladders need one spare level for the intermediate raised state.
    a, b = qm.fock.modes([5, 4])
    hop = a.T @ b
    noise = (hop.T @ hop + hop @ hop.T) / 2
    intensity = (a.T @ a + a @ a.T) @ (b.T @ b + b @ b.T) / 4
    rng = np.random.default_rng(15)
    for _ in range(8):
        psi = np.zeros((5, 4), complex)
        psi[:4, :3] = rng.normal(size=(4, 3)) + 1j * rng.normal(size=(4, 3))
        psi /= np.linalg.norm(psi)
        p = abs(psi)**2
        i, j = np.indices(psi.shape)
        calc = qm.fock.beat_weight(np.sum(i*p), np.sum(j*p), np.sum(i*j*p))
        assert calc["weight"] == pytest.approx(np.vdot(psi.ravel(), noise @ psi.ravel()).real, rel=1e-14)
        assert calc["intensity"] == pytest.approx(np.vdot(psi.ravel(), intensity @ psi.ravel()).real, rel=1e-14)
        assert calc["offset"] == 0.25


def test_beat_weight_preserves_correlations_and_the_vacuum_offset(qm):
    beat = qm.fock.beat_weight
    assert beat(0, 0, 0) == {"weight": 0, "intensity": 0.25, "offset": 0.25}
    assert beat(2, 0, 0)["weight"] == 1
    # Equal mixtures of 00 with 11, and of 10 with 01, have the same marginal means.
    assert beat(0.5, 0.5, 0.5)["weight"] == 1
    assert beat(0.5, 0.5, 0)["weight"] == 0.5
    for n in (math.ulp(0.0), np.finfo(float).max):
        assert beat(n, n, 0) == {"weight": n, "intensity": float(n) + 0.25, "offset": 0.25}
    for bad in [(0, 1, 1), (0.5, 0, 1), (1, 2, -1), (-1, 1, 0), (1, math.nan, 0), (1, 1, math.inf),
                (True, 1, 1), (1, 1j, 1), (1e308, 1e308, 1e308)]:
        with pytest.raises(ValueError):
            beat(*bad)


def test_light_on_a_beam_splitter(qm):
    f, rng = qm.fock, np.random.default_rng(4)
    for n, want in ((1, [0.5, 0, 0.5]), (2, [0.375, 0, 0.25, 0, 0.375]), (3, [0.3125, 0, 0.1875, 0, 0.1875, 0, 0.3125])):
        size = 2 * n + 1
        start = np.zeros((size, size))
        start[n, n] = 1
        out = f.beam_splitter(start.ravel(), [size, size], math.pi / 4)
        seen = np.abs(out["psi"].reshape(size, size)) ** 2
        assert np.allclose([seen[k, 2 * n - k] for k in range(size)], want) and out["lost"] == 0
    pair = qm.hom.probabilities(1)
    assert [pair["first"], pair["coincidence"], pair["second"]] == pytest.approx([0.5, 0, 0.5])
    a, b = f.modes([12, 12])
    mix = a.T @ b * np.exp(0.7j)
    mix = mix + mix.conj().T
    psi = (some_matrix(rng, 6)[:4]).ravel()                                  # at most 3 and 5 quanta, 8 together
    psi /= np.linalg.norm(psi)
    room = np.zeros((12, 12), complex)
    room[:4, :6] = psi.reshape(4, 6)
    full = qm.matrix.evolve(mix, room.ravel(), 0.6).reshape(12, 12)
    out = f.beam_splitter(psi, [4, 6], 0.6, 0.7)
    assert np.allclose(out["psi"], full[:4, :6].ravel(), atol=1e-13) and out["lost"] == pytest.approx(1 - np.sum(np.abs(full[:4, :6]) ** 2))
    back = f.beam_splitter(f.beam_splitter(room.ravel(), [12, 12], 0.6, 0.7)["psi"], [12, 12], -0.6, 0.7)
    assert np.allclose(back["psi"], room.ravel(), atol=1e-13)
    # Coherent light stays coherent: a ray of each.
    out = f.beam_splitter(np.kron(f.coherent(1.2, 30)["psi"], f.coherent(0.5j, 30)["psi"]), [30, 30], 0.6, 0.7)["psi"]
    c, s = math.cos(0.6), math.sin(0.6)
    want = np.kron(f.coherent(1.2 * c - 1j * cmath.exp(0.7j) * s * 0.5j, 30)["psi"], f.coherent(0.5j * c - 1j * cmath.exp(-0.7j) * s * 1.2, 30)["psi"])
    assert np.allclose(out, want, atol=1e-12)


def test_fermions(qm):
    c = qm.fock.fermions(4)
    for i in range(4):
        for j in range(4):
            assert np.array_equal(c[i] @ c[j].T + c[j].T @ c[i], np.eye(16) * (i == j)) and not np.any(c[i] @ c[j] + c[j] @ c[i])


def test_light_that_slows_and_holds(qm):
    trap = qm.cooling.trap(-1.3, 0.8, gradient=0.6, waist=7, gamma=0.9, k=1.7, hbar=1.1, moment=1.2)
    rest = qm.cooling.trap(-1.3, 0.8, gradient=0.6, gamma=0.9, k=1.7, hbar=1.1, moment=1.2)
    r, v = np.array([1.1, -0.4, 0.7]), np.array([0.2, 0.5, -0.3])
    assert np.allclose(trap.force(-r, -v), -np.array(trap.force(r, v)), rtol=1e-12)                       # the trap is the same seen from the other side
    a = np.array(trap.rates(r, v))
    b = np.array(trap.rates([r[1], r[0], r[2]], [v[1], v[0], v[2]]))
    assert np.allclose(a[[2, 3, 0, 1, 4, 5]], b, rtol=1e-12)                                              # x and y are alike
    assert np.all(a > 0) and a.sum() < 0.45                                                              # below half of gamma
    for axis, spring in ((0, rest.stiffness / 2), (1, rest.stiffness / 2), (2, rest.stiffness)):
        e = 1e-6 * np.eye(3)[axis]
        assert rest.force(e, [0, 0, 0])[axis] == pytest.approx(-1e-6 * spring, rel=1e-6)
        assert rest.force([0, 0, 0], e)[axis] == pytest.approx(-1e-6 * rest.damping, rel=1e-6)
    best = qm.cooling.coldest(0.8, gamma=0.9, hbar=1.1)
    at = lambda d: qm.cooling.trap(d, 0.8, gamma=0.9, k=1.7, hbar=1.1).kT
    assert at(best["detuning"]) == pytest.approx(best["kT"], rel=1e-14)
    assert at(0.9 * best["detuning"]) > best["kT"] < at(1.1 * best["detuning"])
    assert qm.cooling.coldest()["kT"] == 0.5 and qm.cooling.trap(-0.5, 1e-9).kT == pytest.approx(0.5, rel=1e-8)
    blue = qm.cooling.trap(0.7, 0.5)
    assert blue.kT == math.inf and blue.damping < 0 < blue.force([0, 0, 0], [0.1, 0, 0])[0]
    # An atom so fast that only one beam is on its line: that beam alone, saturated by itself.
    assert qm.cooling.trap(-400, 2.0).rates([0, 0, 0], [400, 0, 0])[1] == pytest.approx(0.5 * 2 / 3, rel=1e-3)
    for bad in (lambda: qm.cooling.trap(-1, 0), lambda: qm.cooling.trap(math.nan, 1), lambda: qm.cooling.trap(-1, 1, waist=0), lambda: qm.cooling.trap(-1, 1, gradient=math.inf),
                lambda: trap.rates([0, 0], [0, 0, 0]), lambda: trap.force([0, 0, 0], [0, math.nan, 0]), lambda: qm.cooling.coldest(-1)):
        with pytest.raises(ValueError):
            bad()


def test_an_atom_in_a_cavity(qm):
    """The closed form against the Hamiltonian as a matrix, in a frame that turns with the light. The atom's index comes first, and at rest is 0."""
    g, delta, hbar, size = 0.7, 0.9, 1.3, 40
    atom = qm.cavity.jaynes_cummings(g, delta, hbar)
    s, a = qm.fock.modes([2, size])
    H = hbar * (g * (s.T @ a + a.T @ s) - delta * s.T @ s)
    light = qm.fock.coherent(2.0, size)["psi"]
    for t in (0.0, 0.8, 5.0):
        end = qm.matrix.evolve(H, np.kron([0, 1], light), t, hbar)
        assert atom.excited(light, t) == pytest.approx(np.sum(np.abs(end[size:]) ** 2), abs=1e-10)
    both = [4, size + 3]                                                    # at rest with four photons, and excited with three
    w = qm.matrix.eigh(H[np.ix_(both, both)])["values"]
    assert np.allclose(w - np.mean(w), atom.levels(3)) and w[1] - w[0] == pytest.approx(hbar * atom.rabi(3))
    assert np.diff(qm.cavity.jaynes_cummings(g).levels(8))[0] == pytest.approx(2 * g * 3)
    seen = qm.cavity.jaynes_cummings(1).excited(qm.fock.coherent(4, 80)["psi"], np.array([0.2, 8, 26]))
    assert np.allclose(seen, [0.4672121065, 0.5000004704, 0.7779741123], atol=1e-9)


def test_small_systems_refuse_bad_input(qm):
    ok, up = np.eye(2), [1, 0]
    m, d, lb, f = qm.matrix, qm.density, qm.lindblad, qm.fock
    for bad in (lambda: m.eigh([[0, 1], [0, 0]]), lambda: m.eigh(np.zeros((2, 3))), lambda: m.eigh([[math.nan, 0], [0, 1]]), lambda: m.eigh(np.zeros((0, 0))),
                lambda: m.evolve(ok, [1, 0, 0], 1), lambda: m.evolve(ok, [0, 0], 1), lambda: m.evolve(ok, up, 1, 0), lambda: m.kron(ok, [1, 2]),
                lambda: d.pure([0, 0]), lambda: d.reduce([1, 0, 0, 0], [2, 3], 0), lambda: d.reduce([1, 0, 0, 0], [2, 2], 2), lambda: d.reduce([1, 0, 0, 0], [2, 2], []),
                lambda: d.reduce([1, 0, 0, 0], [2, 2], [0, 0]), lambda: d.partial_trace(np.eye(4), [4, 0], 0), lambda: d.reduce([1, 0, 0, 0], [2, 2], -1),
                lambda: d.expect(up, np.eye(3)), lambda: d.purity(np.zeros((2, 2))), lambda: d.entropy(ok, 1), lambda: d.entropy(-ok), lambda: d.concurrence(up),
                lambda: lb.evolve(ok, [np.eye(3)], up, [1]), lambda: lb.evolve(ok, [], up, [1, 0.5]), lambda: lb.evolve(ok, [], up, [-1]), lambda: lb.evolve(ok, [], up, [math.inf]),
                lambda: lb.evolve(ok, [], np.eye(3), [1]), lambda: lb.stepper(ok, [], 0), lambda: lb.stepper(ok, [], 1).step(up, -1), lambda: lb.stepper(ok, [], 1).step(up, 0.5),
                lambda: lb.steady(ok, [1e200 * np.ones((2, 2))]), lambda: lb.trajectory(ok, [], [1, 0, 0], [1], lambda: 0.5), lambda: lb.evolve([[0, 1], [0, 0]], [], up, [1]),
                lambda: f.lower(0), lambda: f.lower(1.5), lambda: f.poisson(-1, 0), lambda: f.poisson(1, -1), lambda: f.poisson(1, 0.5), lambda: f.coherent(1, 0),
                lambda: f.modes([]), lambda: f.modes([2, 0]), lambda: f.beam_splitter([1, 0], [2], 1), lambda: f.beam_splitter([1, 0, 0], [2, 2], 1),
                lambda: f.beam_splitter(np.ones(203 * 202), [203, 202], 1), lambda: f.fermions(0), lambda: f.fermions(9),
                lambda: qm.cavity.jaynes_cummings(0), lambda: qm.cavity.jaynes_cummings(1).levels(-1), lambda: qm.cavity.jaynes_cummings(1).excited([0, 0], 1)):
        with pytest.raises(ValueError):
            bad()


# --- condensates on a line, coupled levels, bosons on sites -----------------------------------------------------------------------------------------------------
@pytest.mark.parametrize("g, mu, energy", [(0.0, 0.5, 0.5), (1.0, 0.86994381, 0.68948703), (10.0, 3.10724309, 1.94712722), (100.0, 14.13428709, 8.50852676)])
def test_a_condensate_in_a_trap(qm, g, mu, energy):
    grid = qm.Grid.periodic(256, 24.0)
    V = grid.x**2 / 2
    c = qm.solve1d.condensate(V, grid, g)
    assert abs(c["mu"] - mu) < 2e-8 and abs(c["energy"] - energy) < 2e-8
    assert abs(c["kinetic"] + c["potential"] + c["interaction"] - c["energy"]) < 1e-12 and abs(c["energy"] + c["interaction"] - c["mu"]) < 1e-12
    assert abs(2 * c["kinetic"] - 2 * c["potential"] + c["interaction"]) < 1e-9 * c["energy"]                     # the virial theorem of a trap
    psi = c["psi"]
    assert abs(grid.norm(psi) - 1) < 1e-13 and np.min(psi) > -1e-9
    k = 2 * math.pi * np.fft.fftfreq(256, grid.dx)
    assert np.max(np.abs(np.fft.ifft(k**2 / 2 * np.fft.fft(psi)) + (V + g * psi**2 - c["mu"]) * psi)) < 1e-7
    # Steps in time with the same g only turn its phase.
    end = qm.evolve1d.split_step(grid, V, 0.002, g=g).step(psi, 500)
    assert np.max(np.abs(np.abs(end) - np.abs(psi))) < 2e-6 and np.max(np.abs(end - psi * cmath.exp(-1j * c["mu"]))) < 2e-5 * (1 + g)


def test_a_condensate_that_attracts_ever_so_little_still_takes_one_of_two_wells(qm):
    # Two deep wells far apart: an atom hardly ever gets across, so even g = -1e-5 is more than what crossing costs.
    grid = qm.Grid.periodic(128, 16.0)
    V = (grid.x**2 - 9) ** 2 / 2
    one, none = qm.solve1d.condensate(V, grid, -1e-5), qm.solve1d.condensate(V, grid, 0.0)
    p = one["psi"] ** 2 * grid.dx
    assert max(p[grid.x > 0].sum(), p[grid.x < 0].sum()) > 0.999
    assert abs(none["energy"] - one["energy"] - 1e-5 / 2 * (one["psi"] ** 4).sum() * grid.dx) < 1e-9                  # twice what two halves would gain


def test_condensates_whose_state_is_a_formula(qm):
    grid = qm.Grid.periodic(200, 30.0)
    even = qm.solve1d.condensate(np.zeros(200), grid, 3.0, 0.7, 1.3)                                              # nothing holds it: it is spread evenly
    assert np.max(np.abs(even["psi"] - 30**-0.5)) < 1e-9 and abs(even["mu"] - 0.1) < 1e-12 and abs(even["kinetic"]) < 1e-12
    m, hbar, g = 0.7, 1.3, -4.0                                                                                   # atoms that attract hold themselves together
    drawn, width = qm.solve1d.condensate(np.zeros(200), grid, g, m, hbar), 2 * hbar**2 / (m * abs(g))
    assert abs(drawn["mu"] + m * g * g / (8 * hbar**2)) < 1e-8 and abs(grid.moments(drawn["psi"])["sigma"] - math.pi * width / math.sqrt(12)) < 1e-6
    # In motion it keeps its shape, and without the attraction it spreads.
    line = qm.Grid.periodic(512, 60.0)
    start = np.exp(1j * line.x) / np.cosh(line.x + 5) / math.sqrt(2)
    kept, spread = (qm.evolve1d.split_step(line, np.zeros(512), 0.002, g=g).step(start, 2000) for g in (-2.0, 0.0))
    assert np.max(np.abs(np.abs(kept) - 1 / np.cosh(line.x + 1) / math.sqrt(2))) < 1e-4
    assert abs(line.moments(spread)["sigma"] - math.sqrt(math.pi**2 / 12 + 4**2 / 3)) < 1e-7 and abs(line.moments(kept)["sigma"] - math.pi / math.sqrt(12)) < 1e-4
    # Pushed aside in a trap the whole cloud swings as one particle does, however strongly the atoms repel.
    trap = grid.x**2 / 2
    cloud = np.interp(grid.x - 1, grid.x, qm.solve1d.condensate(trap, grid, 10.0)["psi"])
    for steps in (314, 628):
        assert abs(grid.moments(qm.evolve1d.split_step(grid, trap, 0.005, g=10.0).step(cloud, steps))["mean"] - math.cos(0.005 * steps)) < 2e-3


def test_waves_on_coupled_levels(qm):
    grid = qm.Grid.periodic(64, 16.0)
    x, wave = grid.x, qm.packets.free_gaussian(1.0, -1.0, 1.2).psi(grid.x)
    # One level is a split step, levels that are not coupled are one each, and with the same V on all of them the levels turn as small matrices do.
    alone = qm.evolve1d.split_step(grid, x**2 / 2, 0.01, 0.7, 1.3, g=2.0).step(wave, 50)
    assert np.max(np.abs(qm.evolve1d.coupled(grid, [[x**2 / 2]], 0.01, 2.0, 0.7, 1.3).step([wave], 50)[0] - alone)) < 1e-12
    two = qm.evolve1d.coupled(grid, [[x**2 / 2, 0], [0, 0.3 * x]], 0.01, 0, 0.7, 1.3).step([wave, 1j * wave], 50)
    for got, V, start in zip(two, (x**2 / 2, 0.3 * x), (wave, 1j * wave)):
        assert np.max(np.abs(got - qm.evolve1d.split_step(grid, V, 0.01, 0.7, 1.3).step(start, 50))) < 1e-12
    H = np.array([[0.4, 0.3 - 0.2j, 0], [0.3 + 0.2j, -0.1, 0.5j], [0, -0.5j, 0.2]])
    free = qm.evolve1d.split_step(grid, np.zeros(64), 0.02, hbar=1.3).step(wave, 40)
    turned = qm.matrix.evolve(H, [0.6, 0, 0.8j], 0.8, 1.3)
    got = qm.evolve1d.coupled(grid, H, 0.02, hbar=1.3).step([0.6 * wave, 0 * wave, 0.8j * wave], 40)
    assert np.max(np.abs(got - np.multiply.outer(turned, free))) < 1e-12
    # A packet that crosses where two levels meet leaves e^{−2πΔ²/ħv(F₁−F₂)} on its line.
    grid = qm.Grid.periodic(1024, 80.0)
    psi = qm.packets.free_gaussian(2.0, -15.0, 10.0).psi(grid.x)
    end = qm.evolve1d.coupled(grid, [[grid.x / 2, 1.0], [1.0, -grid.x / 2]], 0.01).step([psi, 0 * psi], 300)
    left = grid.norm(end[0]) ** 2
    assert abs(left + grid.norm(end[1]) ** 2 - 1) < 1e-12 and abs(left - 0.505988) < 2e-4 and abs(left - math.exp(-2 * math.pi / 10)) < 0.04
    fades = qm.evolve1d.coupled(grid, [[0, 1], [1, 0]], 0.01, mask=qm.evolve1d.absorbing_mask(grid, 10.0)).step([psi, psi], 1)
    assert np.all(np.abs(fades[:, 0]) <= np.abs(psi[0]))


def test_levels_under_a_changing_matrix(qm):
    rng = np.random.default_rng(3)
    H, psi = some_hermitian(rng, 5), some_matrix(rng, 5)[0]
    times = [0.0, 0.7, 0.7, 4.0]
    still = qm.levels.evolve(lambda t: H, psi, times, 1.3)
    assert still.shape == (4, 5) and np.max(np.abs(still - qm.matrix.evolve(H, psi, times, 1.3))) < 1e-10 * np.linalg.norm(psi)
    # A spin in a field that goes round: from the frame that goes with it, one exponential.
    w, field, J = 1.7, 0.9, qm.spin.matrices(1.5)
    psi = np.array([1.0, 0, 0, 0])
    for t, got in zip((0.5, 6.0), qm.levels.evolve(lambda t: field * (math.cos(w * t) * J["x"] + math.sin(w * t) * J["y"]) + 0.4 * J["z"], psi, [0.5, 6.0])):
        want = np.exp(-1j * w * t * np.diag(J["z"]).real) * qm.matrix.evolve(field * J["x"] + (0.4 - w) * J["z"], psi, t)
        assert np.max(np.abs(got - want)) < 1e-8 and abs(np.linalg.norm(got) - 1) < 1e-12
    # Landau and Zener: the share that stays on its line.
    sweep = lambda t: [[t, 0.5], [0.5, -t]]
    end = qm.levels.evolve(sweep, [1, 0], [0.0, 20.0], start=-20.0)
    assert abs(abs(end[1, 0]) ** 2 - 0.4785264192) < 1e-8 and abs(abs(end[1, 0]) ** 2 - math.exp(-math.pi / 4)) < 0.03
    again = qm.levels.evolve(sweep, end[0], [20.0])[0]
    assert np.max(np.abs(again - end[1])) < 1e-8
    # A short pulse in a long wait is not missed when the longest step is said.
    pulse = lambda t: [[0, math.pi / 2 * (5.0 <= t < 5.5)], [math.pi / 2 * (5.0 <= t < 5.5), 0]]
    assert abs(abs(qm.levels.evolve(pulse, [1, 0], [2000.0], step=0.25)[0, 1]) ** 2 - 0.5) < 1e-6
    assert qm.levels.evolve(lambda t: H, some_matrix(rng, 5)[0], []).shape == (0, 5)


def test_levels_from_a_late_start(qm):
    # A clock may count from 1970. The steps are then shorter than what it can tell apart, and still have to add up (issue 60).
    def counted(H, most=50000):
        calls = iter(range(most))
        return lambda t: H(t) if next(calls, None) is not None else pytest.fail(f"no end after {most} calls")

    H, psi, late = [[0.3, 0.4 - 0.5j], [0.4 + 0.5j, -0.2]], [0.6, 0.8j], 1.7e9
    times = np.array([late, np.nextafter(late, np.inf), late + 1e-6, late + 2e-5, late + 1e-3, late + 2])
    got = qm.levels.evolve(counted(lambda t: H), psi, times[:-1], start=late)
    assert np.max(np.abs(got - qm.matrix.evolve(H, psi, times[:-1] - late))) < 1e-14
    assert np.max(np.abs(qm.levels.evolve(counted(lambda t: H), psi, times, start=late) - qm.matrix.evolve(H, psi, times - late))) < 1e-12
    assert np.array_equal(qm.levels.evolve(counted(lambda t: np.zeros((2, 2))), psi, times[:2], start=late), [psi, psi])

    # A field that goes round fast, for which the steps have to be tried again: the same from 1000 on as from 0.
    def field(start, w=1e5):
        return counted(lambda t: [[0.2 * w, 0.45 * w * np.exp(-1j * w * (t - start))], [0.45 * w * np.exp(1j * w * (t - start)), -0.2 * w]])

    want = qm.levels.evolve(field(0), [1, 0], [1000 + 1e-4 - 1000])[0]
    assert np.max(np.abs(qm.levels.evolve(field(1000), [1, 0], [1000 + 1e-4], start=1000)[0] - want)) < 1e-8
    assert np.max(np.abs(qm.levels.evolve(field(late), [1, 0], [late + 1e-4], start=late)[0] - qm.levels.evolve(field(0), [1, 0], [late + 1e-4 - late])[0])) < 1e-3
    # Nor does a start long ago blur what is short now.
    begins = counted(lambda t: [[0, t > 0], [t > 0, 0]])
    assert np.max(np.abs(qm.levels.evolve(begins, [1, 0], [0, 1e-3, 1], start=-1e16) - [[1, 0], [math.cos(1e-3), -1j * math.sin(1e-3)], [math.cos(1), -1j * math.sin(1)]])) < 1e-14
    with pytest.raises(ValueError):
        qm.levels.evolve(counted(lambda t: H), psi, [2], start=1, step=1e-17)


def test_levels_along_a_line(qm):
    # Lines cross where nothing couples them, and turn away from each other where something does, however little.
    places = [-1.0, -0.3, 0.4, 1.0]
    for off, end in ((0, [1.0, -1.0]), (1e-6, [-1.0, 1.0])):
        out = qm.levels.follow(lambda x: [[x, off], [off, -x]], places)
        assert out["values"].shape == (4, 2) and out["vectors"].shape == (4, 2, 2) and np.max(np.abs(out["values"][-1] - end)) < 1e-9
    # A half turns into its opposite in a whole turn of its field.
    turn = qm.levels.follow(lambda a: [[math.cos(a), math.sin(a)], [math.sin(a), -math.cos(a)]], np.linspace(0, 2 * math.pi, 9))
    assert np.max(np.abs(turn["vectors"][-1] + turn["vectors"][0])) < 1e-12 and np.max(np.abs(turn["values"] - [-1, 1])) < 1e-12
    # Five levels of a spin of 2 that would all meet twice, and are kept apart by what is across.
    J = qm.spin.matrices(2)
    H = lambda x: (x * x / 2 - 2) * J["z"] + 0.5 * J["x"]
    x = np.linspace(-4, 4, 81)
    out = qm.levels.follow(H, x)
    assert np.max(np.abs(out["values"] - np.multiply.outer(np.hypot(x * x / 2 - 2, 0.5), [-2, -1, 0, 1, 2]))) < 1e-12
    for at, w, u in zip(x[::20], out["values"][::20], out["vectors"][::20]):
        assert np.max(np.abs(H(at) @ u - u * w)) < 1e-12 and np.max(np.abs(u.conj().T @ u - np.eye(5))) < 1e-12
    assert np.min(np.sum(out["vectors"][1:].conj() * out["vectors"][:-1], axis=1).real) > 0.5
    # A matrix that jumps, at 0 of all places, where numbers can get as close as they like.
    jump = qm.levels.follow(lambda x: np.diag([0.0, 1.0]) if x <= 0 else np.full((2, 2), 0.5), [-1.0, 0.0, 1.0])
    assert np.max(np.abs(np.sort(jump["values"]) - [0, 1])) < 1e-12
    # Places of any size: the last step is no reason to look less closely at the first.
    far = qm.levels.follow(lambda x: [[x, 0.1], [0.1, -x]], [-1.0, 1.0, 1e16])
    assert np.max(np.abs(far["values"][1] - math.hypot(1, 0.1) * np.array([-1, 1]))) < 1e-12
    for wide in (1e14, 1e16, 1e300):  # nor is the size of a step
        far = qm.levels.follow(lambda x: [[math.tanh(x), 0.1], [0.1, -math.tanh(x)]], [-1.0, wide])
        assert np.max(np.abs(far["values"][1] - math.hypot(1, 0.1) * np.array([-1, 1]))) < 1e-12
    # Equal at the start: what they are just after it tells them apart, and they do not jump.
    out = qm.levels.follow(lambda x: x * np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0.5]]), [0.0, 0.5, 1.0])
    assert np.max(np.abs(out["values"][-1] - [-1, 0.5, 1])) < 1e-12 and np.max(np.abs(out["vectors"][-1] - out["vectors"][0])) < 1e-9
    assert np.max(np.abs(qm.levels.follow(lambda x: np.eye(2), [1.0, 2.0])["values"] - 1)) < 1e-14


@pytest.mark.parametrize("j", [0, 0.5, 1, 2, 7.5])
def test_the_matrices_of_a_spin(qm, j):
    x, y, z = (qm.spin.matrices(j)[axis] for axis in "xyz")
    n = round(2 * j + 1)
    assert x.shape == (n, n) and np.max(np.abs(x @ y - y @ x - 1j * z)) < 1e-12 * n
    assert np.max(np.abs(x @ x + y @ y + z @ z - j * (j + 1) * np.eye(n))) < 1e-12 * n * n and np.allclose(np.diag(z), j - np.arange(n))
    up = np.eye(n)[0]
    assert np.max(np.abs(qm.matrix.evolve(y, up, 0.7) - qm.spin.rotation(j, 0.7) @ up)) < 1e-12


@pytest.mark.parametrize("atoms, sites, U, energy, variance, beside, one_each", [
    (2, 2, 4, -0.82842712, 0.14644661, 0.70710678, 0.853553), (4, 4, 0, -8, 0.75, 1, 0.09375), (4, 4, 4, -3.97651301, 0.33814320, 0.83520732, 0.405071),
    (4, 4, 20, -0.81831833, 0.02128913, 0.20873545, 0.957858), (5, 5, 4, -4.82215149, 0.34377350, 0.82598865, 0.307780)])
def test_the_ground_state_of_a_chain(qm, atoms, sites, U, energy, variance, beside, one_each):
    chain = qm.hubbard.chain(atoms, sites, 1.0, U, ring=sites > 2)
    low = chain.ground()
    psi = low["psi"]
    assert abs(low["energy"] - energy) < 1e-8 and np.max(np.abs(chain.variance(psi) - variance)) < 1e-8 and abs(chain.coherence(psi)[0, 1] - beside) < 1e-8
    assert abs(psi[np.array(chain.states).tolist().index([1] * sites)] ** 2 - one_each) < 1e-6 and np.min(psi) > 0


def test_bosons_on_sites(qm):
    # Two atoms on two sites: E = (U − √(U² + 16J²))/2, and which state is which.
    pair = qm.hubbard.chain(2, 2, 1.0, 4.0)
    assert np.array(pair.states).tolist() == [[2, 0], [1, 1], [0, 2]]
    low = pair.ground()
    assert abs(low["energy"] - (2 - math.sqrt(8))) < 1e-13 and abs(low["psi"][1] ** 2 - 0.8535533905932737) < 1e-13
    assert abs(qm.hubbard.chain(2, 2, 1.0, 4.0, ring=True).ground()["energy"] - low["energy"]) < 1e-13                          # two sites have one bond
    out = pair.evolve([1, 0, 0], [[1.0, 0.5], [0.0, -0.5]])
    assert out.shape == (2, 2, 3) and np.max(np.abs(out[1, 0] - [1, 0, 0])) < 1e-14 and np.max(np.abs(np.abs(out[0, 1]) - np.abs(out[1, 1]))) < 1e-13
    H = np.array([[4, -math.sqrt(2), 0], [-math.sqrt(2), 0, -math.sqrt(2)], [0, -math.sqrt(2), 4]])
    assert np.max(np.abs(out[0, 0] - qm.matrix.evolve(H, [1, 0, 0], 1.0))) < 1e-13
    # Free atoms on a ring all have the momentum 0, and pushed together hard enough there is one on each site.
    free, stuck = (qm.hubbard.chain(4, 4, 0.8, U, True, 1.2) for U in (0.0, 4000.0))
    low = free.ground()
    assert abs(low["energy"] + 2 * 0.8 * 4) < 1e-12 and np.max(np.abs(free.coherence(low["psi"]) - 1)) < 1e-12
    k = 2 * math.pi * np.arange(4) / 4
    assert np.max(np.abs(free.momentum(low["psi"], k) - [4, 0, 0, 0])) < 1e-12 and np.max(np.abs(free.variance(low["psi"]) - 0.75)) < 1e-12
    low = stuck.ground()
    assert np.max(stuck.variance(low["psi"])) < 1e-5 and np.max(np.abs(stuck.momentum(low["psi"], k) - 1)) < 3e-3
    assert abs(low["energy"] + 4 * 2 * 2 * 0.8**2 / 4000) < 1e-6                                                                 # two hops there and back on each bond
    # In between: the numbers add up in every state, and nothing of the energy or the norm is lost.
    chain = qm.hubbard.chain(5, 4, 0.7, 1.9, True, 1.3)
    psi = some_matrix(np.random.default_rng(8), 56)[0]
    end = chain.evolve(psi, 3.0)
    assert abs(np.linalg.norm(end) - np.linalg.norm(psi)) < 1e-12 * np.linalg.norm(psi) and abs(sum(chain.numbers(end)) - 5) < 1e-12
    c = chain.coherence(end)
    assert np.max(np.abs(c - c.conj().T)) < 1e-13 and np.max(np.abs(np.diag(c) - chain.numbers(end))) < 1e-13
    assert abs(sum(chain.momentum(end, k)) - 5) < 1e-12 and isinstance(chain.momentum(end, 0.3), float)

    def energy(psi):
        c, n = chain.coherence(psi), chain.numbers(psi)
        return -0.7 * 2 * sum(c[i, (i + 1) % 4].real for i in range(4)) + 1.9 / 2 * sum(chain.variance(psi) + n * n - n)
    assert abs(energy(end) - energy(psi)) < 1e-11 and energy(end) > chain.ground()["energy"]
    assert abs(energy(chain.ground()["psi"]) - chain.ground()["energy"]) < 1e-11
    assert qm.hubbard.chain(3, 1, 1.0, 2.0).ground()["energy"] == 6.0 and abs(qm.hubbard.chain(3, 3, 0.0, 2.0).ground()["energy"]) < 1e-13


def test_the_lobes_of_a_mott_state(qm):
    mu = np.linspace(0, 3, 301)
    for filling in (1, 2, 3):
        edge = qm.hubbard.lobe(mu, filling)
        tip = math.sqrt(filling * (filling + 1)) - 1
        assert np.all(edge[(mu < filling - 1) | (mu > filling)] == 0) and np.all(edge >= 0) and np.max(edge) <= qm.hubbard.lobe(tip, filling)
        assert abs(qm.hubbard.lobe(tip, filling) - (math.sqrt(filling + 1) - math.sqrt(filling)) ** 2) < 1e-14


def test_these_refuse_bad_input(qm):
    grid, walls, V = qm.Grid.periodic(16, 4.0), qm.Grid.dirichlet(16, 0.0, 1.0), np.zeros(16)
    s, e, le, h, up = qm.solve1d, qm.evolve1d, qm.levels, qm.hubbard, [1, 0]
    ok = lambda t: np.eye(2)
    chain = h.chain(2, 2)
    for bad in (lambda: s.condensate(V, walls, 1), lambda: s.condensate(V[1:], grid, 1), lambda: s.condensate(V + math.inf, grid, 1), lambda: s.condensate(V, grid, math.nan),
                lambda: s.condensate(V, grid, 1, 0), lambda: s.condensate(V, grid, 1, 1, -1), lambda: s.condensate(V[:3], qm.Grid.periodic(3, 1.0), 1), lambda: e.split_step(grid, V, 0.1, g=math.inf),
                lambda: e.coupled(walls, [[0]], 0.1), lambda: e.coupled(grid, [], 0.1), lambda: e.coupled(grid, [[0, 1]], 0.1), lambda: e.coupled(grid, [[0, 1], [2, 0]], 0.1),
                lambda: e.coupled(grid, [[V[1:]]], 0.1), lambda: e.coupled(grid, [[math.nan]], 0.1), lambda: e.coupled(grid, [[0]], 0.1, math.nan),
                lambda: e.coupled(grid, [[0]], 0.1).step(V, 1), lambda: e.coupled(grid, [[0]], 0.1).step([V, V], 1), lambda: e.coupled(grid, [[0]], 0.1).step([V], -1),
                lambda: le.evolve(ok, [1, 0, 0], [1.0]), lambda: le.evolve(ok, [0, 0], [1.0]), lambda: le.evolve(ok, up, [1.0, 0.5]), lambda: le.evolve(ok, up, [-1.0]),
                lambda: le.evolve(ok, up, [math.inf]), lambda: le.evolve(ok, up, [1.0], 0), lambda: le.evolve(ok, up, [1.0], step=0), lambda: le.evolve(ok, up, [1.0], start=math.nan),
                lambda: le.evolve(lambda t: [[0, 1], [0, 0]], up, [1.0]), lambda: le.evolve(lambda t: [[t, math.nan], [0, 0]], up, [1.0]),
                lambda: le.follow(ok, []), lambda: le.follow(ok, [math.nan]), lambda: le.follow(lambda x: [[0, x], [0, 0]], [0.0, 1.0]),
                lambda: qm.spin.matrices(0.3), lambda: qm.spin.matrices(-1),
                lambda: h.chain(0, 2), lambda: h.chain(2, 0), lambda: h.chain(1.5, 2), lambda: h.chain(2, 2, -1), lambda: h.chain(2, 2, 1, math.nan), lambda: h.chain(2, 2, hbar=0), lambda: h.chain(9, 9), lambda: h.chain(1, 201),
                lambda: chain.evolve([1, 0], 1), lambda: chain.evolve([0, 0, 0], 1), lambda: chain.evolve([1, 0, 0], math.inf), lambda: chain.numbers([1, 0]), lambda: chain.variance([1, 0]),
                lambda: chain.coherence([1, 0]), lambda: chain.momentum([0, 0, 0], 0), lambda: h.lobe(0.5, 0), lambda: h.lobe(0.5, 1.5)):
        with pytest.raises(ValueError):
            bad()

    def broken(t):
        raise KeyError("mine")
    for call in (lambda: le.evolve(broken, up, [1.0]), lambda: le.follow(broken, [0.0, 1.0])):               # what H raises comes out as it is
        with pytest.raises(KeyError, match="mine"):
            call()


# --- a free field ------------------------------------------------------------------------------------------------------
@pytest.mark.parametrize("mass, c, hbar", [(0.0, 1.0, 1.0), (0.8, 1.0, 1.0), (0.6, 1.4, 0.7)])
def test_a_field_carries_its_particles(qm, mass, c, hbar):
    f, g = qm.field.scalar(mass, c, hbar), qm.Grid.periodic(256, 80)
    psi = qm.packets.free_gaussian(3, -12, 2.0).psi(g.x)
    weight = np.abs(g.to_k(psi)) ** 2 * g.dk
    first, later = f.ripple(psi, g), f.ripple(psi, g, 9.0)
    moved = f.evolve(first["phi"], first["pi"], g, 9.0)
    assert all(np.allclose(moved[name], later[name], atol=1e-11) for name in ("phi", "pi"))
    # Each wave keeps its particles, and each of them has the energy ħω.
    for state in (first, later):
        assert np.allclose(f.quanta(state["phi"], state["pi"], g), weight, atol=1e-11)
        assert np.sum(f.energy(state["phi"], state["pi"], g)) * g.dx == pytest.approx(np.sum(hbar * f.frequency(g.k) * weight), rel=1e-12)
    one = f.particle(psi, g, 9.0)
    assert np.sum(one["energy"]) * g.dx == pytest.approx(np.sum(hbar * f.frequency(g.k) * weight), rel=1e-12)
    # Its mean place moves at the mean of the group velocities, which is c for no mass and less with one.
    speed = (g.moments(one["psi"])["mean"] - g.moments(psi)["mean"]) / 9
    assert speed == pytest.approx(np.sum(f.velocity(g.k) * weight), rel=1e-7)
    assert speed == pytest.approx(c, rel=1e-7) if mass == 0 else speed < 0.98 * c


def test_a_massless_pulse_keeps_its_shape_and_a_massive_one_does_not(qm):
    g = qm.Grid.periodic(256, 64)
    bump = np.exp(-g.x**2)
    for mass in (0.0, 1.0):
        out = qm.field.scalar(mass).evolve(bump, np.zeros(g.n), g, 12.0)["phi"]
        halves = 0.5 * (np.roll(bump, 48) + np.roll(bump, -48))             # one half each way, 12 or 48 points along
        assert (np.max(np.abs(out - halves)) < 1e-12) == (mass == 0)
        # Whatever the mass, nothing gets there before light.
        assert np.max(np.abs(out[np.abs(g.x) > 12 + 6])) < 1e-13


def test_a_field_without_waves_swings_at_its_gap_or_drifts(qm):
    g, still = qm.Grid.periodic(8, 4), np.ones(8)
    out = qm.field.scalar(0.5, 2, 0.8).evolve(still, 0 * still, g, 0.7)["phi"]
    assert np.allclose(out, np.cos(2.5 * 0.7), atol=1e-14)
    assert np.allclose(qm.field.scalar().evolve(still, 0.3 * still, g, 5.0)["phi"], 2.5, atol=1e-13)


def test_a_massless_field_has_no_particle_at_rest(qm):
    g, light = qm.Grid.periodic(8, 8), qm.field.scalar()
    still, moving = np.full(8, math.sqrt(1 / 8)), np.exp(2j * math.pi * g.x / 8) / math.sqrt(8)
    for psi, left in ((still, 0 * still), (0.6 * still + 0.8 * moving, 0.8 * moving)):
        one, wave = light.particle(psi, g), light.ripple(psi, g)
        share = np.sum(np.abs(left) ** 2) * g.dx
        assert np.allclose(one["psi"], left, atol=1e-15)
        assert np.sum(one["energy"]) * g.dx == pytest.approx(share * light.frequency(2 * math.pi / 8), abs=1e-15)
        assert np.sum(light.quanta(wave["phi"], wave["pi"], g)) == pytest.approx(share, abs=1e-15)
    assert np.allclose(qm.field.scalar(1e-3).particle(still, g)["psi"], still, atol=1e-15)               # with any mass it has one


def test_the_vacuum_of_a_field(qm):
    f, g = qm.field.scalar(0.9, 1.1, 0.7), qm.Grid.periodic(16, 6, 1.0)
    C = f.correlation(g)
    assert np.allclose(C[1:], C[:0:-1]) and C[0] == pytest.approx(np.sum(0.35 / f.frequency(g.k)) / 6)
    # What is drawn is a matrix times the normal numbers. That matrix times its transpose is the covariance.
    A = np.array([f.sample(row, g) for row in np.eye(16)]).T
    assert np.allclose(A @ A.T, C[np.abs(np.subtract.outer(range(16), range(16)))], atol=1e-13)
    # On a finer grid of the same length there are more waves, so more energy at rest: in one dimension about four times as much for half the step.
    fine = [f.zero_point(qm.Grid.periodic(n, 6)) for n in (512, 1024)]
    assert fine[1] / fine[0] == pytest.approx(4, rel=1e-3)
    # Far apart, two places know little of each other: the correlation falls off as e^{-mc r/ħ}, or a little faster. The shortest wave, at which the
    # grid stops, leaves a ripple of its own on that, which goes from point to point.
    far = np.convolve(qm.field.scalar(2.0).correlation(qm.Grid.periodic(4096, 40)), [1, 4, 6, 4, 1], "same") / 16
    fall = -np.log(far[232:400:24] / far[208:376:24]) / (24 * 40 / 4096)
    assert np.all((fall > 2.0) & (fall < 2.25)) and np.all(np.diff(fall) < 0)


def test_a_field_refuses_what_makes_no_sense(qm):
    g, f = qm.Grid.periodic(8, 4), qm.field.scalar(1.0)
    flat = np.zeros(8)
    for bad in (lambda: qm.field.scalar(-1), lambda: qm.field.scalar(math.nan), lambda: qm.field.scalar(math.inf), lambda: qm.field.scalar(1, 0), lambda: qm.field.scalar(1, 1, -1),
                lambda: f.evolve(flat, flat[:7], g, 1), lambda: f.sample(np.zeros(9), g), lambda: f.correlation(qm.Grid.dirichlet(8, 0, 1)),
                lambda: f.evolve(flat, flat, qm.Grid.dirichlet(8, 0, 1), 1)):
        with pytest.raises(ValueError):
            bad()
    assert qm.field.scalar().velocity(0.0) == 0 and qm.field.scalar().velocity([-3.0, 1e-300]).tolist() == [-1, 1]
