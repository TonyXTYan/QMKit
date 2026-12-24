"""Systems that are watched all the time and steered by what is seen, on every track: `lindblad.monitor` and `feedback`."""

import math

import numpy as np
import pytest

KEYS = ("x", "p", "xx", "pp", "xp")
NODES, WEIGHTS = np.polynomial.hermite_e.hermegauss(10)
WEIGHTS = WEIGHTS / WEIGHTS.sum()


def some(seed, n=4):
    rng = np.random.default_rng(seed)

    def draw(size=1.0):
        return size * (rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n)))

    A, F, B = draw(), draw(), draw()
    rho = B @ B.conj().T
    return A + A.conj().T, [draw(0.35), draw(0.3)], F + F.conj().T, rho / np.trace(rho), draw()[0]


def mean_step(watch, rho, drive=None):
    """One step averaged over every noise there can be, by Gauss and Hermite's rule: no chance in it."""
    out = 0
    for a, wa in zip(NODES, WEIGHTS):
        for b, wb in zip(NODES, WEIGHTS):
            out = out + wa * wb * watch.step(rho, [a, b], drive)["state"]
    return out


@pytest.mark.parametrize("efficiency", [[0.7, 0.0], 0.8, [1.0, 0.3]])
def test_the_mean_over_all_records_is_the_master_equation(qm, efficiency):
    H, (L, _), F, rho, _ = some(1)
    jumps = [L, 0.8 * L @ L]  # these commute, so a step is right to dt²
    off = []
    for dt in (0.08, 0.04, 0.02):
        got = mean_step(qm.lindblad.monitor(H, jumps, dt, efficiency, [F]), rho, [0.6])
        off.append(np.abs(got - qm.lindblad.evolve(H + 0.6 * F, jumps, rho, [dt])[0]).max())
    assert off[2] < 5e-5
    assert off[0] / off[1] > 5 and off[1] / off[2] > 5.5  # 8 for an error of dt³ a step


def test_the_table_in_the_guide(qm):
    """docs/feedback.md, "How far off a step is": the mean of one step, by Euler's rule, by Rouchon and Ralph's, and by `monitor`."""
    H, L, eta = np.array([[0, 1], [1, 0]]), 0.7 * np.diag([1.0, -1.0]), 0.6
    rho = qm.density.pure([0.6, 0.8j])
    seen = 2 * np.trace(L @ rho).real

    def euler(rho, dW, dt):
        return rho + dt * (-1j * (H @ rho - rho @ H) + L @ rho @ L - (L @ L @ rho + rho @ L @ L) / 2) + eta**0.5 * dW * (L @ rho + rho @ L - seen * rho)

    def rouchon(rho, dW, dt):
        dY = eta**0.5 * seen * dt + dW
        M = np.eye(2) - dt * (1j * H + L @ L / 2) + eta**0.5 * dY * L + eta / 2 * (dY**2 - dt) * L @ L
        out = M @ rho @ M.conj().T + (1 - eta) * dt * L @ rho @ L
        return out / np.trace(out).real

    table = {0.1: (8.2e-3, 3.6e-3, 3.3e-5), 0.05: (2.1e-3, 1.0e-3, 4.4e-6), 0.025: (5.4e-4, 2.6e-4, 7.9e-7)}
    for dt, row in table.items():
        watch, want = qm.lindblad.monitor(H, [L], dt, eta), qm.lindblad.evolve(H, [L], rho, [dt])[0]
        rules = (lambda xi: euler(rho, xi * dt**0.5, dt), lambda xi: rouchon(rho, xi * dt**0.5, dt), lambda xi: watch.step(rho, [xi])["state"])
        for rule, off in zip(rules, row):
            assert f"{np.abs(sum(w * rule(xi) for xi, w in zip(NODES, WEIGHTS)) - want).max():.1e}" == f"{off:.1e}"
    # Euler's rule makes an arrow too long as soon as dW² > dt (and a little more): no state.
    H, L, eta, seen = 0 * H, np.diag([1.0, -1.0]), 1.0, 0.0
    for xi, state in ((0.99, True), (1.01, False)):
        assert (np.linalg.eigvalsh(euler(np.full((2, 2), 0.5), xi * 0.01, 1e-4)).min() >= 0) == state


def test_nobody_watching_and_nothing_to_watch(qm):
    H, jumps, _, rho, psi = some(4)
    quiet = qm.lindblad.monitor(H, jumps, 0.05, efficiency=0).step(rho, [0.3, -2.0])
    assert np.all(quiet["record"] == 0)
    assert np.allclose(quiet["state"], qm.lindblad.evolve(H, jumps, rho, [0.05])[0], rtol=0, atol=1e-12)
    alone = qm.lindblad.monitor(H, [], 0.05)
    assert np.allclose(alone.step(psi, [])["state"], alone.follow(psi, []), rtol=0, atol=1e-13)
    after = alone.step(rho, [])["state"]
    assert np.allclose(after, qm.lindblad.evolve(H, [], rho, [0.05])[0], rtol=0, atol=1e-12)


def test_a_jump_with_a_large_part_that_tells_nothing(qm):
    """L + c with a real c moves the record of a Hermitian L by 2c√η and nothing else, however far the likelihoods go."""
    none, flip = np.zeros((2, 2)), np.array([[0, 1.0], [1, 0]])
    for rho in (np.array([1.0, 0]), np.array([[0.7, 0.1], [0.1, 0.3]])):
        for L in (0 * flip, flip):
            for eta in (1, 0.6):
                plain, moved = (qm.lindblad.monitor(none, [L + c * np.eye(2)], 1.0, eta) for c in (0, 20))
                a, b = plain.step(rho, [0.3]), moved.step(rho, [0.3])
                assert abs(b["record"][0] - a["record"][0] - 40 * eta**0.5) < 1e-11
                assert np.abs(b["state"] - a["state"]).max() < 1e-9
                assert np.abs(moved.follow(rho, b["record"]) - a["state"]).max() < 1e-9
    with pytest.raises(ValueError, match="too long"):
        qm.lindblad.monitor(none, [1e5 * flip], 1.0).step([1, 0], [0])


def test_jumps_that_do_not_commute(qm):
    H, jumps, _, rho, _ = some(2)
    off = [np.abs(mean_step(qm.lindblad.monitor(H, jumps, dt), rho) - qm.lindblad.evolve(H, jumps, rho, [dt])[0]).max() for dt in (0.04, 0.02, 0.01)]
    assert off[2] < 3e-5 and off[0] / off[1] > 3 and off[1] / off[2] > 3  # 4 for an error of dt² a step


def test_a_run_stays_a_state(qm):
    H, jumps, F, rho, psi = some(3)
    rng = np.random.default_rng(4)
    seen, half = (qm.lindblad.monitor(H, jumps, 0.05, e, [F]) for e in (1, 0.5))
    at, mixed = psi, rho
    for _ in range(60):
        noise, u = rng.normal(size=2), rng.normal(size=1)
        both = seen.step(np.outer(at, at.conj()), noise, u)
        one = seen.step(at, noise, u)
        at = one["state"]
        assert at.shape == (4,) and abs(np.linalg.norm(at) - 1) < 1e-13
        assert np.abs(both["state"] - np.outer(at, at.conj())).max() < 1e-12 and np.abs(both["record"] - one["record"]).max() < 1e-11
        mixed = half.step(mixed, noise, u)["state"]
        assert abs(np.trace(mixed) - 1) < 1e-13 and np.linalg.eigvalsh(mixed).min() > -1e-14 and np.abs(mixed - mixed.conj().T).max() < 1e-13
    # A state that half is missed of becomes a matrix, and what is not watched gives no record.
    assert half.step(psi, [0.1, 0.2])["state"].shape == (4, 4)
    blind = qm.lindblad.monitor(H, jumps, 0.05, 0)
    out = blind.step(rho, [3.0, -4.0])
    assert np.all(out["record"] == 0) and np.abs(out["state"] - qm.lindblad.evolve(H, jumps, rho, [0.05])[0]).max() < 1e-13
    # With nothing to watch at all it is Schrödinger's equation, phase and all.
    alone = qm.lindblad.monitor(H, [], 0.3)
    psi = psi / np.linalg.norm(psi)
    assert np.abs(alone.step(psi, [])["state"] - qm.matrix.evolve(H, psi, 0.3)).max() < 1e-13


def test_following_a_record_gives_the_same_state(qm):
    H, jumps, F, rho, psi = some(5)
    watch = qm.lindblad.monitor(H, jumps, 0.1, [0.6, 1.0], [F])
    out = watch.step(rho, [1.2, -0.4], [0.3])
    assert np.abs(watch.follow(rho, out["record"], [0.3]) - out["state"]).max() < 1e-14
    atom = qm.feedback.oscillator(0.3, 0.6, 0.05, 1.3, 0.7, 1.4)
    steps, start = atom.stepper(0.2), {**atom.thermal(2), "x": 0.5, "p": -1.0}
    out = steps.step(start, -0.7, 0.4)
    after = steps.follow(start, out["record"], 0.4)
    assert all(abs(after[k] - out["state"][k]) < 1e-13 for k in KEYS)


def moments(rho, x, p):
    of = lambda A: np.sum(rho * A.T).real
    a, b = of(x), of(p)
    return np.array([a, b, of(x @ x) - a * a, of(p @ p) - b * b, of(x @ p + p @ x) / 2 - a * b])


def test_the_density_matrix_and_the_gaussian_formulas_agree_run_by_run(qm):
    """The same noise through both, with heat, an imperfect detector and a force that answers: they come together as dt²."""
    n, hbar, m, omega, strength, efficiency, heating = 44, 1.4, 0.7, 1.3, 0.2, 0.6, 0.05
    a = np.asarray(qm.fock.lower(n))
    x = math.sqrt(hbar / (2 * m * omega)) * (a + a.T)
    p = 1j * math.sqrt(hbar * m * omega / 2) * (a.T - a)
    H = hbar * omega * np.diag(np.arange(n) + 0.5)
    atom = qm.feedback.oscillator(strength, efficiency, heating, omega, m, hbar)
    hold = atom.control(1.0)
    fine = np.random.default_rng(3).normal(size=64)
    off = []
    for each in (1, 2):
        noise = fine.reshape(-1, each).sum(axis=1) / math.sqrt(each)
        dt = 1.0 / noise.size
        steps = atom.stepper(dt)
        watch = qm.lindblad.monitor(H, [math.sqrt(strength) * x, math.sqrt(heating) * x], dt, [efficiency, 0], [-x], hbar)
        state = atom.thermal(0.4)
        share = 0.4 / 1.4
        rho = np.diag((1 - share) * share ** np.arange(n)).astype(complex)
        for xi in noise:
            force = hold.force(state)
            one, all_ = steps.step(state, xi, force), watch.step(rho, [xi, 0], [force])
            state, rho = one["state"], all_["state"]
            assert abs(one["record"] - all_["record"][0] / (2 * math.sqrt(strength * efficiency))) < 0.02
        off.append(np.abs(moments(rho, x, p) - [state[k] for k in KEYS]).max())
    assert off[0] < 1e-4 and off[1] / off[0] > 3


ATOM = dict(strength=0.4, efficiency=0.5, heating=0.1, omega=1.2, m=0.8, hbar=1.1)


def test_where_the_filter_settles(qm):
    atom = qm.feedback.oscillator(**ATOM)
    v = atom.variances
    assert abs(v["xx"] * v["pp"] - v["xp"] ** 2 - (atom.hbar / 2 / atom.purity) ** 2) < 1e-13
    off = []
    for dt in (0.1, 0.05):
        steps, state = atom.stepper(dt), atom.thermal(5)
        for _ in range(round(30 / dt)):
            state = steps.step(state, 0.0)["state"]
        off.append(max(abs(state[k] - v[k]) for k in v))
    assert off[1] < 2e-3 and 3.8 < off[0] / off[1] < 4.2


@pytest.mark.parametrize("dt", [0.03, 2.0])
def test_what_is_learnt_is_what_the_mean_wanders(qm, dt):
    """At any length of step, the spread that is left and that of the means make up the spread that nobody's looking leaves."""
    atom = qm.feedback.oscillator(**ATOM)
    steps, start = atom.stepper(dt), {**atom.thermal(1.5), "x": 0.3, "p": -0.9}
    at = [steps.step(start, xi, 0.7)["state"] for xi in NODES]
    mean = {k: sum(w * s[k] for w, s in zip(WEIGHTS, at)) for k in ("x", "p")}
    total = [sum(w * (s[a] * s[b] + s[a + b]) for w, s in zip(WEIGHTS, at)) - mean[a] * mean[b] for a, b in ("xx", "pp", "xp")]
    # The same from the equations of motion, with kicks of ħ²(strength + heating) a unit of time, by many short steps.
    A, D = np.array([[0, 1 / atom.m], [-atom.m * atom.omega**2, 0]]), np.diag([0, atom.hbar**2 * 0.5])
    V, z, n = np.diag([start["xx"], start["pp"]]), np.array([0.3, -0.9]), 4000
    fv, fz = (lambda V: A @ V + V @ A.T + D), (lambda z: A @ z + [0, 0.7])
    h = dt / n
    for _ in range(n):
        k = fv(V)
        V = V + h * fv(V + h / 2 * k)
        z = z + h * fz(z + h / 2 * fz(z))
    assert abs(mean["x"] - z[0]) < 1e-6 and abs(mean["p"] - z[1]) < 1e-6
    assert np.abs(np.array(total) - [V[0, 0], V[1, 1], V[0, 1]]).max() < 1e-6


def test_the_loop_holds_what_the_formula_says(qm):
    """Atoms that the filter never sees, each moved by its own kicks, and detectors with noise of their own: the loop only gets the records."""
    atom = qm.feedback.oscillator(0.5, 0.6, 0.3)
    hold, dt, runs, rng = atom.control(2.0), 0.02, 4000, np.random.default_rng(8)
    steps, still = atom.stepper(dt), atom.thermal()
    for _ in range(1500):
        still = steps.follow(still, 0.0)
    # Once its variances have settled, the filter is linear in what it expects, the record and the force, so 4000 runs go at once.
    ask = lambda x, p, record, force: [steps.follow({**still, "x": x, "p": p}, record, force)[k] for k in ("x", "p")]
    filter_ = np.array([ask(*row) for row in np.eye(4)]).T
    x, p, seen = np.zeros(runs), np.zeros(runs), np.zeros((2, runs))
    c, s, energy = math.cos(dt), math.sin(dt), []
    for i in range(1200):
        force = -hold.gain * seen[1] - hold.stiffness * seen[0]
        old = x
        x, p = c * (x - force) + s * p + force, c * p - s * (x - force) + math.sqrt(0.8 * dt) * rng.normal(size=runs)
        record = (x + old) / 2 + rng.normal(size=runs) / math.sqrt(4 * 0.6 * 0.5 * dt)
        seen = filter_ @ [*seen, record, force]
        energy.append(np.mean(x * x + p * p) / 2)
    assert abs(np.mean(energy[400:]) / hold.energy - 1) < 0.02


def test_the_best_strength(qm):
    """Without heat the gentlest look is the best. With heat there is a best strength, and beyond it looking costs more than it tells."""
    ks = np.geomspace(0.01, 30, 60)
    quiet, warm = ([qm.feedback.oscillator(k, 0.9, h).floor for k in ks] for h in (0, 0.3))
    assert np.all(np.diff(quiet) > 0)
    best = int(np.argmin(warm))
    assert 10 < best < 50 and np.all(np.diff(warm[: best + 1]) < 0) and np.all(np.diff(warm[best:]) > 0)
    assert abs(qm.feedback.oscillator(1e-9).floor - 0.5) < 1e-8  # the ground state, for who has the time
    atom = qm.feedback.oscillator(0.3, 0.8, 0.2)
    energies = [atom.control(g).energy for g in (0.1, 1, 10, 1000)]
    assert energies == sorted(energies, reverse=True) and 0 < energies[-1] - atom.floor < 2e-3
    # No other stiffness does better at the same price on force: less energy costs a larger mean square of it.
    price = lambda c: c.gain**2 * c.wander["pp"] + 2 * c.gain * c.stiffness * c.wander["xp"] + c.stiffness**2 * c.wander["xx"]
    best = atom.control(1.0)
    for more in (-0.1, 0.1):
        for gain in (0.95, 1.05):
            other = atom.control(gain, best.stiffness + more)
            assert other.energy > best.energy or price(other) > price(best)


def test_refusals(qm):
    H, jumps = np.diag([0.0, 1.0]), [np.array([[0, 1.0], [0, 0]])]
    ok = dict(H=H, jumps=jumps, dt=0.1)
    for bad in (dict(dt=0), dict(efficiency=1.1), dict(efficiency=-0.1), dict(efficiency=[1, 1]), dict(drives=[[[0, 1], [0, 0]]]), dict(drives=[np.eye(3)]), dict(hbar=0), dict(jumps=[np.eye(3)])):
        with pytest.raises(ValueError):
            qm.lindblad.monitor(**{**ok, **bad})
    watch = qm.lindblad.monitor(**ok, drives=[H])
    for args in (([1, 0], [0.1, 0.2]), ([1, 0], [math.nan]), ([0, 0], [0.1]), ([1, 0, 0], [0.1]), (-np.eye(2), [0.1]), ([1, 0], [0.1], [1, 2])):
        with pytest.raises(ValueError):
            watch.step(*args)
    for bad in (dict(strength=0), dict(efficiency=0), dict(efficiency=1.01), dict(heating=-1), dict(omega=0), dict(m=-1), dict(hbar=0), dict(heating=math.inf)):
        with pytest.raises(ValueError):
            qm.feedback.oscillator(**{**ATOM, **bad})
    atom = qm.feedback.oscillator(**ATOM)
    fine = atom.thermal()
    for call in (lambda: atom.stepper(0), lambda: atom.thermal(-1), lambda: atom.control(0), lambda: atom.control(1, -1.5), lambda: atom.energy({**fine, "xx": fine["xx"] / 2}),
                 lambda: atom.stepper(0.1).step({**fine, "xp": 5.0}, 0.0), lambda: atom.stepper(0.1).step(fine, math.nan), lambda: atom.stepper(0.1).follow(fine, 0.0, math.inf)):
        with pytest.raises(ValueError):
            call()
    assert atom.energy(fine) == pytest.approx(atom.hbar * atom.omega / 2, rel=1e-14)
