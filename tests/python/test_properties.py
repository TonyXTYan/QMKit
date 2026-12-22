"""Properties that hold on every track: transforms, solvers and evolution checked against closed forms."""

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


def test_superposition_course_example(qm):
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
    """The course's packet-hitting-a-barrier widget: the transmitted fraction is near T(E) for a narrow-k packet."""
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
