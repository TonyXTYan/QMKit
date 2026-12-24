"""What goes around a formula, on every track: units, errors carried through a calculation, and textbook conventions."""

import itertools
import math

import numpy as np
import pytest

RB87, D2 = 86.909180527, 0.780241209686       # u and µm


def systems(qm):
    u = qm.units
    return [u.SI, u.EV_NM_FS, u.ATOMIC, u.LAB_ATOM, u.relativistic("eV"), u.relativistic("GeV"), u.scaled(RB87, 1.5, u.LAB_ATOM), u.recoil(RB87, 2 * math.pi / D2, u.LAB_ATOM)]


# --- units -------------------------------------------------------------------------------------------------------------
def test_the_labels_of_a_system_name_the_size_of_its_units(qm):
    u = qm.units
    for system in systems(qm)[:6]:
        for quantity in ("mass", "length", "time", "energy", "temperature"):
            assert math.isclose(u.convert(1, quantity, system, getattr(system, quantity)), 1, rel_tol=1e-11), (system.name, quantity)


def test_the_constants_of_a_system_are_the_same_everywhere(qm):
    u = qm.units
    of = {"hbar": "action", "h": "action", "c": "velocity", "m_e": "mass", "m_u": "mass", "k_B": (1, 2, -2, -1)}
    names = {"m_u": "u"}
    for system, (field, quantity) in itertools.product(systems(qm), of.items()):
        assert math.isclose(u.convert(getattr(system, field), quantity, system, names.get(field, field)), 1, rel_tol=1e-11), (system.name, field)
        if field in system.ones:
            assert getattr(system, field) == 1


def test_published_numbers(qm):
    u = qm.units
    near = lambda got, want, digits: math.isclose(got, want, rel_tol=0.6 * 10.0 ** -digits)
    # CODATA 2022 as NIST lists it, none of which is among the constants that the code holds
    assert near(u.convert(1, "time", u.ATOMIC, "s"), 2.4188843265864e-17, 13)
    assert near(u.convert(1, "velocity", u.ATOMIC, "m/s"), 2.18769126216e6, 11)
    assert near(u.convert(1, "momentum", u.ATOMIC, u.SI), 1.99285191545e-24, 11)
    assert near(u.convert(1, "force", u.ATOMIC, "N"), 8.2387235038e-8, 10)
    assert near(u.ATOMIC.c, 137.035999177, 11)
    assert near(u.convert(1, "length", u.relativistic("MeV"), "fm"), 197.3269804, 9)
    assert near(u.convert(1, "energy", "eV", "h THz"), 241.7989242, 9)
    assert near(u.convert(1, "temperature", u.relativistic("eV"), "K"), 11604.51812, 9)
    assert near(u.convert(1, "mass", "u", u.relativistic("MeV")), 931.49410372, 10)
    assert near(u.convert(1, "mass", "m_e", u.relativistic("MeV")), 0.51099895069, 10)
    assert near(u.convert(1, "energy", "Eh", "eV"), 27.211386245981, 13)
    # The D2 line of rubidium 87, from Steck's tables: recoil frequency, velocity and temperature, the last two for ħk/m and 2E_r/k_B
    rb = u.recoil(RB87, 2 * math.pi / D2, u.LAB_ATOM)
    assert near(u.convert(1, "energy", rb, "h kHz"), 3.7710, 4)
    assert near(2 * u.convert(1, "velocity", rb, "mm/s"), 5.8845, 4)
    assert near(2 * u.convert(1, "temperature", rb, "nK"), 361.96, 4)


def test_one_calculation_in_many_units(qm):
    # An electron in a box of 1 nm and a packet that spreads, worked out in each system, and in the one where ħ = m = 1.
    u = qm.units
    want = [0.37603016, 0.63137]
    box = lambda L, m, hbar: qm.wells.infinite(L, m, hbar).energy(1)
    wide = lambda s, t, m, hbar: qm.packets.free_gaussian(s, m=m, hbar=hbar).sigma(t)
    for system in [u.SI, u.EV_NM_FS, u.ATOMIC, u.LAB_ATOM, u.relativistic("keV"), u.scaled(1, 0.3, u.ATOMIC)]:
        length = lambda nm: u.convert(nm, "length", "nm", system)
        got = u.convert(box(length(1), system.m_e, system.hbar), "energy", system, "eV")
        assert math.isclose(got, want[0], rel_tol=1e-7), system.name
        got = u.convert(wide(length(0.5), u.convert(3, "time", "fs", system), system.m_e, system.hbar), "length", system, "nm")
        assert math.isclose(got, 0.5 * math.sqrt(1 + (0.6582119569 * 3 / (2 * 5.685630111 * 0.25)) ** 2), rel_tol=1e-8), system.name


def test_natural_units_say_that_their_size_is_open(qm):
    u = qm.units
    assert u.NATURAL.ones == ("hbar", "m") and u.NATURAL.scale is None and u.NATURAL.m_u is None
    for call in (lambda: u.convert(1, "energy", u.NATURAL, "eV"), lambda: u.convert(1, "length", "nm", u.NATURAL), lambda: u.scaled(1, 1, u.NATURAL), lambda: u.recoil(1, 1, u.NATURAL)):
        with pytest.raises(ValueError, match="open"):
            call()


def test_units_are_read_as_they_are_written(qm):
    c = qm.units.convert
    assert c(2, "length", "um", "nm") == c(2, "length", "µm", "nm") == c(2, "length", "μm", "nm") == pytest.approx(2000, rel=1e-15)
    assert c(1, "energy", "kg m^2 s^-2", "J") == 1 and c(1, "energy", "kg m^2/s^2", "mJ") == pytest.approx(1000, rel=1e-15)
    assert c(1, "time", "min", "s") == 60 and c(1, "frequency", "1/ms", "kHz") == pytest.approx(1, rel=1e-15)
    assert c(1, "length", "angstrom", "pm") == pytest.approx(100, rel=1e-14) and c(1, "mass", "kg", "g") == pytest.approx(1000, rel=1e-15)
    assert np.allclose(c([1, 2.5], "time", "ms", "s"), [1e-3, 2.5e-3], rtol=1e-15) and isinstance(c(1, "time", "s", "s"), float)
    for quantity, a, b in (("length", "nm", "s"), ("length", "furlong", "m"), ("length", "", "m"), ("length", "m/", "m"), ("frequency", "1/s/s", "Hz"), ("length", "m^", "m"), ("length", "m^1.5", "m"),
                           ("length", "mm m", "m"), ("size", "m", "m"), ([1, 0], "kg", "g"), ([0, math.nan, 0, 0], "m", "m"), ("length", 3, "m"), ("length", "^2", "m"), ("mass", "ku", "u")):
        with pytest.raises(ValueError):
            c(1, quantity, a, b)
    for bad in (lambda: qm.units.relativistic("J"), lambda: qm.units.scaled(0, 1), lambda: qm.units.recoil(1, -1), lambda: qm.units.scaled(1, 1, "SI")):
        with pytest.raises(ValueError):
            bad()


# --- errors --------------------------------------------------------------------------------------------------------------
def seeded(seed=1):
    return np.random.default_rng(seed).random


def test_an_exponential_has_a_known_spread(qm):
    # e^{sz}, with z normal, has mean e^{s²/2} and variance e^{s²}(e^{s²} − 1); its middle 68 % lie between e^{−s} and e^{s}.
    for s, way in ((0.05, "derivative"), (0.8, "sampling")):
        got = qm.uncertainty.propagate(math.exp, 0, s, samples=20000, random=seeded())
        true = math.sqrt(math.exp(s * s) * math.expm1(s * s))
        assert got["method"] == way and got["linear"] == (way == "derivative") and got["value"] == 1
        assert abs(got["sigma"] - true) <= (got["sigma_error"] if way == "derivative" else 5 * got["sigma_error"])
        assert math.isclose(got["low"], math.exp(-s), rel_tol=0.03) and math.isclose(got["high"], math.exp(s), rel_tol=0.03)
        if way == "sampling":
            assert abs(got["mean"] - math.exp(s * s / 2)) < 5 * true / math.sqrt(20000)
            assert abs(got["contributions"][0] - s) < 1e-4


def test_sigma_error_bounds_what_the_tangent_leaves_out(qm):
    # Exactly so for powers up to the fourth in each input and one product of the two. The true spread is a sum over products of Gauss points.
    r = np.random.default_rng(5)
    z, w = np.polynomial.hermite_e.hermegauss(9)
    w = w / w.sum()
    shares = []
    for _ in range(60):
        c = np.zeros((5, 5))
        c[0], c[:, 0], c[1, 1] = r.normal(size=5), r.normal(size=5), r.normal()
        x, a = r.normal(size=2), np.abs(r.normal(size=2)) * 10.0 ** r.uniform(-2, 0)
        f = lambda u, v: float(np.polynomial.polynomial.polyval2d(u, v, c))
        got = qm.uncertainty.propagate(f, x, a, method="derivative")
        values = np.array([[f(x[0] + a[0] * p, x[1] + a[1] * q) for q in z] for p in z])
        true = math.sqrt(w @ (values - w @ values @ w) ** 2 @ w)
        shares.append(abs(got["sigma"] - true) / got["sigma_error"])
        assert math.isclose(got["sigma_error"], got["nonlinearity"] * got["sigma"], rel_tol=1e-12)
        # Its mean square distance from the tangent at x, by the same points.
        d = [np.polynomial.polynomial.polyval2d(*x, np.polynomial.polynomial.polyder(c, axis=axis)) for axis in (0, 1)]
        off = values - f(*x) - np.add.outer(a[0] * z * d[0], a[1] * z * d[1])
        assert max(shares) <= 1 and math.isclose(got["sigma_error"], math.sqrt(w @ off**2 @ w), rel_tol=1e-9)
    assert max(shares) > 0.5                                                         # and no larger than it has to be


def test_tunnelling_goes_over_to_samples_as_the_error_grows(qm):
    T = lambda V0, a: qm.scatter.barrier(V0, a).T(1.0)
    small = qm.uncertainty.propagate(T, [5, 2], [0.02, 0.005])
    large = qm.uncertainty.propagate(T, [5, 2], [0.2, 0.2], random=seeded())
    assert small["method"] == "derivative" and large["method"] == "sampling" and large["nonlinearity"] > 1
    asked = qm.uncertainty.propagate(T, [5, 2], [0.2, 0.2], method="derivative")
    assert asked["method"] == "derivative" and not asked["linear"] and asked["sigma"] < large["sigma"] / 1.5
    assert large["low"] < large["value"] < large["high"] and large["mean"] > large["value"]


def test_what_a_tangent_cannot_see_is_noticed(qm):
    p = qm.uncertainty.propagate
    for f, x, e in ((lambda x: x * x, 0, 1), (lambda x, y: x * y, [0, 0], [1, 1]), (lambda x: float(x > 0.5), 0, 1), (math.sqrt, 1, 0.6)):
        if f is math.sqrt:                     # which refuses what lies below 0
            got = p(f, x, e, method="derivative")
            assert got["sigma_error"] == math.inf
            with pytest.raises(ValueError):
                p(f, x, e, random=itertools.cycle([0.999, 0.5]).__next__)
        else:
            assert p(f, x, e, random=seeded())["method"] == "sampling"
        assert p(f, x, e, method="derivative")["linear"] is False
    flat = p(lambda x: 3.0, 1, 0.5)
    assert flat["method"] == "derivative" and flat["sigma"] == flat["nonlinearity"] == 0
    exact = p(lambda x, y: [x, y], [1, 2], [0, 0])
    assert exact["linear"] and list(exact["sigma"]) == [0, 0]


def test_correlated_inputs_and_outputs(qm):
    u = qm.uncertainty
    cov = u.covariance([0.1, 0.2], [[1, 0.5], [0.5, 1]])
    assert np.allclose(cov, [[0.01, 0.01], [0.01, 0.04]], rtol=1e-15)
    got = u.propagate(lambda x, y: [x + y, x - y], [1, 2], cov)
    J = np.array([[1, 1], [1, -1]])
    assert np.allclose(got["covariance"], J @ cov @ J.T, rtol=1e-12) and np.shape(got["contributions"]) == (2, 2)
    # What comes out goes in again: the way back is the start.
    back = u.propagate(lambda s, d: [(s + d) / 2, (s - d) / 2], got["value"], got["covariance"])
    assert np.allclose(back["value"], [1, 2], rtol=1e-14) and np.allclose(back["covariance"], cov, rtol=1e-11)
    # Errors that are one and the same cancel in a difference, and are not refused.
    same = u.covariance([0.1, 0.1], [[1, 1], [1, 1]])
    assert u.propagate(lambda x, y: x - y, [3, 1], same)["sigma"] < 1e-14
    drawn = u.propagate(lambda x, y: [x + y, x - y], [1, 2], cov, method="sampling", samples=20000, random=seeded(3))
    assert np.allclose(drawn["covariance"], J @ cov @ J.T, atol=0.0025)
    assert drawn["nonlinearity"] is None and drawn["linear"] is None and drawn["contributions"] is None


def test_an_offset_hides_no_error(qm):
    got = qm.uncertainty.propagate(lambda x: 1e14 + x * x, 0, 1)
    assert got["method"] == "sampling" and not got["linear"]
    assert got["sigma"] == pytest.approx(math.sqrt(2), rel=0.2)
    # The same draws, with and without the offset; 1e10 leaves them six digits.
    spread = lambda top: qm.uncertainty.propagate(lambda x: top + x * x, 0, 1, method="sampling", samples=20000, random=seeded(3))
    for top in (1e10, 1e14):
        for field in ("sigma", "sigma_error"):
            assert spread(top)[field] == pytest.approx(spread(0)[field], rel=1e-17 * top + 1e-9)
        assert spread(top)["mean"] - top == pytest.approx(spread(0)["mean"], abs=2e-16 * top)
    flat = qm.uncertainty.propagate(lambda x: 1e14, 0, 1)
    assert (flat["method"], flat["sigma"], flat["sigma_error"]) == ("derivative", 0, 0)


def test_an_input_near_its_last_digit(qm):
    # At 1e15 the numbers lie an eighth apart, so a step of a tenth is not a tenth.
    for x, f, slope in ((1e15, lambda x: x, 1), (1e15, lambda x: 1.1 * x, 1.1), (1e15, lambda x: x - 1e15, 1), (-3e12, lambda x: 7 * x, 7)):
        got = qm.uncertainty.propagate(f, x, 1, random=seeded(3))
        assert abs(got["sigma"] - slope) <= max(5 * got["sigma_error"], 1e-3), got
    with pytest.raises((ValueError, RuntimeError), match="nearer origin"):
        qm.uncertainty.propagate(lambda x: x, 1e16, 1)
    # A constant that rounding stirs is a constant.
    circle = qm.uncertainty.propagate(lambda x: math.sin(x) ** 2 + math.cos(x) ** 2, 1, 0.3)
    assert circle["method"] == "derivative" and circle["sigma"] < 1e-14


def test_what_almost_perfect_correlation_leaves(qm):
    for gap in (1e-6, 1e-9, 1e-12, 1e-14):
        r = 1 - gap
        got = qm.uncertainty.propagate(lambda x, y: x - y, [0, 0], [[1, r], [r, 1]], method="derivative")
        assert got["sigma"] == pytest.approx(math.sqrt(2 * (1 - r)), rel=1e-15 / gap + 1e-9)
    same = qm.uncertainty.propagate(lambda x, y: x - 3 * y, [0, 0], [[9, 3], [3, 1]])
    assert same["sigma"] == pytest.approx(0, abs=1e-15)


def test_one_cause_for_every_error(qm):
    # Four inputs that a single number moves, as a program prints the matrix: with all its digits, and with twelve.
    rng = np.random.default_rng(3)
    for _ in range(100):
        moves = rng.normal(size=4) * [1, 1e-3, 50, 7]
        full = np.outer(moves, moves)
        for cov in (full, np.array([[float(f"{v:.12g}") for v in row] for row in full])):
            got = qm.uncertainty.propagate(lambda *x: list(x), [0] * 4, cov, method="derivative")
            assert np.allclose(got["covariance"], full, rtol=1e-9)


def test_second_order_is_exact_with_correlation_too(qm):
    # For xᵀHx/2 what the tangent leaves out has the mean tr(HC)/2 and the variance tr(HCHC)/2.
    rng = np.random.default_rng(5)
    for _ in range(20):
        H, root = rng.normal(size=(2, 3, 3))
        H, cov = H + H.T, root @ root.T
        got = qm.uncertainty.propagate(lambda *x: float(np.array(x) @ H @ np.array(x) / 2), [1, -2, 0.5], cov, method="derivative")
        HC = H @ cov
        assert got["sigma_error"] == pytest.approx(math.sqrt(np.trace(HC @ HC) / 2 + np.trace(HC) ** 2 / 4), rel=1e-9)


def test_sampling_takes_many_inputs(qm):
    n = 1000  # half a million pairs, which sampling has no use for
    got = qm.uncertainty.propagate(lambda *x: math.fsum(x), [1.0] * n, [0.1] * n, method="sampling", samples=100, random=seeded(3))
    assert got["value"] == n and got["sigma"] == pytest.approx(0.1 * math.sqrt(n), rel=0.3)


def test_a_count_may_be_written_as_a_float(qm):
    few, same = (qm.uncertainty.propagate(lambda x: x * x, 1, 1, method="sampling", samples=n, random=seeded(3)) for n in (1e2, 100))
    assert few == same


def test_a_level_of_a_well_against_its_own_derivative(qm):
    # The virial of a finite well: dE/dV0 = −(chance to be inside), dE/dm = −⟨p²⟩/2m², here by quadrature of the state.
    V0, a = 20.0, 1.0
    well = qm.wells.finite(V0, a)
    grid = qm.Grid.periodic(8192, 24)
    density = np.abs(well.psi(2, grid.x)) ** 2
    inside = float(grid.integrate(density * grid.coverage(-a, a)))
    got = qm.uncertainty.propagate(lambda v: qm.wells.finite(v, a).energy(2), V0, 0.3)
    assert got["linear"] and math.isclose(got["sigma"], 0.3 * inside, rel_tol=1e-4)


def test_errors_refuse_bad_input(qm):
    p, cov = qm.uncertainty.propagate, qm.uncertainty.covariance
    f, g = lambda x: x, lambda x, y: x + y
    for bad in (lambda: p(f, 1, -1), lambda: p(f, 1, [1, 1]), lambda: p(f, [], []), lambda: p(f, math.nan, 1), lambda: p(f, 1, math.inf), lambda: p(f, 1, 1, method="best"), lambda: p(f, 1, 1, tolerance=-1),
                lambda: p(f, 1, 1, samples=5), lambda: p(f, 1, 1, samples=20.5), lambda: p(lambda x: 1j, 1, 1), lambda: p(lambda x: [], 1, 1), lambda: p(lambda x: math.nan, 1, 1),
                lambda: p(lambda x: [1] * (1 + (x > 1)), 1, 1), lambda: p(g, [1, 1], [[1, 2], [2, 1]]), lambda: p(g, [1, 1], [[1, 0.5], [0, 1]]), lambda: p(g, [1, 1], [[1, 0, 0], [0, 1, 0]]),
                lambda: p(g, [1, 1], [[0, 1], [1, 1]]), lambda: p(f, 1, 1, method="sampling", random=lambda: 1.0), lambda: cov([1, 1], [[1, 2], [2, 1]]), lambda: cov([1, 1], [[1, 0]]), lambda: cov([1, -1], [[1, 0], [0, 1]]),
                lambda: cov([1, 1], [[2, 0], [0, 1]])):
        with pytest.raises(ValueError):
            bad()

    def broken(x):
        raise KeyError("mine")
    with pytest.raises(KeyError, match="mine"):                                                      # what f raises comes out as it is
        p(broken, 1, 1)


# --- conventions -----------------------------------------------------------------------------------------------------------
TABLES = {"gaussian_width": ("sigma", "amplitude", "waist", "fwhm", "exponent"), "size": ("width", "half_width"), "frequency": ("angular", "cycles", "period"), "rabi": ("full", "half", "cycles"),
          "detuning": ("light_minus_atom", "atom_minus_light"), "decay": ("population", "amplitude", "lifetime", "half_life", "linewidth"), "lattice_depth": ("full", "cosine")}


def test_every_translation_goes_there_and_back(qm):
    c = qm.conventions.convert
    for quantity, names in TABLES.items():
        for a, b, d in itertools.product(names, repeat=3):
            assert math.isclose(c(c(1.7, quantity, a, b), quantity, b, d), c(1.7, quantity, a, d), rel_tol=1e-14)
    assert np.allclose(c([1, 2], "size", "half_width", "width"), [2, 4]) and c(0, "rabi", "half", "full") == 0
    for bad in (lambda: c(1, "colour", "a", "b"), lambda: c(1, "size", "radius", "width"), lambda: c(1, "size", "width", "radius"), lambda: c(0, "decay", "population", "lifetime"), lambda: c(-1, "frequency", "period", "cycles")):
        with pytest.raises(ValueError):
            bad()


def test_the_library_keeps_the_convention_that_comes_first(qm):
    c, x = qm.conventions.convert, np.linspace(-3, 3, 7)
    packet = qm.packets.free_gaussian(0.8)
    a = c(0.8, "gaussian_width", "sigma", "exponent")
    assert np.allclose(np.abs(packet.psi(x)), np.abs(packet.psi(0.0)) * np.exp(-a * x**2), rtol=1e-13)
    half = c(0.8, "gaussian_width", "sigma", "fwhm") / 2
    assert math.isclose(packet.density(half), packet.density(0.0) / 2, rel_tol=1e-13)
    # A drive H = ħΩ'σx empties state 0 as sin²(Ω't).
    assert math.isclose(qm.qubit.rabi(c(0.7, "rabi", "half", "full"), 0.0, 1.1), math.sin(0.7 * 1.1) ** 2, rel_tol=1e-13)
    # A level that loses its amplitude at 0.3.
    jump = math.sqrt(c(0.3, "decay", "amplitude", "population")) * np.asarray(qm.fock.lower(2))
    left = qm.lindblad.evolve(np.zeros((2, 2)), [jump], np.diag([0.0, 1.0]), [1.5])[0][1, 1]
    assert math.isclose(abs(left), math.exp(-0.3 * 1.5) ** 2, rel_tol=1e-11)


@pytest.mark.parametrize("name", ["symmetric", "one_sided", "forward", "cycles", "momentum"])
@pytest.mark.parametrize("sign", [-1, 1])
def test_a_transform_by_its_definition(qm, name, sign):
    g = qm.Grid.periodic(256, 40.0, 0.7)
    psi = qm.packets.free_gaussian(1.3, x0=0.9, k0=1.5).psi(g.x)
    F = qm.conventions.fourier(name, sign, hbar=1.7)
    out = F.from_core(g.k, g.to_k(psi))
    q, phi = out["q"], out["phi"]
    by_hand = lambda one: F.factor * np.sum(psi * np.exp(-1j * F.scale * one * g.x)) * g.dx
    assert np.sign(F.scale) == -sign and all(abs(phi[i] - by_hand(q[i])) < 1e-12 for i in (100, 128, 140, 150))
    dq = abs(q[1] - q[0])
    assert math.isclose(np.sum(np.abs(phi) ** 2) * dq * F.weight, 1, rel_tol=1e-12)
    back = F.inverse * np.sum(phi * np.exp(1j * F.scale * q * g.x[120])) * dq
    assert abs(back - psi[120]) < 1e-12
    home = F.to_core(q, phi)
    assert np.allclose(home["k"], g.k, atol=1e-13) and np.allclose(home["phi"], g.to_k(psi), atol=1e-14)


def test_a_transform_of_ones_own(qm):
    F = qm.conventions.fourier(factor=0.5, scale=3.0)
    assert (F.factor, F.scale) == (0.5, 3.0) and math.isclose(F.inverse, 3 / math.pi, rel_tol=1e-15)
    one = F.from_core(1.5, 2.0)
    assert one["q"] == 0.5 and isinstance(one["phi"], float) and math.isclose(one["phi"], math.sqrt(2 * math.pi), rel_tol=1e-15)
    for bad in (dict(name="mine"), dict(sign=0), dict(hbar=0), dict(factor=0), dict(factor=-1), dict(scale=0), dict(scale=math.inf), dict(factor=math.nan)):
        with pytest.raises(ValueError):
            qm.conventions.fourier(**bad)


@pytest.mark.parametrize("layout, left, right", [("from_zero", 0, 1.6), ("centred", -0.8, 0.8), ("half_width", -1.6, 1.6)])
def test_wells_where_a_book_puts_them(qm, layout, left, right):
    w = qm.conventions.infinite_well(1.6, layout, m=0.7, hbar=1.3)
    f = qm.conventions.finite_well(30.0, 1.6, layout, "bottom", m=0.7, hbar=1.3)
    rim = qm.conventions.finite_well(30.0, 1.6, layout, m=0.7, hbar=1.3)
    for well in (w, f):
        assert math.isclose(well.left, left, abs_tol=1e-15) and math.isclose(well.right, right)
    d = qm.Grid.dirichlet(3999, left, right)
    states = [w.psi(n, d.x) for n in range(1, 5)]
    for (i, a), (j, b) in itertools.product(enumerate(states, 1), repeat=2):
        assert abs(d.integrate(a * b) - (i == j)) < 1e-9 and abs(d.integrate(a * d.x * b) - w.x_matrix(i, j)) < 1e-6
    assert w.psi(1, left - 0.01) == w.psi(1, right + 0.01) == 0 and math.isclose(w.mean_x(2), (left + right) / 2, abs_tol=1e-15)
    for n in (1, 2, 3):                        # the slope at the middle or the value there is positive, as for a cos and a sin
        if layout != "from_zero":
            assert w.psi(n, 0.0 if n % 2 else 0.01) > 0
    g = qm.Grid.periodic(16384, 40, (left + right) / 2)
    V = 30 * (1 - g.coverage(f.left, f.right))
    for n in range(1, f.count + 1):
        psi = f.psi(n, g.x)
        inside = g.integrate(psi**2 * V)
        kinetic = 1.3**2 / 1.4 * float(np.sum(np.abs(g.k * np.asarray(g.to_k(psi))) ** 2) * g.dk)
        assert math.isclose(inside + kinetic, f.energy(n), rel_tol=3e-3) and math.isclose(f.energy(n) - 30, rim.energy(n), rel_tol=1e-12)
    for bad in (lambda: qm.conventions.infinite_well(1, "left"), lambda: qm.conventions.infinite_well(0), lambda: qm.conventions.finite_well(1, 1, zero="top"), lambda: qm.conventions.finite_well(0, 1),
                lambda: f.energy(f.count + 1)):
        with pytest.raises(ValueError):
            bad()


def test_a_centred_well_swings_about_zero(qm):
    if qm.__name__ == "qmkit_rs":
        pytest.skip("the Rust track superposes its own wells")
    state = qm.superpose(qm.conventions.infinite_well(1.0, "centred"), [1, 1])
    assert math.isclose(state.mean_x(0), 16 / (9 * math.pi**2), rel_tol=1e-13)          # cos and +sin add up on the right
    assert math.isclose(state.mean_x(state.beat_period(1, 2) / 2), -16 / (9 * math.pi**2), rel_tol=1e-12)
