"""A flat quantum fluid (spec/api.md, `fluid`), on every Python track: what has to stay, what has to add up, and what is known of sound and vortices."""

import math
from fractions import Fraction

import numpy as np
import pytest


def test_vortex_pair_solves_the_point_vortex_equations(qm):
    orbit = qm.fluid.vortex_pair
    for sign in [-1, 1]:
        turn = orbit(1, 0, -1, 0, sign * math.tau, math.pi)
        assert turn["omega"] == sign / 2 and turn["distance"] == 2
        assert np.allclose([turn[k] for k in ("x1", "y1", "x2", "y2")], [0, sign, 0, -sign], atol=1e-14)
    start = np.array([2., -3., -1., 1.])
    gamma = -5.5

    def positions(state, t, g=gamma):
        pair = orbit(*state, g, t)
        return np.array([pair[k] for k in ("x1", "y1", "x2", "y2")])

    assert np.array_equal(positions(start, 0), start)
    assert np.array_equal(positions(start, 42, 0), start)
    for t in (0, -1.3, 9.5):
        end = positions(start, t)
        assert np.allclose(end[:2] + end[2:], start[:2] + start[2:], atol=1e-14, rtol=0)
        assert abs(np.linalg.norm(end[:2] - end[2:]) - 5) < 1e-14
        assert np.allclose(positions(end, -t), start, atol=1e-14, rtol=0)
        # The partner induces a velocity perpendicular to their separation.
        h = 1e-4
        velocity = (positions(start, t+h) - positions(start, t-h)) / (2*h)
        dx, dy = end[:2] - end[2:]
        wanted = gamma / (math.tau * 25) * np.array([-dy, dx, dy, -dx])
        np.testing.assert_allclose(velocity, wanted, atol=1e-11, rtol=1e-10)


def test_vortex_pair_scales_and_domain(qm):
    orbit = qm.fluid.vortex_pair
    for scale in (1e-200, 1e200):
        pair = orbit(scale, 0, -scale, 0, math.tau * scale, math.pi * scale)
        assert abs(pair["omega"] * scale - 0.5) < 1e-14
        assert abs(pair["y1"] / scale - 1) < 1e-14
    far = orbit(1e200, 0, 0, 0, 1, 1)
    assert far["omega"] == 0 and abs(far["y1"] * 1e200 - 0.5 / math.pi) < 1e-14
    for bad in (dict(x1=-1), dict(x1=1e-200, x2=0), dict(y1=math.inf), dict(t=math.nan), dict(circulation=True),
                dict(y2=1+1j), dict(x1=1e308, x2=-1e308), dict(circulation=1e308, t=1e308)):
        with pytest.raises(ValueError):
            orbit(**{**dict(x1=1, y1=0, x2=-1, y2=0, circulation=math.tau, t=math.pi), **bad})


@pytest.mark.parametrize("rate", [0, 0.2, 1.5, 4])
def test_damped_mode_has_second_order_error_and_accounts_for_all_the_energy(qm, rate):
    # q(0) = 1, q′(0) = 0. The repeated root at critical damping needs its own limit.
    omega, t = 1.5, 0.8
    d = math.sqrt(abs(omega**2 - rate**2))
    c, s = (math.cos, math.sin) if rate < omega else (math.cosh, math.sinh)
    u = s(d * t) / d if d else t
    exact = math.exp(-rate * t) * np.array([c(d * t) + rate * u, -omega * u])
    errors = []
    for n in (16, 32, 64):
        end = qm.fluid.damped_mode(omega, rate, 1, 0, t / n, n)
        x = np.array([end["q"], end["p"]])
        assert abs(x @ x / 2 + end["loss"] - 0.5) < 1e-14
        assert end["loss"] >= 0
        errors.append(np.linalg.norm(x - exact))
        bound = (omega + 2 * rate)**3 * t**3 / n**2
        assert errors[-1] <= bound
        assert abs(end["loss"] - (0.5 - exact @ exact / 2)) <= bound
    assert all(3.9 < a / b < 4.1 for a, b in zip(errors, errors[1:]))


def test_damped_mode_compounds_and_resolves_a_loss_smaller_than_a_rounding_unit(qm):
    step = qm.fluid.damped_mode
    assert step(1, 1, 1, -2, 0.1, 0) == {"q": 1, "p": -2, "loss": 0}
    assert step(0, 1e-20, 1, 1, 1, 1)["loss"] == 2e-20
    for dt in [0.07, 80]:
        a = step(2, 1.5, -1, 0.5, dt, 11)
        b = step(2, 1.5, a["q"], a["p"], dt, 7)
        c = step(2, 1.5, -1, 0.5, dt, 18)
        assert (b["q"], b["p"]) == (c["q"], c["p"])
        assert abs(a["loss"] + b["loss"] - c["loss"]) < 1e-14
        assert 0 <= c["loss"] <= 0.625
    for change in (dict(omega=-1), dict(rate=-1), dict(dt=0), dict(q=math.inf), dict(p=math.nan),
                   dict(omega=1e260), dict(q=[1, 2]), dict(q=np.complex128(1+2j)), dict(rate=False), dict(steps=np.bool_(True)),
                   dict(steps=math.inf), dict(steps=0.5), dict(steps=True), dict(steps=-1), dict(steps=1_000_001)):
        with pytest.raises(ValueError):
            step(**(dict(omega=2, rate=1, q=0, p=1, dt=1, steps=4) | change))


def test_damped_mode_rounding_residuals_bound_the_trace(qm):
    # DampedMode.trace_error. Fractions see both the exact recurrence and every bit of each returned number.
    h, w, rate = Fraction(1, 16), Fraction(5, 4), Fraction(3, 8)
    q, p = x, y = Fraction(3, 4), Fraction(-1, 8)
    bound = 0
    for _ in range(32):
        end = qm.fluid.damped_mode(float(w), float(rate), float(q), float(p), float(h), 1)
        u, v = Fraction(end["q"]), Fraction(end["p"])
        dq = u - q - h * w * (p + v) / 2
        dp = v - p + h * (w * (q + u) / 2 + rate * (p + v))
        bound += 2 * max(abs(dq), abs(dp))
        q, p = u, v
        mid = (y - w * h * x / 2) / (1 + rate * h + (w * h / 2)**2)
        x, y = x + w * h * mid, 2 * mid - y
        assert (q - x)**2 + (p - y)**2 <= bound**2
    assert 0 < bound < Fraction(1, 10**13)


def smooth(g, seed, amount=0.25, waves=2):
    """A wave around ψ = 1 made of a few long waves, so that the grid resolves its square and its slopes."""
    r = np.random.default_rng(seed)
    x, y = (2 * math.pi * np.arange(n) / n for n in g.shape)
    out = np.ones(g.shape, complex)
    for a in range(-waves, waves + 1):
        for b in range(-waves, waves + 1):
            out += amount / (1 + a * a + b * b) * (r.normal() + 1j * r.normal()) * np.exp(1j * (a * x[:, None] + b * y[None, :]))
    return out


def test_steps_with_a_push_keep_the_norm_go_back_and_are_of_second_order(qm):
    g = qm.Grid2D.periodic((32, 64), (12.0, 20.0))
    V, psi = np.real(smooth(g, 1)), smooth(g, 2)
    ends = [qm.evolve2d.split_step(g, V, dt, m=0.7, hbar=1.3, g=0.9).step(psi, round(0.4 / dt)) for dt in (0.02, 0.01, 0.0025)]
    assert math.isclose(g.norm(ends[0]), g.norm(psi), rel_tol=1e-12)
    assert np.max(abs(qm.evolve2d.split_step(g, V, -0.02, m=0.7, hbar=1.3, g=0.9).step(ends[0], 20) - psi)) < 1e-11
    assert 3.8 < np.max(abs(ends[0] - ends[2])) / np.max(abs(ends[1] - ends[2])) < 4.5


def test_a_run_with_a_push_is_its_steps_one_by_one(qm):
    g = qm.Grid2D.periodic((16, 32), (8.0, 9.0))
    V, psi, A = np.real(smooth(g, 3)), smooth(g, 4), (np.real(smooth(g, 5)), np.real(smooth(g, 6)))
    mask = qm.evolve2d.absorbing_mask(g, 2.0)
    for more in ({}, {"mask": mask}, {"mask": mask, "A": A}):
        s = qm.evolve2d.split_step(g, V, 0.05, g=2.0, **more)
        at_once, lost, one, lost_too = s.step(psi, 5, whole := np.zeros(g.shape)), whole, psi, np.zeros(g.shape)
        for _ in range(5):
            one = s.step(one, 1, lost_too)
        assert np.max(abs(at_once - one)) < 1e-13 and np.max(abs(lost - lost_too)) < 1e-13
        if more:
            assert math.isclose(g.norm(one) ** 2 + g.integrate(lost), g.norm(psi) ** 2, rel_tol=1e-12)


def test_another_potential_is_another_stepper(qm):
    g = qm.Grid2D.periodic(16, 8.0)
    V, U, psi, mask = np.real(smooth(g, 3)), np.real(smooth(g, 7)), smooth(g, 4), qm.evolve2d.absorbing_mask(g, 2.0)
    s = qm.evolve2d.split_step(g, V, 0.05, m=0.6, hbar=1.2, mask=mask, g=0.8)
    before, other = s.step(psi, 3), s.potential(U)
    assert np.array_equal(s.step(psi, 3), before)
    assert np.max(abs(other.step(psi, 3) - qm.evolve2d.split_step(g, U, 0.05, m=0.6, hbar=1.2, mask=mask, g=0.8).step(psi, 3))) < 1e-14


def test_at_rest_there_is_nothing_and_the_energy_stays(qm):
    g = qm.Grid2D.periodic((32, 64), (20.0, 36.0), 1.7)
    gas = qm.fluid.gas(g, g=0.9, density=1.3, m=0.7, hbar=1.2)
    rest = np.full(g.shape, math.sqrt(1.3) * np.exp(0.4j))
    parts = gas.spectra(rest)
    assert abs(gas.energy(rest)) < 1e-10 and gas.vortices(rest) == []
    assert all(np.max(abs(parts[name])) < 1e-10 for name in ("vortical", "sound", "pressure", "squeezed"))
    V, psi = 0.3 * np.real(smooth(g, 8)), math.sqrt(1.3) * smooth(g, 9)
    after = qm.evolve2d.split_step(g, V, 0.005, m=0.7, hbar=1.2, g=0.9).step(psi, 200)
    assert math.isclose(gas.energy(after, V), gas.energy(psi, V), rel_tol=1e-6)
    assert not math.isclose(gas.energy(after), gas.energy(psi), rel_tol=1e-3)                    # by itself this part changes


def test_bogoliubov_modes_diagonalise_the_small_wave_equations(qm):
    gas = qm.fluid.gas(qm.Grid2D.periodic(8, 8), g=0.9, density=1.2, m=0.8, hbar=1.1)
    k = np.array([[0.1, 0.5], [1.0, 10.0]])
    mode = gas.bogoliubov(k)
    u, v, structure = (mode[name] for name in ("u", "v", "structure"))
    free = (gas.hbar * k) ** 2 / (2 * gas.m)
    energy = gas.hbar * gas.frequency(k)
    assert u.shape == v.shape == structure.shape == k.shape
    assert np.all(u > v) and np.all(v > 0)
    np.testing.assert_allclose(u**2 - v**2, 1, rtol=1e-13)
    np.testing.assert_allclose((free + gas.mu) * u - gas.mu * v, energy * u, rtol=1e-13)
    np.testing.assert_allclose(gas.mu * u - (free + gas.mu) * v, energy * v, rtol=1e-13)
    np.testing.assert_allclose((u - v) ** 2, structure, rtol=1e-13)
    np.testing.assert_allclose(energy * structure, free, rtol=1e-13)
    # At opposite ends subtracting the two amplitudes or working v out from 1 − S loses all useful digits.
    long, short = (gas.bogoliubov(x / gas.healing) for x in (1e-18, 1e10))
    assert math.isclose(long["structure"], 5e-19, rel_tol=1e-13)
    assert math.isclose(short["v"], 1e-20, rel_tol=1e-13)
    for bad in (0, -1, [1, math.nan], math.inf):
        with pytest.raises(ValueError):
            gas.bogoliubov(bad)


def test_a_uniform_boost_preserves_kinetic_energy_in_the_centre_of_mass_frame(qm):
    g = qm.Grid2D.periodic((32, 16), (12.0, 9.0), (3.0, -1.0))
    gas = qm.fluid.gas(g, g=0.9, density=1.2, m=0.8, hbar=1.1)
    psi = smooth(g, 11)
    kx, ky = 2 * g.gx.dk, -g.gy.dk
    u, v = gas.hbar * kx / gas.m, gas.hbar * ky / gas.m
    a = gas.motion(psi)
    b = gas.motion(psi * np.exp(1j * (kx * g.x[:, None] + ky * g.y)))
    mass = gas.m * g.norm(psi)**2
    assert a["mass"] == pytest.approx(mass) and b["mass"] == pytest.approx(mass)
    assert b["px"] == pytest.approx(a["px"] + mass * u) and b["py"] == pytest.approx(a["py"] + mass * v)
    assert b["vx"] == pytest.approx(a["vx"] + u) and b["vy"] == pytest.approx(a["vy"] + v)
    assert b["kinetic"] == pytest.approx(a["kinetic"] + u * a["px"] + v * a["py"] + mass * (u**2 + v**2) / 2)
    assert b["internal"] == pytest.approx(a["internal"], rel=1e-12)
    assert b["bulk"] + b["internal"] == pytest.approx(b["kinetic"])
    assert a["kinetic"] + gas.g / 2 * g.integrate((abs(psi)**2 - gas.density)**2) == pytest.approx(gas.energy(psi))


def test_opposite_impulses_separate_recoil_from_the_cross_term(qm):
    g = qm.Grid2D.periodic((16, 8), (2 * math.pi, 3.0))
    gas = qm.fluid.gas(g, g=0.7, m=1.4, hbar=0.9)
    q = g.gx.dk
    wave = np.exp(1j * q * g.x[:, None]) * np.ones(g.ny)
    psi = (2 * wave + wave.conj()) / math.sqrt(5)
    V = np.cos(g.x[:, None]) + np.sin(g.gy.dk * g.y)
    # The mean density is one. The weights of +ħq and −ħq are 4/5 and 1/5.
    atoms = g.gx.length * g.gy.length
    impulse = atoms * gas.hbar * q
    speed = gas.hbar * q / gas.m
    before = gas.motion(psi)
    energy = gas.energy(psi, V)
    changes = []
    for sign in (1, -1):
        kicked = psi * (wave if sign == 1 else wave.conj())
        after = gas.motion(kicked)
        assert after["px"] - before["px"] == pytest.approx(sign * impulse, rel=1e-12)
        assert after["internal"] == pytest.approx(before["internal"], rel=1e-12)
        delta = gas.energy(kicked, V) - energy
        assert after["kinetic"] - before["kinetic"] == pytest.approx(delta, rel=1e-12)
        changes.append(delta)
    forward, backward = changes
    assert (forward + backward) / 2 == pytest.approx(impulse * speed / 2, rel=1e-12)
    assert (forward - backward) / 2 == pytest.approx(3 * impulse * speed / 5, rel=1e-12)
    assert backward < 0 < forward


def test_an_impulse_beyond_the_nyquist_limit_aliases_the_momentum(qm):
    g = qm.Grid2D.periodic((16, 8), (2 * math.pi, 3.0))
    gas = qm.fluid.gas(g)
    phase = g.gx.dk * g.x[:, None]
    wave = np.exp(7j * phase) * np.ones(g.ny)
    kicked = wave * np.exp(2j * phase)
    np.testing.assert_allclose(kicked, wave.conj(), atol=1e-14, rtol=0)
    assert gas.motion(kicked)["px"] == pytest.approx(-gas.motion(wave)["px"], rel=1e-12)


def test_motion_keeps_small_ripples_and_the_energy_of_the_shortest_wave(qm):
    g = qm.Grid2D.periodic((32, 16), (2 * math.pi, 1.0))
    gas = qm.fluid.gas(g)
    phase = np.exp(1j * g.x[:, None]) * np.ones(g.ny)
    assert gas.motion(phase)["internal"] < 1e-25
    # A tiny second wave has energy well below one rounding unit of the total.
    ripple = gas.motion(phase**7 * (1 + 1e-9 * phase))
    assert math.isclose(ripple["internal"], math.pi * 1e-18, rel_tol=1e-5)
    alternating = (-1.0)**np.arange(g.nx)[:, None] * np.ones(g.ny)
    out = gas.motion(alternating)
    assert out["bulk"] == 0 and out["internal"] == pytest.approx(gas.energy(alternating))
    for bad in (np.zeros(g.shape), np.full(g.shape, np.nan), np.ones((16, 32))):
        with pytest.raises(ValueError):
            gas.motion(bad)


def test_the_parts_add_up_to_the_energy(qm):
    g = qm.Grid2D.periodic((64, 64), (20.0, 20.0))
    gas = qm.fluid.gas(g, g=1.4, density=0.8, m=0.9, hbar=1.1)
    psi = math.sqrt(0.8) * smooth(g, 10, 0.12)
    parts = gas.spectra(psi)
    dk = parts["k"][1]
    assert math.isclose(sum(np.sum(parts[name]) for name in ("vortical", "sound", "pressure", "squeezed")) * dk, gas.energy(psi), rel_tol=1e-8)
    # A flow with a phase alone has no curl, but where the density is uneven √n·v has.
    ripple = np.exp(0.3j * np.cos(2 * math.pi * 3 * g.x / 20.0))[:, None] * np.ones(g.ny) * math.sqrt(0.8)
    parts = gas.spectra(ripple)
    assert np.max(parts["vortical"]) < 1e-12 * np.max(parts["sound"]) and np.argmax(parts["sound"]) == 3


def test_the_parts_at_any_scale(qm):
    """A hill in the density and one in the phase, whose spectra are known: ε = ħ²πs⁴h²k³e^(−k²s²)/m."""
    g = qm.Grid2D.periodic((64, 64), (40.0, 30.0), (3.0, -1.0))
    gas = qm.fluid.gas(g, g=1.4, density=0.8, m=0.9, hbar=1.1)
    s, height, k = 1.7, 0.3, np.array([0.05, 0.4, 1.0, 1.8])
    hill = height * np.exp(-((g.x[:, None] - 3) ** 2 + (g.y + 1) ** 2) / (2 * s * s))
    want = 1.1 ** 2 / 0.9 * math.pi * s ** 4 * height ** 2 * k ** 3 * np.exp(-(k * s) ** 2)
    parts = gas.spectra_at(math.sqrt(0.8) + hill, k)
    np.testing.assert_allclose(parts["pressure"], want, rtol=1e-6)
    assert np.array_equal(parts["k"], k) and np.max(abs(parts["sound"])) < 1e-15 and np.max(abs(parts["vortical"])) < 1e-15
    parts = gas.spectra_at(math.sqrt(0.8) * np.exp(1j * hill), k)
    np.testing.assert_allclose(parts["sound"], 0.8 * want, rtol=1e-6)
    assert np.max(abs(parts["vortical"])) < 1e-7 and np.max(abs(parts["pressure"])) < 1e-15 and np.max(abs(parts["squeezed"])) < 1e-15
    # Over all k they hold the same energy as the rings, and in the units of another gas they are the same.
    psi = math.sqrt(0.8) * np.exp(1j * hill) * (1 + hill * np.cos(g.x[:, None] + 0.3 * g.y))
    fine = np.linspace(0.02, 5, 250)
    parts, rings = gas.spectra_at(psi, fine), gas.spectra(psi)
    for name in ("vortical", "sound", "pressure", "squeezed"):
        assert math.isclose(np.sum(parts[name]) * (fine[1] - fine[0]), np.sum(rings[name]) * rings["k"][1], rel_tol=2e-3, abs_tol=1e-4)
    own = qm.fluid.gas(qm.Grid2D.periodic((64, 64), (40.0 / gas.healing, 30.0 / gas.healing)))
    there = own.spectra_at(psi / math.sqrt(0.8), k * gas.healing)
    np.testing.assert_allclose(there["sound"] * gas.mu * 0.8 * gas.healing ** 3, gas.spectra_at(psi, k)["sound"], rtol=1e-10)
    for wrong in (0.0, [1.0, -1.0], [math.nan], math.inf):
        with pytest.raises(ValueError):
            gas.spectra_at(psi, wrong)


def test_units_only_change_the_units(qm):
    """The same fluid in the units that belong to it, and in others."""
    m, hbar, push, density = 0.6, 1.4, 0.7, 2.5
    n = (32, 16)
    own = qm.fluid.gas(qm.Grid2D.periodic(n, (18.0, 11.0)))
    probe = qm.fluid.gas(qm.Grid2D.periodic(n, 1.0), push, density, m, hbar)
    xi, mu, tau = probe.healing, probe.mu, hbar / probe.mu
    assert math.isclose(xi / tau, probe.speed, rel_tol=1e-14)
    other = qm.fluid.gas(qm.Grid2D.periodic(n, (18.0 * xi, 11.0 * xi)), push, density, m, hbar)
    assert math.isclose(other.longest_step, own.longest_step * tau, rel_tol=1e-12)
    psi, V = smooth(own.grid, 11, 0.5), np.real(smooth(own.grid, 12))
    there, energy = math.sqrt(density) * psi, mu * density * xi * xi
    assert math.isclose(other.energy(there, mu * V), energy * own.energy(psi, V), rel_tol=1e-12)
    a, b = own.spectra(psi), other.spectra(there)
    for name in ("vortical", "sound", "pressure", "squeezed"):
        np.testing.assert_allclose(b[name], a[name] * energy * xi, rtol=1e-11, atol=1e-12)
    a, b = own.flux(psi, [0.7, 1.5], V, V / 3), other.flux(there, [0.7 / xi, 1.5 / xi], mu * V, mu * V / 3)
    np.testing.assert_allclose(b["held"], a["held"] * energy, rtol=1e-11)
    for name in ("up", "pressure", "beams", "loop"):
        np.testing.assert_allclose(b[name], a[name] * energy / tau, rtol=1e-9, atol=1e-10)
    np.testing.assert_allclose(other.settle(there, mu * V, 0.9 * tau), math.sqrt(density) * own.settle(psi, V, 0.9), rtol=1e-11)
    watch, same = own.loop(0.2, 0.3), other.loop(0.2 / tau, 0.3 * tau)
    for w, factor, state in ((watch, 1, psi), (same, density, psi)):
        w.look(factor * abs(state) ** 2)
    np.testing.assert_allclose(same.look(density * V), mu * watch.look(V), rtol=1e-10, atol=1e-12)


def test_sound_swings_at_its_frequency_and_the_loop_lets_it_fade(qm):
    g = qm.Grid2D.periodic((32, 4), (32.0, 4.0))
    gas = qm.fluid.gas(g)
    for wave, rate in ((2, 0.0), (2, 0.05), (2, -0.03), (6, 0.1)):
        k = 2 * math.pi * wave / 32
        ripple = np.cos(k * g.x)[:, None] * np.ones(4)
        psi = np.sqrt(1 + 1e-4 * ripple).astype(complex)
        s, watch = qm.evolve2d.split_step(g, np.zeros(g.shape), 0.05, g=1), gas.loop(lambda k, rate=rate: rate, 0.1)
        watch.look(abs(psi) ** 2)
        w = math.sqrt(gas.frequency(k) ** 2 - rate**2)
        for i in range(1, 101):
            psi = s.step(psi, 2)
            s = s.potential(watch.look(abs(psi) ** 2))
            t, fade = i / 10, math.exp(-rate * i / 10)
            got = 2 * np.mean(ripple * abs(psi) ** 2) / 1e-4
            assert abs(got - fade * (math.cos(w * t) + rate / w * math.sin(w * t))) < 0.05 * max(fade, 1), (wave, rate, t)


def test_the_loop_is_late_by_as_many_looks_as_asked_keeps_its_depth_and_feeds_nothing_it_should_cool(qm):
    g = qm.Grid2D.periodic(16, 12.0)
    gas = qm.fluid.gas(g)
    looks = [abs(smooth(g, seed)) ** 2 for seed in range(6)]
    prompt, late, shallow = gas.loop(0.3, 0.2), gas.loop(0.3, 0.2, delay=2), gas.loop(0.3, 0.2, most=0.1)
    now, then, held = ([w.look(n) for n in looks] for w in (prompt, late, shallow))
    assert not np.any(now[0]) and np.any(now[1])
    for i, V in enumerate(then):
        assert np.array_equal(V, now[i - 2] if i >= 2 else np.zeros(g.shape))
    np.testing.assert_allclose(held[1], np.clip(now[1], -0.1, 0.1), atol=1e-15)
    # Half of the fastest fading is all that a wave gets, and what turns by a quarter or more between two looks gets nothing.
    greedy, half = gas.loop(1e6, 0.5), gas.loop(lambda k: gas.fastest_fading(k, 0.5) / 2, 0.5)
    for w in (greedy, half):
        w.look(looks[0])
    np.testing.assert_allclose(greedy.look(looks[1]), half.look(looks[1]), atol=1e-11)
    assert gas.fastest_fading(2.2, 0.5) == 0 and math.isclose(gas.fastest_fading(0.0, 0.5), 2.0)
    assert math.isclose(gas.fastest_fading(1e-5, 0.5), 2.0, rel_tol=1e-6)


def test_the_longest_step_is_where_a_fluid_at_rest_begins_to_boil(qm):
    g = qm.Grid2D.periodic((16, 32), (16.0, 40.0))
    gas = qm.fluid.gas(g, g=0.8, density=1.5, m=0.9, hbar=1.1)
    r = np.random.default_rng(2)
    rest = np.sqrt(1.5) * (1 + 1e-4 * r.normal(size=g.shape)).astype(complex)
    noise = [np.max(abs(abs(qm.evolve2d.split_step(g, np.zeros(g.shape), share * gas.longest_step, m=0.9, hbar=1.1, g=0.8).step(rest, 600)) ** 2 - 1.5))
             for share in (0.97, 1.05)]
    assert noise[0] < 0.01 and noise[1] > 0.1, noise


def test_vortices_come_in_pairs_on_a_closed_sheet(qm):
    g = qm.Grid2D.periodic((32, 64), (9.0, 13.0), (0.4, -2.0))
    gas = qm.fluid.gas(g)
    for seed in range(5):
        found = gas.vortices(smooth(g, seed, 2.0, 3) - 1)
        assert found and sum(v["sign"] for v in found) == 0
        assert all(g.x[0] <= v["x"] <= g.x[-1] + g.dx and g.y[0] <= v["y"] <= g.y[-1] + g.dy for v in found)
        left = (np.arange(32)[:, None] < 16) * np.ones(64)
        assert [v for v in found if v["x"] <= g.x[15]] == gas.vortices(smooth(g, seed, 2.0, 3) - 1, left)


def test_worldlines_distinguish_a_pair_returning_from_a_pair_that_stayed(qm):
    # x² − t² + 0.4 + i y vanishes at two points, then nowhere, then at two points again.
    phases = [np.angle(x*x - t*t + .4 + 1j*y) for t in (-1, 0, 1) for y in (-.5, .5) for x in (-1, 0, 1)]
    trace = qm.fluid.worldlines
    assert trace(phases, (3, 2, 3)) == dict(ambiguous=[], masked=[], paths=[
        [[1.5, .5, 0], [1, .5, .5], [.5, .5, 0]],
        [[.5, .5, 2], [1, .5, 1.5], [1.5, .5, 2]],
    ])
    # Removing the middle frame leaves two apparently persistent vortices of opposite signs.
    assert trace(phases[:6] + phases[-6:], (3, 2, 2))["paths"] == [
        [[.5, .5, 1], [.5, .5, 0]], [[1.5, .5, 0], [1.5, .5, 1]],
    ]
    circle = [np.angle(x*x + t*t - .4 + 1j*y) for t in (-1, 0, 1) for y in (-.5, .5) for x in (-1, 0, 1)]
    assert trace(circle, (3, 2, 3))["paths"] == [[[.5, .5, 1], [1, .5, .5], [1.5, .5, 1], [1, .5, 1.5], [.5, .5, 1]]]
    assert trace(circle[:6] + circle[-6:], (3, 2, 2))["paths"] == []


def test_worldlines_follow_the_zeros_of_an_exact_free_schrodinger_wave(qm):
    # In units m = ħ = 1, the two standing waves have energy k²/2. A boost by k
    # translates both by kt and adds another k²/2 to their common phase rate.
    n, length, frames = 32, 8, 13
    dx, k = length/n, 2*np.pi/length
    y, x = np.mgrid[:n, :n]*dx
    t = np.arange(frames)[:, None, None]*dx/(2*k)
    psi = np.exp(1j*(k*x - k*k*t)) * (np.sin(k*(x + 1.25*dx - k*t)) + 1j*np.sin(k*(y - .25*dx)))
    result = qm.fluid.worldlines(np.angle(psi).ravel(), (n, n, frames), periodic=True)
    assert result["ambiguous"] == result["masked"] == []
    assert len(result["paths"]) == 4
    # The two sine zeros on each axis yield four paths. On each plane the
    # containing square is known, including when x crosses the periodic seam.
    crossings = set()
    for path in result["paths"]:
        sign = np.sign(path[-1][2] - path[0][2])
        points = [(x, y, t) for x, y, t in path if float(t).is_integer()]
        assert len(points) == frames
        crossings.update((x, y, t, sign) for x, y, t in points)
    assert crossings == {
        (math.floor((-1.25 + i*n/2 + t/2) % n) + .5, j*n/2 + .5, t, (-1)**(i+j))
        for i in range(2) for j in range(2) for t in range(frames)
    }


def test_worldlines_cross_a_periodic_seam_without_splitting_or_wrapping_time(qm):
    x = np.arange(8)
    psi = [np.sin(2*np.pi*(x-s)/8) + 1j*np.sin(2*np.pi*(x[:, None]-.5)/8) for s in (-.5, .5, 1.5)]
    result = qm.fluid.worldlines(np.angle(psi).ravel(), [8, 8, 3], periodic=True)
    assert result["ambiguous"] == result["masked"] == []
    paths = result["paths"]
    assert len(paths) == 4 and all(len(path) == 5 for path in paths)
    assert paths[0] == [[7.5, .5, 0], [0, .5, .5], [.5, .5, 1], [1, .5, 1.5], [1.5, .5, 2]]
    assert [p[-1][2]-p[0][2] for p in paths] == [2, 2, -2, -2]


def test_worldlines_stop_at_masks_half_turns_and_multiple_crossings(qm):
    trace = qm.fluid.worldlines
    plane = [0, 1.4, -1.4, 3]
    result = trace(plane*2 + [np.nan, math.pi, 0, 0] + plane*2, (2, 2, 5))
    assert result == dict(ambiguous=[], masked=[[0, 0, 1], [0, 0, 2]], paths=[
        [[.5, .5, 0], [.5, .5, 1]], [[.5, .5, 3], [.5, .5, 4]],
    ])
    # Three entrances and three exits, with no half turn anywhere on the cube.
    six = np.array([0, 0, 1, -2, -2, 2, 1, -1]) * (2*math.pi/5)
    for phases in ([0]*7 + [math.pi - 5e-13], plane + [-v for v in plane], six):
        assert trace(phases, (2, 2, 2)) == dict(paths=[], masked=[], ambiguous=[[0, 0, 0]])
    assert trace([0]*7 + [math.pi - 2e-12], (2, 2, 2))["ambiguous"] == []
    for bad in (math.inf, -3.15, None, 1j, "1"):
        with pytest.raises(ValueError):
            trace([0]*7 + [bad], (2, 2, 2))
    for shape in (None, (2, 2), (4, 2, 1), (3, 2, 2), (2., 2, 2)):
        with pytest.raises(ValueError):
            trace(plane*2, shape)
    for periodic in (True, 1):
        with pytest.raises(ValueError):
            trace(plane*2, (2, 2, 2), periodic)


def test_link_follows_zeros_of_a_translated_periodic_wave(qm):
    g = qm.Grid2D.periodic((32, 32), (8, 16))
    gas = qm.fluid.gas(g)
    # Four simple zeros. A shift by one grid point each way takes one through a corner.
    wave = np.sin(2 * np.pi * (g.x[:, None] + 0.125) / 8) + 1j * np.sin(2 * np.pi * (g.y[None, :] - 0.25) / 16)
    first = gas.vortices(wave)
    second = gas.vortices(np.roll(wave, (1, -1), axis=(0, 1)))
    assert len(first) == len(second) == 4
    assert len(qm.fluid.link(first, second, 0.6)["links"]) == 1
    linked = qm.fluid.link(first, second, 0.6, period=(8, 16))
    assert linked["before"] == linked["after"] == [1] * 4
    assert [e["i"] for e in linked["links"]] == list(range(4))
    assert sorted(e["j"] for e in linked["links"]) == list(range(4))
    for e in linked["links"]:
        assert first[e["i"]]["sign"] == second[e["j"]]["sign"]
        assert (e["dx"], e["dy"]) == pytest.approx((0.25, -0.5))


def test_link_accumulates_a_path_across_many_periods_and_reorderings(qm):
    # A translating pair, with the order of the detections reversed at each step.
    def picture(k):
        return [dict(x=(k * 0.75) % 5, y=3 + sign, sign=sign) for sign in ((1, -1) if k % 2 == 0 else (-1, 1))]

    i, x = 0, 0
    for k in range(20):
        links = qm.fluid.link(picture(k), picture(k + 1), 1, (5, 6))["links"]
        e = next(e for e in links if e["i"] == i)
        i, x = e["j"], x + e["dx"]
        assert picture(k + 1)[i]["sign"] == 1 and x == (k + 1) * 0.75 and e["dy"] == 0


def test_link_stops_at_ambiguous_and_missing_detections(qm):
    link = qm.fluid.link
    a = dict(x=0, y=0, sign=1)
    b, c = dict(a, x=1), dict(a, x=1.25)
    # Competing candidates can be at different distances. Even the nearer one is uncertain.
    assert link([a, c], [b], 1) == dict(links=[], before=[1, 1], after=[2])
    assert link([b], [c, a], 1) == dict(links=[], before=[2], after=[1, 1])
    assert link([a], [dict(a, sign=-1), c], 1) == dict(links=[], before=[0], after=[0, 0])
    assert link([], [a], 1) == dict(links=[], before=[], after=[0])
    assert link([a], [], 1) == dict(links=[], before=[0], after=[])
    assert link([], [], 1) == dict(links=[], before=[], after=[])
    assert link([a], [b], 1)["links"] == [dict(i=0, j=0, dx=1, dy=0)]
    assert link([dict(a, x=20)], [b], 1, (10, 3))["links"] == link([a], [b], 1)["links"]


def test_next_gap_spends_the_same_budget_at_different_times(qm):
    for a, b, expected in [(True, False, [0, 2, 3, 4]), (False, True, [0, 1, 3, 4]), (False, False, [0, 1, 2, 4])]:
        state = dict(short=2, long=1)
        times = [0]
        for preference in [a, b, False]:
            state = qm.fluid.next_gap(**state, prefer_long=preference)
            times.append(times[-1] + state.pop("gap"))
        assert times == expected
        assert qm.fluid.next_gap(**state, prefer_long=True) == dict(gap=0, short=0, long=0)
    assert qm.fluid.next_gap(2**32 - 1, np.uint32(1), np.bool_(False)) == dict(gap=1, short=2**32 - 2, long=1)
    for bad in [-1, 0.5, True, 2**32, "1"]:
        with pytest.raises(ValueError):
            qm.fluid.next_gap(1, bad, True)
        with pytest.raises(ValueError):
            qm.fluid.next_gap(bad, 0, False)
    with pytest.raises(ValueError):
        qm.fluid.next_gap(1, 1, 1)


def test_extra_picture_can_lose_a_link_when_measurement_error_allows_a_tie(qm):
    # Two stationary cores at 1 and 5, each localised to within one unit.
    frames = [[dict(x=x, y=0, sign=1) for x in xs] for xs in [(0, 6), (2, 4), (0, 4)]]

    def follow(rule, short, long):
        i = t = 0
        while short or long:
            step = qm.fluid.next_gap(short, long, True)
            u = t + step["gap"]
            partner = {e["i"]: e["j"] for e in rule(frames[t], frames[u], 2)["links"]}
            if i not in partner:
                return None
            i, t = partner[i], u
            short, long = step["short"], step["long"]
        return i

    for rule in [qm.fluid.link, qm.fluid.nearest]:
        assert follow(rule, 0, 1) == 0
        assert follow(rule, 2, 0) is None


def test_nearest_rejects_ties_on_either_end_and_keeps_all_counts(qm):
    nearest = qm.fluid.nearest
    a = dict(x=0, y=0, sign=1)
    b, c = dict(a, x=1), dict(a, x=-1)
    assert nearest([a], [b, c], 1) == dict(links=[], before=[2], after=[1, 1])
    assert nearest([a, a], [b], 1) == dict(links=[], before=[1, 1], after=[2])
    # A later, closer row can break an earlier tie. A later tie can also erase a winner.
    p = dict(a, x=0.25)
    assert nearest([b, c, p], [a], 1) == dict(links=[dict(i=2, j=0, dx=-0.25, dy=0)], before=[1]*3, after=[3])
    assert nearest([b, p, p], [a], 1)["links"] == []
    # The first row ties but still blocks a more distant row in the first column.
    assert nearest([a, dict(a, x=2.5)], [b, c], 1.5)["links"] == []
    assert nearest([a], [dict(a, sign=-1), b], 1)["links"] == [dict(i=0, j=1, dx=1, dy=0)]
    assert nearest([], [b], 1) == dict(links=[], before=[], after=[0])
    assert nearest([b], [], 1) == dict(links=[], before=[0], after=[])


def test_sampling_a_separated_noisy_cohort_preserves_identities(qm):
    # Three persistent labels. True spacing 8, speed 1, localisation error at
    # most 1/4, largest gap 3. Thus every allowed search radius is below 4.
    def frame(t):
        points = [dict(x=(23 + 8*i + t + (-1)**(i+t)/4) % 24, y=0, sign=1) for i in range(3)]
        return points[t % 3:] + points[:t % 3]

    for match in [qm.fluid.link, qm.fluid.nearest]:
        for schedule in [range(13), (0, 3, 6, 9, 12), (0, 1, 4, 6, 9, 10, 12)]:
            ids = list(range(3))
            for t, u in zip(schedule, schedule[1:]):
                r = match(frame(t), frame(u), u - t + 0.5, (24, 12))
                assert r["before"] == r["after"] == [1]*3
                ids = [r["links"][k]["j"] for k in ids]
                assert ids == [(i-u) % 3 for i in range(3)]


def test_nearest_can_swap_tracks_and_cannot_certify_survival(qm):
    # Two positive cores rotate half a turn in four steps. Sparse pictures
    # have identical sets of positions, with the physical labels exchanged.
    path = [(4, 0), (3, 3), (0, 4), (-3, 3), (-4, 0)]
    frames = [[dict(x=x*s, y=y*s, sign=1) for s in (1, -1)] for x, y in path]
    for a, b in zip(frames, frames[1:]):
        assert [(e["i"], e["j"]) for e in qm.fluid.nearest(a, b, 3.5)["links"]] == [(0, 0), (1, 1)]
    direct = qm.fluid.nearest(frames[0], frames[-1], 14)
    assert [(e["i"], e["j"]) for e in direct["links"]] == [(0, 1), (1, 0)]
    assert qm.fluid.link(frames[0], frames[-1], 14)["links"] == []
    # A missing intermediate frame breaks both chains, even at zero endpoint distance.
    assert qm.fluid.nearest(frames[0], [], 3.5)["links"] == []


@pytest.mark.parametrize("method", ["link", "nearest"])
def test_link_refuses_invalid_signs_positions_and_half_turns(qm, method):
    link = getattr(qm.fluid, method)
    for bad in [dict(x=1, y=2, sign=0), dict(x=np.nan, y=2, sign=1), dict(x=1, y=np.inf, sign=-1)]:
        with pytest.raises(ValueError):
            link([bad], [], 1)
        with pytest.raises(ValueError):
            link([], [bad], 1)
    for reach, period in [(0, None), (-1, None), (np.inf, None), (np.nan, None), (1, (2, 4)), (1, (4, -3)), (1, (4, np.inf)), (1, (4,))]:
        with pytest.raises(ValueError):
            link([], [], reach, period)


def test_vortices_put_in_a_box_are_found_there_and_flow_along_its_walls(qm):
    g = qm.Grid2D.periodic(64, 64.0, (3.0, -5.0))
    gas = qm.fluid.gas(g, g=2.0, density=0.5)                                                    # lengths and energies as in the fluid's own units
    V = qm.fluid.box(g, 48.0, 5.0)
    assert math.isclose(V[32, 32], 0, abs_tol=1e-12) and math.isclose(V[0, 32], 5, rel_tol=1e-6) and math.isclose(V[8, 32], 2.5)
    psi = gas.settle(np.sqrt(np.maximum(0.5 * (1 - V), 0)), V, 12.0)
    want = [{"x": -7.3, "y": 6.2, "sign": 1}, {"x": 12.4, "y": -14.6, "sign": -1}, {"x": 18.0, "y": 9.1, "sign": -1}]
    start = gas.imprint(psi, want, 48.0)
    inside = V < 0.02
    found = sorted(gas.vortices(start, inside), key=lambda v: v["x"])
    assert [v["sign"] for v in found] == [1, -1, -1]
    assert all(math.hypot(v["x"] - w["x"], v["y"] - w["y"]) < 0.1 for v, w in zip(found, want))
    # Across a wall there is no flow: next to the left one the current runs along it.
    flow = [np.imag(np.conj(start) * (np.roll(start, -1, axis) - np.roll(start, 1, axis)))[9, 12:-12] for axis in (0, 1)]
    assert np.sum(flow[0] ** 2) < 0.05 * np.sum(flow[1] ** 2)
    calm = gas.settle(start, V, 3.0)
    assert gas.energy(calm, V) < gas.energy(start, V) and len(gas.vortices(calm, inside)) == 3
    assert qm.fluid.likeness(want) == pytest.approx(2 / 3) and qm.fluid.likeness(want[:1]) == 0.5


def test_who_feeds_the_large_scales_adds_up_to_how_fast_they_gain(qm):
    g = qm.Grid2D.periodic(64, 40.0)
    gas = qm.fluid.gas(g, g=0.9, density=1.2, m=0.8, hbar=1.1)
    psi, V, U = math.sqrt(1.2) * smooth(g, 21, 0.15), 0.2 * np.real(smooth(g, 22)), 0.1 * np.real(smooth(g, 23))
    scales, dt = [0.2, 0.4, 0.8], 0.004
    given = gas.flux(psi, scales, V, U)
    ends = [gas.flux(qm.evolve2d.split_step(g, V + U, way * dt, m=0.8, hbar=1.1, g=0.9).step(psi), scales)["held"] for way in (-1, 1)]
    np.testing.assert_allclose(sum(given[name] for name in ("up", "pressure", "beams", "loop")), (ends[1] - ends[0]) / (2 * dt), rtol=2e-3)
    alone = gas.flux(psi, scales)
    assert not np.any(alone["beams"]) and not np.any(alone["loop"]) and np.allclose(alone["up"], given["up"])


def test_squeezed_flat_and_bad_input(qm):
    # 60 rubidium atoms in a square micrometre, squeezed by 4 kHz, with lengths in µm, times in ms and masses in u.
    u = qm.units.LAB_ATOM
    f = qm.fluid.flat(5.313e-3, 2 * math.pi * 4, 86.909, u.hbar)
    gas = qm.fluid.gas(qm.Grid2D.periodic(16, 4.0), f["g"], 60.0, 86.909, u.hbar)
    assert abs(gas.healing - 0.327) < 1e-3 and abs(gas.speed - 2.237) < 0.01 and abs(f["strength"] - 0.156) < 1e-3
    g = qm.Grid2D.periodic(16, 8.0)
    gas, one = qm.fluid.gas(g), np.ones(g.shape, complex)
    vortex = {"x": 0.3, "y": 0.2, "sign": 1}
    for call in (lambda: qm.fluid.gas(g, g=0.0), lambda: qm.fluid.gas(g, density=-1.0), lambda: qm.fluid.gas(qm.Grid2D.periodic((12, 16), 8.0)), lambda: qm.fluid.gas(qm.Grid.periodic(16, 8.0)),
                 lambda: qm.fluid.box(g, 0.0, 5.0), lambda: qm.fluid.flat(0.1, 0.0), lambda: gas.energy(np.ones((8, 32))), lambda: gas.energy(one, np.ones(256)),
                 lambda: gas.spectra(one, np.ones((4, 4))), lambda: gas.vortices(np.ones((4, 4))), lambda: gas.flux(one, [0.0]), lambda: gas.flux(one, [1.0], np.ones(3)),
                 lambda: gas.loop(0.1, 0.0), lambda: gas.loop(0.1, 0.1, most=0.0), lambda: gas.loop(0.1, 0.1, delay=1.5), lambda: gas.loop(0.1, 0.1, delay=-1), lambda: gas.loop(math.nan, 0.1),
                 lambda: gas.loop(0.1, 0.1).look(np.ones((4, 4))), lambda: gas.imprint(one, [vortex], 0.0), lambda: gas.imprint(one, [{**vortex, "x": 4.0}], 6.0),
                 lambda: gas.imprint(one, [{**vortex, "sign": 2}], 6.0), lambda: gas.settle(one, one.real, 0.0), lambda: gas.settle(one, np.ones(3), 1.0), lambda: gas.fastest_fading(1.0, 0.0),
                 lambda: qm.evolve2d.split_step(g, one.real, 0.1, g=math.inf), lambda: qm.evolve2d.split_step(g, one.real, 0.1).potential(np.ones(3))):
        with pytest.raises(ValueError):
            call()
