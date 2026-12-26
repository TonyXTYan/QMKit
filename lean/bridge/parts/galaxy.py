"""Holds `demos/parts/galaxy.js` against Galaxy. See `../compare.py`."""
import numpy as np

import galaxy_model as M


def cases(case, rng, qmkit, modules, wave, split):
    x = np.array([*10**rng.uniform(-2, 2.5, 12), 1.])
    case("galaxy: the usual halo's mass", M.cusp(x), None, ["cusp", dict(x=x.tolist())], 1e-9)                             # cusp_mass
    u = np.array([*10**rng.uniform(-.7, 1.5, 10), .5])
    want = np.array([M.lump(q) for q in u])
    s = np.linspace(0, u[-1], 20001)
    assert np.isclose(np.trapezoid(s**2 / (1 + s**2)**8, s), want[-1], rtol=1e-7)
    case("galaxy: a wave's core", want, None, ["lump", dict(u=u.tolist())], 1e-9)                                           # lump_mass
    f = rng.uniform(0, 8, 8)
    assert np.all(1 - f**2 / 2 <= M.fading(f)) and np.all(M.fading(f) <= 1)                                                  # fading_near, fading_le
    case("galaxy: what fades", M.fading(f), None, ["fading", dict(x=f.tolist())])

    for _ in range(4):                                                                                                       # shell_out, shell_in, mean_yukawa, faded_le
        r, m = rng.uniform(3, 20), 10**rng.uniform(-2, 0)
        shells = [(10**rng.uniform(8, 10), r * q) for q in (rng.uniform(.2, .9), rng.uniform(.2, .9), rng.uniform(1.1, 3))]
        got, h, newton = M.faded(r, m, shells), 1e-4 * r, M.GN * sum(w for w, q in shells if q < r) / r
        pull = sum(-M.GN * w * (M.mean(r + h, q, m) - M.mean(r - h, q, m)) / (2 * h) * r for w, q in shells)
        assert abs(pull - got) < 1e-4 * M.GN * sum(w for w, _ in shells) / r and got <= newton
        size, core = 10**rng.uniform(9, 11), rng.uniform(1, 10)                                                              # a halo's mass in many thin shells, up to 300
        r, m = rng.uniform(3, 60), 10**rng.uniform(-3, -1)                                                                   # what the lab lets one choose
        at = np.geomspace(1e-3 * r, 300, 40001)
        whole = np.diff(size * M.cusp(at / core)), np.sqrt(at[1:] * at[:-1])
        x, inner = m * r, whole[1] < r
        i, o = whole[0][inner] @ (np.sinh(m * whole[1][inner]) / (m * whole[1][inner])), whole[0][~inner] @ (np.exp(-m * whole[1][~inner]) / (m * whole[1][~inner]))
        want = M.GN / r * (M.fading(x) * (i + size * M.cusp(1e-3 * r / core)) - (x * np.cosh(x) - np.sinh(x)) * o)
        case("galaxy: a graviton with a mass", [want], None, ["faded", dict(size=size, core=core, r=r, reach=1 / m)], 2e-3)  # the lab takes 120 shells within the orbit and 120 beyond

    for _ in range(3):                                                                                                       # boost_eq, scalar_speed
        inside, total, a = rng.uniform(1, 5), rng.uniform(5, 9), rng.uniform(0, 1)
        case("galaxy: a scalar's pull", [M.boost(a, inside, total), 1.], None, ["boost", dict(inside=inside, total=total, a=a)])
    y = np.array([*rng.uniform(.3, 30, 8), 80.])
    assert np.all(M.rolled(y) >= 1) and np.all(M.rolled(y[y >= 1]) <= 1 + (4 + 6 * y[y >= 1]) * np.exp(-y[y >= 1]) + 1e-15)     # rolled_near
    waves = 1 + sum(2 * np.exp(-k * y[0]) * (1 + k * y[0]) for k in range(1, 400))                                           # tower, wave by wave
    assert np.isclose(waves, M.rolled(y[0]))
    case("galaxy: a rolled-up dimension", M.rolled(y), None, ["rolled", dict(x=y.tolist())])
    g, a0 = 10**rng.uniform(-3, 3, 10), 1.2
    v = M.mond(g, a0)
    assert np.all(v >= g) and np.all(v >= np.sqrt(g * a0)) and np.all(v <= g + np.sqrt(g * a0))                              # mond_ge, mond_le
    case("galaxy: MOND", v, None, ["mond", dict(g=g.tolist(), a0=a0)], 1e-9)
