"""Holds js/crystals.js and demos/parts/spdc.js against Crystals. See `../compare.py`."""
import numpy as np

import crystals_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for n in range(6):                                                             # one_axis, extra_root, straight_index, extra_fall: BBO with the indices that the module has
        l, th, side = rng.uniform(.3, 1.6), rng.uniform(.1, 1.5), rng.uniform(-1.2, 1.2, 2)
        k0 = 2 * np.pi / l
        def want(got, l=l, th=th, side=side, k0=k0):
            no, ne = got
            z = M.extra(1 / no**2, 1 / ne**2, th, k0, *side)
            a = np.array([np.sin(th), 0, np.cos(th)]); b = np.array([np.cos(th), 0, -np.sin(th)]); K = np.array([*side, z])
            assert abs(np.linalg.det(M.waves(no**2, no**2, ne**2, 1, np.array([K @ b, K[1], K @ a]) / k0))) < 1e-9
            return z
        no, ne = bbo(l)
        case(f"crystals: one optic axis {n}", [no, ne, want((no, ne)), k0 / np.sqrt(M.lead(1 / no**2, 1 / ne**2, th)), np.sqrt((no * k0)**2 - side @ side), M.extra_fall(1 / no**2, 1 / ne**2, th, k0, *side)], None,
             ["oneAxis", dict(l=float(l), angle=float(th), side=side.tolist())], 1e-12)
    for n in range(6):                                                             # three_indices, fresnel_root, fresnel_straight, third_fall: KTP at 25 °C
        l, side = rng.uniform(.5, 1.6), rng.uniform(-1, 1, 2); k0 = 2 * np.pi / l
        a, b, c = ktp(l)
        z = [M.third(a, b, c, k0, way, *side) for way in (1, -1)]
        assert all(abs(np.linalg.det(M.waves(a, b, c, 1, np.array([v, side[1], side[0]]) / k0))) < 1e-9 for v in z)
        case(f"crystals: three indices {n}", [*z, np.sqrt(c) * k0, np.sqrt(b) * k0, *(M.third_fall(a, b, c, k0, way, *side) for way in (1, -1))], None, ["three", dict(l=float(l), side=side.tolist())], 1e-9)
    x = np.concatenate([rng.uniform(-20, 20, 30), [1e-5, 1e-3]])                   # slices, gauss_slices
    case("crystals: slices", np.concatenate([np.sin(x) / x, np.exp(-x * x / 6)]), None, ["slices", dict(x=x.tolist())])
    for n in range(4):                                                             # purity_most, purity_product
        f = rng.normal(size=(12, 12)) + (np.outer(rng.normal(size=12), rng.normal(size=12)) * 8 if n % 2 else 0)
        assert 0 < M.pure(f) <= 1 and np.isclose(M.pure(np.outer(f[0], f[1])), 1)
        case(f"crystals: purity {n}", [M.pure(f), M.pure(f)], None, ["pure", dict(n=12, f=(f / np.linalg.norm(f)).ravel().tolist())], 1e-9)
    a, b, V = rng.uniform(0, np.pi, (3, 30))                                       # both_pass, bell_most, bell_reached
    V = V / np.pi
    case("crystals: polarisers", [*M.both_pass(a, b, V), *(2 * np.sqrt(1 + V**2))], None, ["polarisers", dict(a=a.tolist(), b=b.tolist(), V=V.tolist())])
    g = rng.uniform(.1, 2.5, 6)                                                    # doubled: a share of tanh² at a strength of g, which goes as the root of the intensity
    case("crystals: doubling", np.tanh(g)**2, None, ["doubling", dict(g=g.tolist())], 1e-5)


def bbo(l):                                                                        # Tamošauskas and others
    s = l * l
    return (np.sqrt(1 + .90291 * s / (s - .003926) + .83155 * s / (s - .018786) + .76536 * s / (s - 60.01)),
            np.sqrt(1 + 1.151075 * s / (s - .007142) + .21803 * s / (s - .02259) + .656 * s / (s - 263)))


def ktp(l):                                                                        # Kato and Takaoka, squared
    s = l * l
    return (3.291 + .0414 / (s - .03978) + 9.35522 / (s - 31.45571), 3.45018 + .04341 / (s - .04597) + 16.98825 / (s - 39.43799), 4.59423 + .06206 / (s - .04763) + 110.80672 / (s - 86.12171))
