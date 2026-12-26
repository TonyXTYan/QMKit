"""Holds the code against Cooling: `cooling` in every track, and the cooling arcade's own `parts/mot.js`. See `../compare.py`."""
import math

import cooling_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for i in range(16):
        d, s, gradient, moment, g, k, hb = rng.uniform(-6, -.2), rng.uniform(.02, 6), rng.uniform(-1, 1), *rng.uniform(.4, 2, 4)
        waist = math.inf if i % 4 == 0 else rng.uniform(1, 6); x, v = rng.uniform(-3, 3, 3) * (i % 5 > 0), rng.uniform(-5, 5, 3)
        T = M.Setting(d, s, gradient, 2 / waist**2, moment, g, k, hb)
        want = [*T.rates(x, v), *T.force(x, v), T.damping, T.stiffness, T.kT, *T.best]

        def run(qm):
            t, best = qm.cooling.trap(d, s, gradient, waist, moment, g, k, hb), qm.cooling.coldest(s, g, hb)
            return [*t.rates(x, v), *t.force(x, v), t.damping, t.stiffness, t.kT, best["detuning"], best["kT"]]

        setting = dict(detuning=d, saturation=s, gradient=gradient, moment=moment, gamma=g, k=k, hbar=hb) | ({} if waist == math.inf else dict(waist=waist))
        case("cooling", want, run, ["cooling", dict(setting=setting, position=x.tolist(), velocity=v.tolist())])

    for i in range(12):                                                               # the arcade works in linewidths, and leaves out parts of the light below 1e-5 of a beam
        d, s, waist, doppler, zeeman = rng.uniform(-6, -.2), rng.uniform(.05, 6), rng.uniform(6, 14), rng.uniform(.05, .6), rng.uniform(.1, 2)
        near = i % 3 == 0; x, v = (rng.uniform(-1, 1, (2, 3)) * (.01 if near else 5))
        T = M.Setting(d, s, zeeman, 2 / waist**2, 1, 1, doppler, 1)
        case("the arcade's atoms", [*T.rates(x, v), T.kT / .5], None,
             ["mot", dict(detuning=d, power=s, waist=waist, doppler=doppler, zeeman=zeeman, x=x.tolist(), v=v.tolist())], 2e-4)
