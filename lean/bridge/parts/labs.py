"""Holds the code against Clouds, ClockSchemes, SlitExist, BallPairs and CollapseSums. See `../compare.py`."""
import numpy as np

import labs_model as M


def cases(case, rng, qmkit, modules, wave, split):
    C, PLANCK, U = 299792458, 6.62607015e-34, 1.6605390689e-27
    for _ in range(4):
        squeeze, trap, t0, x = rng.uniform(.1, 1.2), rng.uniform(1, 30), rng.uniform(0, 3), rng.uniform(0, 3)
        slow = PLANCK * 1121015393207859 / (26.9815 * U * C**2) / 2 * 2 * np.pi * trap * 1e6            # slower, ion_angle: radians a second of one cloud against the other
        case("squeezed ion", [M.cloudsMeet(squeeze, t0, t0 + x)], None, ["ionCloud", dict(squeeze=squeeze, trap=trap, t=x / slow)], 1e-9)      # clouds_overlap

    for open_ in ("both", "both", "upper"):
        s = dict(open=open_, separation=rng.uniform(3, 9), width=rng.uniform(1, 2.4), wave=rng.uniform(.6, 1.5), distance=rng.uniform(10, 30))
        c = np.array({"both": [-1, 1], "upper": [1]}[open_]) * s["separation"] / 2; sigma = s["width"] / 4
        end, at, t = s["distance"] * s["wave"] / (2 * np.pi), rng.uniform(-9, 9, 6), rng.uniform(.05, 1)
        case(f"pilot wave's velocity, {open_}", [M.codeVelocity(sigma, c, y, t * end, rng.uniform(0, 5)) for y in at], None,   # velocity_code: any `near` gives the same
             ["slitVelocity", {"set": s, "at": at.tolist(), "t": t}], 1e-8)
        start = c[rng.integers(0, len(c), 4)] + rng.normal(size=4) * sigma
        ends = M.placeOf(sigma, c, end, [M.shareBelow(sigma, c, y) for y in start])                          # end_of_path: by its share, and by following it
        case(f"pilot wave's end, {open_}", [*ends, *ends], None, ["slitEnds", {"set": s, "from": start.tolist()}], 1e-5)

    for _ in range(4):
        p = dict(fibre=10**rng.uniform(3, 7), rise=rng.uniform(1, 1000), pulse=rng.uniform(2, 50)); w, part = p["pulse"] * 1e-15, rng.uniform(.1, 1)
        late = 9.81 * p["rise"] / C**2 * (1000 * p["fibre"] / C) * part
        case("photon", [M.latePulse(w, 375e12, late), late / w], None, ["photon", dict(p, part=part)], 1e-9)                                            # late_pulse
        f = dict(tick="strontium", gap=10**rng.uniform(-3, 0), start=rng.uniform(0, 2)); t = rng.uniform(f["start"], 2)
        fall = (9.81, C, f["gap"], rng.uniform(5, 10), 1.)
        want = [429228004229873 * M.side(*fall, f["start"], t), 429228004229873 * (M.side(*fall, f["start"], 2) + M.closing(*fall, 2, rng.uniform(.1, 3)))]
        case("falling clock", want, None, ["falling", dict(f, t=t)], 1e-9)                                                                              # falling_lead, falling_total
    for route in ("one", "both"):
        kick, leg = int(rng.integers(100, 1500)), rng.uniform(.1, .5)
        v = kick * PLANCK * 1.5e7 / (2 * np.pi) / (86.9089 * U)
        ts = [*(rng.uniform(0, 4, 5) * leg), 2 * leg]
        case(f"twins, {route}", [429228004229873 * M.twinLead(route == "one", C, v, leg, t) for t in ts], None, ["twin", dict(route=route, kick=kick, leg=leg, t=ts)], 1e-9)   # twin_lead

    for a in (.02, .4, 1.7, 6., 5e-5):
        d = np.array([.003, .05, .29, .31, 1.3, 4., 12.])
        case(f"ball's share, a={a}", [M.ballShare(a, q) for q in d], None, ["collapse", dict(apart=d.tolist(), radius=a, rc=1)], 1e-9 if a > 1e-4 else 3 * a * a)   # ball_share, share_close, share_point
    xs = [*rng.uniform(0, 6, 8), 1e-3, 5.99]
    case("error function", [M.erfCode(x)[0] for x in xs] + [1.], None, ["erf", dict(x=xs + [6.5])])                                                  # erf_sum, erf_far
