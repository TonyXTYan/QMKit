"""Holds demos/parts/universe-dark.js and clumping.js against PlanckLine, DarkMatter and Clumping. See `../compare.py`."""
import numpy as np

import cosmos_model as M


def cases(case, rng, qmkit, modules, wave, split):
    least = {2: 11200, 3: 8500, 4: 7100, 5: 6400, 6: 5900}
    for n, d in least.items():                                                                                  # size_right, ball_volume, strength_split, own_scale
        logs = [float(v) for v in np.log10(d) + rng.uniform(-1, 1, 3)]
        case(f"{n} extra dimensions", [np.log10(M.size(n, d)), *(np.log10(M.strength(n, d, 10**l)) for l in logs), np.log10(M.own_scale(n, d))], None, ["extra", dict(n=n, logs=logs)])
    logs = [float(v) for v in rng.uniform(2, 20, 3)]                                                            # einstein_line, scalar_line, cutoff
    lines = [np.log10(M.strength(0, 1, 10**l)) for l in logs]
    case("the line of gravity", [*lines, 1 + 1 / (2 * 140000 + 3), (1.92e-32**2 * M.REDUCED) ** (1 / 3) * 1e15], None, ["line", dict(logs=logs)])
    for n in (1, 2, 3):                                                                                         # neutral_iff, neutral_z
        sixths = [y for y in range(-9, 10) if (n, y) != (2, -3)]                                               # that one is our own leptons, which the lab knows
        case(f"dark or not, {n} states", [["no", "hardly", "could"].index(M.grade(n, y)) for y in sixths], None, ["grades", dict(n=n, sixths=sixths)])
    c = dict(dark=.3153 - .0493, gas=.0493, light=4.184e-5 / .6736**2)
    matter, empty = c["dark"] + c["gas"], 1 - sum(c.values())
    for a in [float(v) for v in np.exp(rng.uniform(-7, 0, 3))]:                                                 # rate_now, age_steps, brake
        f = lambda s, l=c["light"]: 2 * s * s * s / np.sqrt(l + matter * s**2 + empty * s**8)
        case(f"rate and age at {a:.4f}", np.log10([np.sqrt(M.square(c["light"], matter, empty, a)), M.simpson(f, 0, np.sqrt(a), 4000) * 977.792 / 67.36]), None, ["ages", dict(a=a)], 1e-8)
    start = c["light"] / matter                                                                                 # equal, in_log
    for end in (0.01, 1.0):
        case(f"ripples up to {end}", M.ripples(c["dark"], c["gas"], c["light"], 2.5, 1.5, start, end), None, ["ripples", dict(end=end)], 1e-5)
    for k in [float(v) for v in rng.uniform(.005, .04, 3)]:                                                     # sound_speed, swing
        turn = M.sound(k, c["gas"], c["light"], .6736)
        case(f"sound at {k:.4f}", [turn], None, ["sound", dict(k=k)], 1e-3)
