"""Holds the Standard Model lab against the Lagrangian that `standard-model.md` starts from. See `../compare.py`.

`feynman_model.amplitude` solves the field equations of StandardFields.lean with fields that anticommute, and knows nothing of diagrams. The lab lists diagrams, works out each in ordinary
numbers and puts one sign in front. `StandardTheory.standard_model` says that both are the same number, and here they are, on momenta and helicities of all kinds.
"""
import json
import os
import subprocess
from itertools import product

import numpy as np

import feynman_model as M

UP, DOWN = {"u": 0, "c": 1, "t": 2, "ve": 0, "vm": 1, "vt": 2}, {"d": 0, "s": 1, "b": 2, "e": 0, "m": 1, "l": 2}
QUARKS, NEUTRINOS = "ucdsbt", ("ve", "vm", "vt")
OTHER = lambda code: code if code in "AZgH" else {"W+": "W-", "W-": "W+"}.get(code) or (code[:-1] if code.endswith("~") else code + "~")
VECTOR = {"A": "pho", "Z": "zed", "W+": "wp", "W-": "wm", "g": "glu"}

# Between them they have all nineteen kinds of vertex.
PLAIN = ["e e~ > m m~", "e e > e e", "e e~ > e e~", "e e~ > ve ve~", "e ve~ > m vm~", "e A > e A", "e e~ > A A", "e e~ > Z A", "e e~ > W+ W-", "ve e~ > W+ A", "e e~ > Z H", "l l~ > H H",
         "W+ W- > W+ W-", "W+ W+ > W+ W+", "W+ W- > Z Z", "W+ W- > A Z", "A A > W+ W-", "W+ W- > H H", "Z Z > Z Z", "Z Z > H H", "H H > H H", "W+ H > W+ Z",
         "Z > l l~", "H > l l~", "t > b W+", "Z > d d~", "u b~ > W+ Z", "b~ d > W- W+", "e e~ > m m~ A", "e e~ > e e~ A", "e e~ > W+ W- Z", "W+ W- > H H H"]
COLOURED = ["u u~ > d d~", "u d~ > c s~", "u s~ > c d~", "u d > u d", "u u > u u", "d d~ > W+ W-", "b b~ > H Z", "t t~ > H H", "u b~ > W+ g", "u u~ > g g", "u g > u g", "u g > u A", "g g > t t~", "g g > g g"]


def boost(p, by):
    """`p` as seen where a particle of the momentum `by` is not at rest but moves so."""
    m = np.sqrt(M.dot(by, by)); u = by[1:] / m; along = u @ p[1:]
    return np.concatenate([[(by[0] * p[0]) / m + along], p[1:] + u * (p[0] + along / (by[0] / m + 1))])


def fall(rng, P, masses):
    """Momenta on their mass shells that add up to P."""
    if len(masses) == 1:
        return [P]
    E, m, rest = np.sqrt(M.dot(P, P)), masses[0], sum(masses[1:])
    r = rest if len(masses) == 2 else rest + (E - m - rest) * rng.uniform(.3, .7)
    q = np.sqrt((E * E - (m + r) ** 2) * (E * E - (m - r) ** 2)) / (2 * E); way = rng.normal(size=3); way *= q / np.linalg.norm(way)
    one, others = np.concatenate([[np.hypot(q, m)], way]), np.concatenate([[np.hypot(q, r)], -way])
    return [boost(one, P), *fall(rng, boost(others, P), masses[1:])]


def cases(case, rng, qmkit, modules, wave, split):
    root = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(qmkit.__file__))))
    ask = "import * as s from " + json.dumps("file://" + os.path.join(root, "demos/parts/standard-model.js")) + "; console.log(JSON.stringify([s.GF, s.PARTICLES.map((p) => [p.id, p.mass])]))"
    GF, masses = json.loads(subprocess.run(["node", "--input-type=module", "-e", ask], capture_output=True, text=True, check=True).stdout); mass = dict(masses)      # the measured numbers
    mass["W+"] = mass["W-"] = mass["W"]; kind = lambda code: code if code in mass else code[:-1]
    V, gs = M.ckm(.22501, .04183, .003732, 1.147), rng.uniform(.8, 1.4)
    table = {(True, True): [mass[q] for q in "uct"], (False, True): [mass[q] for q in "dsb"], (True, False): [0, 0, 0], (False, False): [mass[q] for q in "eml"]}
    n = M.Numbers(GF, mass["W"], mass["Z"], mass["H"], gs, V, table)
    case("lab mixing", V, None, ["mixing", {}])
    case("lab strengths", [n.v / 100, n.g, n.gz, n.cos, n.sin ** 2, n.e], None, ["strengths", {}])

    spins = lambda code: [0] if code == "H" else [-1, 0, 1] if code in ("Z", "W+", "W-") else [-1, 1] if kind(code) not in NEUTRINOS else [1 if code.endswith("~") else -1]
    colours = lambda code: 8 if code == "g" else 3 if kind(code) in QUARKS else 1

    def outer(code, p, out, choice):
        """The wave of one outer line for each choice of helicity and colour."""
        name, a, line = kind(code), len(choice), OTHER(code) if out else code
        if name == "H":
            return {"hig": np.ones(a)}
        if name in VECTOR:
            v = np.stack([M.pol(p, mass[name], out, h) for h, _ in choice])
            if name == "g":
                return {"glu": v[:, None] * np.stack([np.eye(8)[c] for _, c in choice])[..., None]}
            return {VECTOR[line]: v}
        anti = code.endswith("~"); up = name in UP; w = np.stack([M.spinor(p, mass[name], anti, out, h > 0) for h, _ in choice])
        return {"row" if line.endswith("~") else "col": {(name in QUARKS, up, (UP if up else DOWN)[name], c): w * np.array([float(c == k) for _, k in choice])[:, None] for c in range(colours(code))}}

    def solve(ins, outs, momenta, choices):
        codes = [*ins, *outs]; all = list(product(*choices)); odd = [kind(c) in UP or kind(c) in DOWN for c in codes]
        waves = [outer(c, momenta[i], i >= len(ins), [a[i] for a in all]) for i, c in enumerate(codes)]
        return M.amplitude(n, [p if i < len(ins) else -p for i, p in enumerate(momenta)], waves, odd)

    def meet(ins, outs):
        m = [mass[kind(c)] for c in (*ins, *outs)]
        E = m[0] if len(ins) == 1 else max(sum(m[:len(ins)]), sum(m[len(ins):])) * rng.uniform(1.3, 3) + rng.uniform(150, 400)
        P = np.array([np.sqrt(E * E + 25), *(lambda v: 5 * v / np.linalg.norm(v))(rng.normal(size=3))])                                # not at rest, and in no special direction
        return [*fall(rng, P, m[:len(ins)]), *fall(rng, P, m[len(ins):])]

    for text in PLAIN:
        ins, outs = (side.split() for side in text.split(" > ")); momenta = meet(ins, outs)
        want = solve(ins, outs, momenta, [[(h, 0) for h in spins(c)] for c in (*ins, *outs)])
        case(f"lab {text}", want, None, ["amplitudes", dict(ins=ins, outs=outs, momenta=[p.tolist() for p in momenta], gs=gs)], 1e-10)
    for text in COLOURED:                                                                                  # over all colours, for some of the helicities
        ins, outs = (side.split() for side in text.split(" > ")); momenta = meet(ins, outs); codes = [*ins, *outs]
        only = [[1], [-1], [1], [-1]] if text == "g g > g g" else [spins(c) for c in codes]                # 4096 choices of colour there, and most others are 0
        got = solve(ins, outs, momenta, [list(product(h, range(colours(c)))) for c, h in zip(codes, only, strict=True)])
        share = np.prod([len(only[i]) * colours(c) for i, c in enumerate(ins)])
        case(f"lab {text}", [np.sum(np.abs(got) ** 2) / share], None, ["square", dict(ins=ins, outs=outs, momenta=[p.tolist() for p in momenta], gs=gs, only=only)], 1e-10)

    for k in (1, 2, 5, 16, 31):                                                                            # Quadrature.lean
        x, w = np.polynomial.legendre.leggauss(k)
        case(f"lab gauss {k}", [*x, *w], None, ["points", dict(n=k)], 1e-10)
    m = rng.uniform(.5, 3); q2 = [*(-m * m * np.exp(rng.uniform(-2, 5, 4))), 2.7 * m * m, 40 * m * m]; tau = [*rng.uniform(.05, .95, 4)]
    case("lab loops", [*(M.bubble(1 / 137.035999177, q, m) for q in q2), *(v for t in tau for v in M.halfLoop(t))], None, ["loops", dict(q2=q2, m=m, tau=tau)], 1e-7)
    into = [("Z", "e"), ("Z", "ve"), ("W+", "ve")]
    want = [M.higgsToMatter(GF, 1, mass["l"], mass["H"]), *(M.bosonToMatter(GF, 1, mass["Z"], T + Q * -n.sin ** 2, Q * n.sin ** 2) for T, Q in ((-.5, -1), (.5, 0))),
            M.bosonToMatter(GF, 1, mass["W"], 0, 0, 1)]
    case("lab decays", want, None, ["rates", dict(into=[[["Z"], ["e", "e~"]], [["Z"], ["ve", "ve~"]], [["W+"], ["ve", "e~"]]], gs=gs)], 1e-10)
