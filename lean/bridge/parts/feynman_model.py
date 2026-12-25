"""The definitions behind `standard-model.md`, written out as they stand in Lean: Spinors, Polarisation, Mixing, StandardFields, StandardTravel and the field equations of Waves and
Amplitudes, with formulas of Loops, HiggsLoops, HiggsDecays, Quadrature and Textbook. See `../model.py`.

There is no list of diagrams here. `amplitude` solves the field equations for one set of outer lines after the other, with fields that hold every particle at once and anticommute.
`StandardTheory.standard_model` says that this is what the lab's sum over diagrams gives, signs and all."""
from itertools import combinations

import numpy as np

ETA = np.array([1., -1, -1, -1])
PAULI = np.array([[[1, 0], [0, 1]], [[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]]])


def dot(a, b):
    return np.sum(a * ETA * b, axis=-1)


def slashes():
    """`slash` of the four unit vectors: `sig = V⁰ − V·σ` above, `bar = V⁰ + V·σ` below, the left-handed half first."""
    out = np.zeros((4, 4, 4), complex)
    for mu in range(4):
        out[mu, :2, 2:], out[mu, 2:, :2] = PAULI[mu] * (1 if mu == 0 else -1), PAULI[mu]
    return out


UNIT = slashes()
PL, ONE = np.diag([1., 1, 0, 0]), np.eye(4)


def slash(v):
    return np.einsum("...m,mij->...ij", v, UNIT)


# --- waves of the outer lines: Spinors.lean and Polarisation.lean

def angles(p):
    size, across = np.sqrt(np.sum(p[1:] ** 2)), np.hypot(p[1], p[2])
    ex, ey = (p[1] / across, p[2] / across) if across else (1., 0.)
    return size, across, ex, ey


def along(p, up):
    size, _, ex, ey = angles(p)
    ch, sh = (np.sqrt((1 + p[3] / size) / 2), np.sqrt((1 - p[3] / size) / 2)) if size else (1., 0.)
    return np.array([ch, sh * (ex + 1j * ey)]) if up else np.array([-sh * (ex - 1j * ey), ch])


def spinor(p, m, anti, out, up):
    """`Spinors.outer`: `u` or `v`, as it is if the arrow of the line enters the diagram, else as a row."""
    plus = np.sqrt(p[0] + angles(p)[0]); minus = m / plus if m else 0.
    if anti:
        l, r, chi = (plus, -minus, along(p, False)) if up else (minus, -plus, along(p, True))
    else:
        l, r, chi = (minus, plus, along(p, True)) if up else (plus, minus, along(p, False))
    w = np.concatenate([l * chi, r * chi])
    return w if anti == out else np.conj(np.concatenate([w[2:], w[:2]]))


def pol(p, m, out, h):
    size, across, ex, ey = angles(p)
    if h == 0:
        way = p[1:] / size if size else np.array([0., 0, 1])
        return np.concatenate([[size / m], way * p[0] / m]).astype(complex)
    ct, st = (p[3] / size, across / size) if size else (1., 0.)
    r, turn = 1 / np.sqrt(2), 1j if out else -1j
    return np.array([0, -h * r * ct * ex - turn * r * ey, -h * r * ct * ey + turn * r * ex, h * r * st])


# --- numbers: Electroweak.lean, Mixing.lean and Colour.lean

def ckm(s12, s23, s13, delta):
    c12, c23, c13 = (np.sqrt(1 - s * s) for s in (s12, s23, s13)); z = np.exp(1j * delta)
    return np.array([[c12 * c13, s12 * c13, s13 * np.conj(z)],
                     [-s12 * c23 - c12 * s23 * s13 * z, c12 * c23 - s12 * s23 * s13 * z, s23 * c13],
                     [s12 * s23 - c12 * c23 * s13 * z, -c12 * s23 - s12 * c23 * s13 * z, c23 * c13]])


def generators():
    T = np.zeros((8, 3, 3), complex)
    for a, (i, j) in ((0, (0, 1)), (3, (0, 2)), (5, (1, 2))):
        T[a, i, j] = T[a, j, i] = .5; T[a + 1, i, j], T[a + 1, j, i] = -.5j, .5j
    T[2] = np.diag([.5, -.5, 0]); T[7] = np.diag([1, 1, -2]) / (2 * np.sqrt(3))
    return T


T = generators()
F = np.einsum("aij,bjk,cki->abc", T, T, T); F = np.real(-2j * (F - F.transpose(1, 0, 2)))              # Colour.algebra: [T^a, T^b] = i f^abc T^c
FF = np.einsum("abe,cde->abcd", F, F)


class Numbers:
    """`StandardFields.Numbers`: `Electroweak.Weak` from G_F and the masses of W, Z and Higgs, as `strengths_fit` has them, the strong coupling, the mixing matrix and the masses."""
    def __init__(self, GF, mW, mZ, mH, gs, V, mass):
        self.v = 1 / np.sqrt(np.sqrt(2) * GF)
        self.g, self.gz = 2 * mW / self.v, 2 * mZ / self.v
        self.gp = np.sqrt(self.gz ** 2 - self.g ** 2)
        self.cos, self.sin, self.e = self.g / self.gz, self.gp / self.gz, self.g * self.gp / self.gz
        self.mW, self.mZ, self.mH, self.gs, self.V, self.mass = mW, mZ, mH, gs, V, mass                # mass[up, quark][generation]


# --- the theory: StandardFields.lean. A wave is a dictionary: "glu" (n, 8, 4), "wp", "wm", "zed", "pho" (n, 4), "hig" (n,), and "row", "col" with (n, 4) for each place that is not 0.
# A place is (quark, upper, generation, colour).

VECTORS, BOSONS = ("wp", "wm", "zed", "pho"), ("glu", "wp", "wm", "zed", "pho", "hig")
charge = lambda a: (2 / 3 if a[1] else -1 / 3) if a[0] else (0. if a[1] else -1.)
T3 = lambda a: .5 if a[1] else -.5


def Gam(p, a, q, b, r, c):
    return dot(a, b) * dot(p - q, c) + dot(b, c) * dot(q - r, a) + dot(c, a) * dot(r - p, b)


def quad(a, b, c, d):
    return 2 * dot(a, b) * dot(c, d) - dot(a, c) * dot(b, d) - dot(a, d) * dot(b, c)


def boseThree(n, p, q, r, x, y, z):
    """`boseThree`. What is not in a wave is 0, and a term with it is left out."""
    has, out = lambda *names: all(name in w for name, w in zip(names, (x, y, z), strict=True)), 0
    if has("wp", "wm", "pho"): out = out + n.e * Gam(p, x["wp"], q, y["wm"], r, z["pho"])
    if has("wp", "wm", "zed"): out = out + n.g * n.cos * Gam(p, x["wp"], q, y["wm"], r, z["zed"])
    if has("wp", "wm", "hig"): out = out + 2 * n.mW ** 2 / n.v * dot(x["wp"], y["wm"]) * z["hig"]
    if has("zed", "zed", "hig"): out = out + n.mZ ** 2 / n.v * dot(x["zed"], y["zed"]) * z["hig"]
    if has("hig", "hig", "hig"): out = out - n.mH ** 2 / (2 * n.v) * x["hig"] * y["hig"] * z["hig"]
    return out


def boseFour(n, x, y, z, u):
    has, out = lambda *names: all(name in w for name, w in zip(names, (x, y, z, u), strict=True)), 0
    if has("wp", "wp", "wm", "wm"): out = out + n.g ** 2 / 4 * quad(x["wp"], y["wp"], z["wm"], u["wm"])
    if has("wp", "wm", "zed", "zed"): out = out - (n.g * n.cos) ** 2 / 2 * quad(x["wp"], y["wm"], z["zed"], u["zed"])
    if has("wp", "wm", "pho", "pho"): out = out - n.e ** 2 / 2 * quad(x["wp"], y["wm"], z["pho"], u["pho"])
    if has("wp", "wm", "pho", "zed"): out = out - n.e * n.g * n.cos * quad(x["wp"], y["wm"], z["pho"], u["zed"])
    if has("wp", "wm", "hig", "hig"): out = out + n.mW ** 2 / n.v ** 2 * dot(x["wp"], y["wm"]) * z["hig"] * u["hig"]
    if has("zed", "zed", "hig", "hig"): out = out + n.mZ ** 2 / (2 * n.v ** 2) * dot(x["zed"], y["zed"]) * z["hig"] * u["hig"]
    if has("hig", "hig", "hig", "hig"): out = out - n.mH ** 2 / (8 * n.v ** 2) * x["hig"] * y["hig"] * z["hig"] * u["hig"]
    return out


def ways(form, waves):
    """`ways₃` and `ways₄`: all orders of the waves, each a pair of momentum and wave."""
    if not waves:
        return form([])
    return sum(ways(lambda rest, one=one: form([one, *rest]), waves[:i] + waves[i + 1:]) for i, one in enumerate(waves))


def bosons(n, momentum, waves):
    """What the vertices of bosons say to each part of a wave that leaves, for two or three `(momentum, wave)` that come in: the form with a unit wave in its place, index raised."""
    out = {}
    form = (lambda w: boseThree(n, *(p for p, _ in w), *(x for _, x in w))) if len(waves) == 2 else (lambda w: boseFour(n, *(x for _, x in w)))
    for name in VECTORS:
        says = [ways(form, [(momentum, {name: np.eye(4)[mu]}), *waves]) for mu in range(4)]
        if any(np.any(s) for s in says):
            out[name] = np.stack(np.broadcast_arrays(*says), -1) * ETA
    says = ways(form, [(momentum, {"hig": 1.}), *waves])
    if np.any(says):
        out["hig"] = says
    if all("glu" in w for _, w in waves):
        x, y = waves[0][1]["glu"], waves[1][1]["glu"]
        if len(waves) == 2:                                                                             # gluonThree: −i g_s f^abc Γ
            p, q = waves[0][0], waves[1][0]
            out["glu"] = -1j * n.gs * (np.einsum("abc,nbm,nc->nam", F, x, dot(momentum - p, y)) + np.einsum("abc,nbc->na", F, np.einsum("nbm,ncm->nbc", x * ETA, y))[..., None] * (p - q)
                                       + np.einsum("abc,nb,ncm->nam", F, dot(q - momentum, x), y))
        else:                                                                                            # gluonFour
            z = waves[2][1]["glu"]; meet = lambda v, w: np.einsum("nbm,ncm->nbc", v * ETA, w)
            put = lambda table, v, pair: np.einsum("nav,nvm->nam", np.einsum("avbd,nbd->nav", table, pair, optimize=True), v)
            one, two, three = FF, FF.transpose(0, 2, 1, 3), FF.transpose(0, 2, 3, 1)                    # f^abe f^cde, f^ace f^bde and f^ade f^bce, as [a, b, c, d]
            bd, bc, cd = meet(x, z), meet(x, y), meet(y, z)                                             # x, y, z are b, c, d
            out["glu"] = -n.gs ** 2 * (put(one.transpose(0, 2, 1, 3) - three.transpose(0, 2, 1, 3), y, bd) + put(two + three, x, cd) - put((one + two).transpose(0, 3, 1, 2), z, bc))
    return out


def grid(n, b, a, c):
    """`grid`: the matrix between the row at `a` and the column at `c`, or None where there is none."""
    out = []
    if a == c:
        if "pho" in b: out.append(-n.e * charge(a) * slash(b["pho"]))
        if "zed" in b: out.append(-n.gz * slash(b["zed"]) @ (T3(a) * PL - charge(a) * n.sin ** 2 * ONE))
        if "hig" in b: out.append(-(n.mass[a[1], a[0]][a[2]] / n.v) * np.asarray(b["hig"])[..., None, None] * ONE)
    mix = lambda up, down: (n.V[up[2], down[2]] if up[0] else float(up[2] == down[2])) if up[0] == down[0] and up[3] == down[3] and up[1] and not down[1] else 0
    if "wp" in b and mix(a, c): out.append(-n.g / np.sqrt(2) * mix(a, c) * slash(b["wp"]) @ PL)
    if "wm" in b and mix(c, a): out.append(-n.g / np.sqrt(2) * np.conj(mix(c, a)) * slash(b["wm"]) @ PL)
    if "glu" in b and a[0] and a[:3] == c[:3]:
        out.append(n.gs * slash(np.einsum("k,...km->...m", T[:, a[3], c[3]], b["glu"])))
    return sum(out) if out else None


def meets(n, x, y):
    """`Matter.meets` with two waves in it, for the wave that leaves: the bosons' part, that of a row and that of a column, with the signs of fields that anticommute."""
    out = {"row": {}, "col": {}}
    for sign, one, two in ((1, x, y), (-1, y, x)):                                                      # ψ̄ M ψ for each unit boson, from a row of one and a column of the other
        for a, chi in one.get("row", {}).items():
            for c, psi in two.get("col", {}).items():
                for name in BOSONS:
                    units = [np.eye(32)[i].reshape(8, 4) for i in range(32)] if name == "glu" else [1.] if name == "hig" else list(np.eye(4))
                    says = [(i, M) for i, u in enumerate(units) if (M := grid(n, {name: u}, a, c)) is not None]
                    if says:
                        got = np.zeros((len(chi), len(units)), complex)
                        for i, M in says:
                            got[:, i] = sign * np.einsum("ni,ij,nj->n", chi, M, psi)
                        got = got.reshape(-1, 8, 4) * ETA if name == "glu" else got[:, 0] if name == "hig" else got * ETA
                        out[name] = out.get(name, 0) + got
    for b, w in ((x, y), (y, x)):                                                                       # + ψ̄ in the place of the row, − ψ in that of the column
        if any(name in b for name in BOSONS):
            for kind, sign in (("col", 1), ("row", -1)):
                for c, psi in w.get(kind, {}).items():
                    for a in {(c[0], up, g, k) for up in (True, False) for g in range(3) for k in (range(3) if c[0] else (0,))}:
                        M = grid(n, b, a, c) if kind == "col" else grid(n, b, c, a)
                        if M is not None:
                            into = out["row" if kind == "col" else "col"]
                            got = sign * np.einsum("nij,nj->ni" if kind == "col" else "nij,ni->nj", np.broadcast_to(M, (len(psi), 4, 4)), psi)
                            into[a] = into.get(a, 0) + got
    return out


def add(x, y, by):
    for name, v in y.items():
        if isinstance(v, dict):
            for a, w in v.items():
                x.setdefault(name, {})[a] = x.get(name, {}).get(a, 0) + by * w
        else:
            x[name] = x.get(name, 0) + by * v
    return x


def travel(n, p, J):
    """`StandardTravel.travels`: what a vertex says, taken to the wave that leaves it. Each undoes the free part of the Lagrangian, as `Matter.Undone` has it."""
    p2, out = dot(p, p), {}
    for name, to, m in (("glu", "glu", 0), ("pho", "pho", 0), ("zed", "zed", n.mZ), ("wp", "wm", n.mW), ("wm", "wp", n.mW)):   # what is said to W⁺ makes W⁻
        if name in J:
            out[to] = (J[name] - (dot(p, J[name])[..., None] * p / m ** 2 if m else 0)) / (p2 - m ** 2)
    if "hig" in J:
        out["hig"] = -J["hig"] / (p2 - n.mH ** 2)
    out["col"] = {a: -np.einsum("ij,nj->ni", slash(p) + n.mass[a[1], a[0]][a[2]] * ONE, j) / (p2 - n.mass[a[1], a[0]][a[2]] ** 2) for a, j in J["row"].items()}
    out["row"] = {a: np.einsum("ni,ij->nj", j, n.mass[a[1], a[0]][a[2]] * ONE - slash(p)) / (p2 - n.mass[a[1], a[0]][a[2]] ** 2) for a, j in J["col"].items()}
    return out


def sgn(odd, A, B):
    return (-1) ** sum(b < a for a in A if odd[a] for b in B if odd[b])


def firsts(S):
    """`Partitions.firsts`: the parts of a set that have its lowest line, but not all of it."""
    return [(S[0], *rest) for k in range(len(S) - 1) for rest in combinations(S[1:], k)]


def amplitude(n, p, waves, odd):
    """`Waves.lab_amplitude`: the field that goes with each set of outer lines, from the smaller sets, and what the last line has to do with all others. `p` runs in."""
    last, field = len(p) - 1, {(i,): (p[i], w) for i, w in enumerate(waves)}
    less = lambda S, B: tuple(i for i in S if i not in B)
    for size in range(2, last + 1):
        for S in combinations(range(last), size):
            J = {"row": {}, "col": {}}; q = sum(p[i] for i in S)
            for B in firsts(S):
                rest = less(S, B); x, y = field[B], field[rest]
                for part in (bosons(n, -q, [x, y]), meets(n, x[1], y[1])):
                    add(J, part, sgn(odd, B, rest))
                for C in firsts(rest) if len(rest) > 1 else ():
                    D = less(rest, C)
                    add(J, bosons(n, -q, [x, field[C], field[D]]), sgn(odd, B, C) * sgn(odd, B, D) * sgn(odd, C, D))
            if size < last:
                field[S] = (q, travel(n, q, J))
    w, total = waves[last], 0
    for name in (*VECTORS, "glu"):
        if name in w and name in J:
            total = total + dot(w[name], J[name]).reshape(len(J[name]), -1).sum(-1)
    if "hig" in w and "hig" in J:
        total = total + w["hig"] * J["hig"]
    for kind in ("row", "col"):
        for a, v in w.get(kind, {}).items():
            total = total + np.sum(v * J[kind].get(a, 0), -1)
    return sgn(odd, (last,), range(last)) * total


# --- formulas

def bubble(alpha, q2, m):
    """`Loops.bubble`, by Gauss and Legendre between the points where the logarithm has no bound."""
    f = lambda x: x * (1 - x) * np.log(np.maximum(np.abs(1 - x * (1 - x) * q2 / m ** 2), 1e-300))
    z, cuts = 4 * m * m / q2, [0., 1.]
    if 0 < z < 1:
        r = np.sqrt(1 - z); cuts = [0., (1 - r) / 2, .5, (1 + r) / 2, 1.]
    x, w = np.polynomial.legendre.leggauss(60); total = 0
    for a, b in zip(cuts, cuts[1:]):
        t = np.sinh(3.2 * x); s = np.tanh(np.pi / 2 * t)                                                # steps that crowd at both ends
        ds = np.pi / 2 * 3.2 * np.cosh(3.2 * x) / np.cosh(np.pi / 2 * t) ** 2
        total += (b - a) / 2 * np.sum(w * ds * f((a + b) / 2 + (b - a) / 2 * s))
    return 2 * alpha / np.pi * total


def halfLoop(tau):
    """`HiggsLoops.half_loop` and `one_loop`: the two integrals over x and y ≤ 1 − x, for τ < 1."""
    x, w = np.polynomial.legendre.leggauss(60); x, w = (x + 1) / 2, w / 2
    X, Y = x[:, None], (1 - x[:, None]) * x[None]; W = w[:, None] * (1 - X) * w[None]
    spin, plain = np.sum(W * (1 - 4 * X * Y) / (1 - 4 * tau * X * Y)), np.sum(W / (1 - 4 * tau * X * Y))
    return 4 * spin, -2 - 6 * spin - 6 * plain


def higgsToMatter(G, N, m, M):
    """`HiggsDecays.fermions`."""
    return N * G * M * m * m / (4 * np.sqrt(2) * np.pi) * (1 - 4 * m * m / M ** 2) ** 1.5


def higgsToBosons(G, m, M, same):
    """`HiggsDecays.on_shell`."""
    x = m * m / M ** 2
    return 2 / same * G * M ** 3 / (16 * np.sqrt(2) * np.pi) * np.sqrt(1 - 4 * x) * (1 - 4 * x + 12 * x * x)


def bosonToMatter(G, N, M, left, right, V=None):
    """`Textbook.boson_rates`: a Z with the strengths T₃ − Q sin²θ and Q sin²θ, or a W with an entry of the mixing."""
    return N * V ** 2 * G * M ** 3 / (6 * np.sqrt(2) * np.pi) if V is not None else N * G * M ** 3 / (3 * np.sqrt(2) * np.pi) * (left ** 2 + right ** 2)
