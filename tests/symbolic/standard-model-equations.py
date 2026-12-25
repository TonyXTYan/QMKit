"""The equations that the Standard Model lab writes beside a diagram: `python3 tests/symbolic/standard-model-equations.py`. It needs NumPy and Node.

The lab writes an equation in words, demos/parts/diagram-equation.js, and works out its number elsewhere, demos/parts/feynman.js. Here the words are read, sign by sign and index by
index, and worked out with γ matrices of another basis. Every diagram has to come to the lab's own number, with every interference between two of them. An index has to stand once
above and once below. The terms of the Lagrangian are read as well, and give the rules and the propagators back.
"""
import json
import re
import subprocess
from itertools import product
from pathlib import Path

import numpy as np

root = Path(__file__).resolve().parents[2]
passed = 0


def ok(what):
    global passed
    passed += 1
    print("ok ", what)


eta = np.diag([1.0, -1, -1, -1])
s0 = np.eye(2, dtype=complex)
sig = [np.array(m, dtype=complex) for m in ([[0, 1], [1, 0]], [[0, -1j], [1j, 0]], [[1, 0], [0, -1]])]
G = np.array([np.kron(sig[2], s0)] + [np.kron(1j * sig[1], s) for s in sig])  # index up
G5 = 1j * G[0] @ G[1] @ G[2] @ G[3]
one4 = np.eye(4, dtype=complex)
lam = np.zeros((8, 3, 3), dtype=complex)
for a, (i, j) in {0: (0, 1), 3: (0, 2), 5: (1, 2)}.items():
    lam[a][i, j] = lam[a][j, i] = 1
    lam[a + 1][i, j], lam[a + 1][j, i] = -1j, 1j
lam[2] = np.diag([1, -1, 0])
lam[7] = np.diag([1, 1, -2]) / np.sqrt(3)
# a 1, 2 pair at 0, 1, a 1, 3 pair at 3, 4 and a 2, 3 pair at 5, 6, as Gell-Mann has them
T = lam / 2
F = np.real(-2j * np.einsum("abij,cji->abc", np.einsum("aij,bjk->abik", T, T) - np.einsum("bij,ajk->abik", T, T), T))
assert np.allclose(np.einsum("aij,bji->ab", T, T), np.eye(8) / 2) and abs(F[0, 1, 2] - 1) < 1e-12 and abs(F[3, 4, 7] - np.sqrt(3) / 2) < 1e-12

# --- numbers with indices ---------------------------------------------------------------------------------------------------------
GREEK = "μνρσαβκλξηζχωφ"


class V:
    """An array with a name for each axis: ("^", "μ"), ("_", "μ"), ("c", "a") for a colour, ("h", 3) for the spin of an outer line, ("k", 3) for its colour. "L" and "R" are the
    open ends of a line of matter, "l" and "r" those of its colour. Two names that are alike are summed over when two of these are multiplied, "R" with "L" and "r" with "l"."""

    def __init__(self, x, names=()):
        self.x, self.names = np.asarray(x, dtype=complex), tuple(names)
        assert self.x.ndim == len(self.names) == len(set(self.names)), self.names

    def __mul__(self, o):
        letters = {}
        letter = lambda n: letters.setdefault(n, chr(97 + len(letters)))
        mine = [letter(("1", n)) for n in self.names]
        theirs, kept = [], []
        gone = set()
        for n in o.names:
            pair = {"L": "R", "l": "r"}.get(n)
            if pair is None and isinstance(n, tuple) and n[0] in "^_":
                pair = ("_" if n[0] == "^" else "^", n[1])
                assert n not in self.names, f"{n} stands twice on the same height"
            elif pair is None and isinstance(n, tuple) and n[0] == "c":
                pair = n
            if pair in self.names:
                theirs.append(letter(("1", pair)))
                gone.add(pair)
            else:
                theirs.append(letter(("2", n)))
                kept.append(n)
        first = [n for n in self.names if n not in gone]
        out = [letter(("1", n)) for n in first] + [letter(("2", n)) for n in kept]
        return V(np.einsum(f"{''.join(mine)},{''.join(theirs)}->{''.join(out)}", self.x, o.x), first + kept)

    def __add__(self, o):
        a, b = self, o
        if "L" in b.names and "L" not in a.names:
            a = a * V(one4, ("L", "R"))
        if "L" in a.names and "L" not in b.names:
            b = b * V(one4, ("L", "R"))
        assert set(a.names) == set(b.names), (a.names, b.names)
        return V(a.x + b.x.transpose([b.names.index(n) for n in a.names]), a.names)


def spinors(p, m, anti):
    """u or v for both spins, as columns."""
    slash = sum(eta[i, i] * p[i] * G[i] for i in range(4))
    make = (-slash + m * one4 if anti else slash + m * one4) / np.sqrt(p[0] + m)
    return make[:, 2:] if anti else make[:, :2]


def waves(p, m):
    """ε^μ for each polarisation. Light has the two across its flight, as in the lab, so that each diagram by itself can be compared."""
    size = np.linalg.norm(p[1:])
    n = p[1:] / size if size else np.array([0, 0, 1.0])
    side = np.cross(n, [0.3, 0.9, 0.2])
    side /= np.linalg.norm(side)
    out = [np.array([0, *side]), np.array([0, *np.cross(n, side)])]
    if m:
        out.append(np.array([size, *(p[0] * n)]) / m)
    return np.array(out, dtype=complex)


# --- reading ----------------------------------------------------------------------------------------------------------------------
SUB = str.maketrans("₀₁₂₃₄₅₆₇₈₉", "0123456789")
TOKEN = re.compile("|".join([
    r"(?P<spinor>v̄|(?:ū|u|v)(?=\())\((?P<of>p[₀-₉]+)\)", r"ε(?P<star>\*?)(?:\^(?P<wc>[a-z]))?_(?P<wi>[α-ω])\((?P<wp>p[₀-₉]+)\)", r"Γ\^(?P<three>[α-ω]{3})\((?P<args>[^)]*)\)", r"Γ_(?P<width>[WZHt])",
    r"γ·(?P<slash>[a-zℓ][₀-₉]*)", r"γ\^(?P<gamma>[α-ω])", r"g(?P<high>[\^_])(?P<metric>[α-ω]{2})", r"T\^(?P<T>[a-z])", r"f\^(?P<f>[a-z]{3})", r"P_(?P<hand>[LR])", r"V(?P<conj>\*?)_(?P<ckm>[a-z]{2})",
    r"m_(?P<mass>[a-zA-Zμτ])", r"(?P<name>g_s|cos²θ|cos θ|sin²θ|√2)", r"(?P<part>[qpℓ][₀-₉]*)_(?P<low>[α-ω])", r"(?P<square>[qpℓ][₀-₉]*)²", r"(?P<fraction>[½⅓⅔¼])", r"(?P<number>\d+)", r"(?P<letter>[iegv])",
    r"(?P<open>[(\[])", r"(?P<close>[)\]])", r"(?P<sign>[+−/²])", r"(?P<space>\s+)",
]))
NAMES = {"e": "e", "μ": "m", "τ": "l"}


class Reader:
    def __init__(self, text, world):
        self.w, self.t, at = world, [], 0
        while at < len(text):
            m = TOKEN.match(text, at)
            assert m, f"cannot read {text[at:]!r} in {text!r}"
            if not m["space"]:
                self.t.append(m)
            at = m.end()
        self.i = 0

    def more(self):
        return self.i < len(self.t)

    def sum(self):
        out = None
        while True:
            sign = 1
            if self.more() and self.t[self.i]["sign"] in ("+", "−"):
                sign = -1 if self.t[self.i]["sign"] == "−" else 1
                self.i += 1
            term = self.term() * V(sign)
            out = term if out is None else out + term
            if not self.more() or self.t[self.i]["close"]:
                return out

    def term(self):
        out = V(1)
        while self.more() and not self.t[self.i]["close"] and self.t[self.i]["sign"] not in ("+", "−"):
            if self.t[self.i]["sign"] == "/":
                self.i += 1
                below = self.atom()
                assert not below.names
                out = out * V(1 / below.x)
            else:
                out = out * self.atom()
        return out

    def atom(self):
        m, w = self.t[self.i], self.w
        self.i += 1
        if m["open"]:
            out = self.sum()
            assert self.t[self.i]["close"]
            self.i += 1
        else:
            out = w.value(m)
        if self.more() and self.t[self.i]["sign"] == "²":
            self.i += 1
            out = out * out
        return out


class World:
    """One set of momenta: p by number, what is known of the lines inside, masses and strengths."""

    def __init__(self, it, k, data):
        self.k, self.d = k, data
        self.p = {f"p{i + 1}": np.array(q) for i, q in enumerate(it["p"])}
        self.codes = [*it["ins"], *it["outs"]]
        for text in it["where"]:
            name, rest = text.split(" = ")
            self.p[name.translate(SUB)] = self.momentum(rest)

    def momentum(self, text):
        out = np.zeros(4)
        for sign, name in re.findall(r"(−?)\s*([a-zℓ][₀-₉]*)", text.replace("+", "")):
            out = out + (-1 if sign else 1) * self.p[name.translate(SUB)]
        return out

    def outer(self, name):
        n = int(name.translate(SUB)[1:])
        code = self.codes[n - 1]
        it = self.d["particles"][code.rstrip("~+-")]
        return n, it, code

    def value(self, m):
        k = self.k
        if m["spinor"]:
            n, it, code = self.outer(m["of"])
            anti = m["spinor"][0] == "v"
            assert anti == code.endswith("~"), (m["spinor"], code)
            row = len(m["spinor"].replace("ū", "u\u0304")) > 1
            x = spinors(self.p[f"p{n}"], it["mass"], anti)
            out = V((x.conj().T @ G[0]) if row else x, (("h", n), "R") if row else ("L", ("h", n)))
            if it["colours"] == 3:
                out = out * V(np.eye(3), (("k", n), "r") if row else ("l", ("k", n)))
            return out
        if m["wi"]:
            n, it, _ = self.outer(m["wp"])
            x = waves(self.p[f"p{n}"], it["mass"]) @ eta
            assert bool(m["star"]) == (n > self.ins), "a star for what goes out"
            out = V(x.conj() if m["star"] else x, (("h", n), ("_", m["wi"])))
            return out * V(np.eye(8), (("c", m["wc"]), ("k", n))) if m["wc"] else out
        if m["three"]:
            a, b, c = (self.momentum(s) for s in m["args"].split(","))
            assert np.allclose(a + b + c, 0, atol=1e-9 * abs(a).max()), "momentum is kept"
            x = np.einsum("mn,r->mnr", eta, a - b) + np.einsum("nr,m->mnr", eta, b - c) + np.einsum("rm,n->mnr", eta, c - a)
            return V(x, [("^", s) for s in m["three"]])
        if m["width"]:
            return V(self.d["particles"][m["width"]]["width"])
        if m["slash"]:
            q = self.p[m["slash"].translate(SUB)]
            return V(np.einsum("m,mab->ab", eta @ q, G), ("L", "R"))
        if m["gamma"]:
            return V(G, (("^", m["gamma"]), "L", "R"))
        if m["metric"]:
            return V(eta, [(m["high"], s) for s in m["metric"]])
        if m["T"]:
            return V(T, (("c", m["T"]), "l", "r"))
        if m["f"]:
            return V(F, [("c", s) for s in m["f"]])
        if m["hand"]:
            return V((one4 + (1 if m["hand"] == "R" else -1) * G5) / 2, ("L", "R"))
        if m["ckm"]:
            re_, im = self.d["ckm"][m["ckm"]]
            return V(re_ - 1j * im if m["conj"] else re_ + 1j * im)
        if m["mass"]:
            return V(self.d["particles"][NAMES.get(m["mass"], m["mass"])]["mass"])
        if m["name"]:
            return V({"g_s": k["gs"], "cos θ": k["cos"], "cos²θ": k["cos"] ** 2, "sin²θ": k["s2"], "√2": np.sqrt(2)}[m["name"]])
        if m["part"]:
            return V(eta @ self.p[m["part"].translate(SUB)], (("_", m["low"]),))
        if m["square"]:
            q = self.p[m["square"].translate(SUB)]
            return V(q @ eta @ q)
        if m["fraction"]:
            return V({"½": 1 / 2, "⅓": 1 / 3, "⅔": 2 / 3, "¼": 1 / 4}[m["fraction"]])
        if m["number"]:
            return V(int(m["number"]))
        return V({"i": 1j, "e": k["e"], "g": k["g"], "v": k["v"]}[m["letter"]])


# --- every diagram of these, against the lab --------------------------------------------------------------------------------------
js = r"""
import { VERTICES, CKM, PARTICLES, anti } from "./demos/parts/standard-model.js";
import { collide, fitting, reactionOf, squared } from "./demos/parts/feynman.js";
import { laidOut, read, solve } from "./demos/parts/feynman-sandbox.js";
import { LAGRANGIAN, equationOf } from "./demos/parts/diagram-equation.js";
const three = (M, a, b, c) => { // a decay at rest: some momenta that keep energy and momentum
  const s = 0.4 * (M - c) ** 2 + 0.6 * (a + b) ** 2;
  const r = Math.sqrt(s);
  const mom = (E, x, y) => Math.sqrt((E * E - (x + y) ** 2) * (E * E - (x - y) ** 2)) / (2 * E);
  const [q, P] = [mom(r, a, b), mom(M, r, c)];
  const [g, h] = [Math.hypot(P, r) / r, P / r];
  const move = (E, z, x) => [g * E + h * z, x, 0, g * z + h * E];
  return [[M, 0, 0, 0], move(Math.hypot(q, a), 0.3 * q, Math.sqrt(0.91) * q), move(Math.hypot(q, b), -0.3 * q, -Math.sqrt(0.91) * q), [Math.hypot(P, c), 0, 0, -P]];
};
const run = (ins, outs, E, angle = 1.1) => {
  const r = reactionOf(ins, outs);
  const m = [...ins, ...outs].map((c) => PARTICLES.find((q) => q.id === c.replace(/[~+-]$/, "")).mass);
  const p = ins.length === 2 ? collide(r, E, angle) : three(...m);
  const k = fitting(r, E ?? m[0]);
  const all = r.diagrams.map((d, i) => { // with the quark in the middle named, where a W leaves a choice
    const board = laidOut(r, i);
    const [[id, leg]] = board.joins.find((j) => j.every(([x]) => x.startsWith("v"))) ?? [[]];
    const tries = [{}, ...d.inner.flatMap((c) => [c, anti(c)]).map((c) => ({ [`${id}:${leg}`]: c }))].map((pins) => ({ ...board, pins }));
    return equationOf(tries.find((b) => solve(b) && read(b).index === i));
  });
  return { ins, outs, p, k: { ...k, run: undefined }, table: [...squared(r, p, k)], equations: all.map((e) => e.pieces), where: all.map((e) => e.where.map((w) => w.text)), kinds: r.diagrams.flatMap((d) => d.vertices), n: all.map((e) => [e.n, e.of]) };
};
console.log(JSON.stringify({
  ckm: CKM, particles: Object.fromEntries(PARTICLES.map((q) => [q.id, q])), terms: LAGRANGIAN, rules: Object.fromEntries(VERTICES.map((v) => [v.id, v.rule])),
  lone: VERTICES.flatMap((v) => (v.id === "ffW" ? [["u", "s~", "W-"], ["s", "u~", "W+"], ["ve", "e~", "W-"], ["e", "ve~", "W+"]] : v.id === "ffZ" ? [["u", "u~", "Z"], ["d", "d~", "Z"], ["ve", "ve~", "Z"], ["m", "m~", "Z"]] : v.legs[0] === "in" ? [["u", "u~", v.legs[2]], ["d", "d~", v.legs[2]]] : [v.lines[0]]).map((line) => { // one vertex, and all of its lines come in
    const board = { ports: [], joins: [], vertices: [{ id: "v", kind: v.id, x: 0.5, y: 0.5 }], pins: { "v:0": line[0], "v:1": line[1] } };
    return { id: v.id, line, pieces: equationOf(board, () => "in").pieces.map((q) => q.text) };
  })),
  runs: [
    run(["e", "e~"], ["m", "m~"], 80), run(["e", "e~"], ["e", "e~"], 95), run(["e", "e"], ["e", "e"], 70), run(["ve", "e"], ["ve", "e"], 60), run(["u", "u~"], ["d", "d~"], 40), run(["u", "s~"], ["c", "d~"], 40),
    run(["e", "A"], ["e", "A"], 0.002), run(["e", "e~"], ["A", "A"], 0.01), run(["e", "e~"], ["Z", "H"], 300), run(["t", "t~"], ["Z", "H"], 700), run(["e", "e~"], ["W-", "W+"], 240), run(["u", "c~"], ["W+", "W-"], 400),
    run(["u", "u~"], ["g", "g"], 30), run(["u", "g"], ["d", "W+"], 200), run(["t", "t~"], ["H", "H"], 600), run(["ve", "ve~"], ["Z", "Z"], 300), run(["W+", "W-"], ["Z", "Z"], 330), run(["W+", "W-"], ["A", "A"], 300),
    run(["W+", "W-"], ["A", "Z"], 320), run(["W+", "W+"], ["W+", "W+"], 400), run(["W+", "W-"], ["H", "H"], 500), run(["Z", "Z"], ["H", "H"], 500), run(["H", "H"], ["H", "H"], 400), run(["g", "g"], ["g", "g"], 100),
    run(["m"], ["vm", "e", "ve~"]), run(["b"], ["c", "m", "vm~"]), run(["t"], ["b", "l~", "vt"]), run(["b"], ["s", "u", "u~"]), run(["l~"], ["vt~", "u", "d~"]),
  ],
}));
"""
data = json.loads(subprocess.check_output(["node", "--input-type=module", "-e", js], cwd=root, text=True))
seen = set()
for it in data["runs"]:
    name = f"{' '.join(it['ins'])} → {' '.join(it['outs'])}"
    found = []
    share = 1
    for code in it["ins"]:
        q = data["particles"][code.rstrip("~+-")]
        share *= q["colours"] * (1 if q["kind"] in ("neutrino", "higgs") else 2 if q["spin"] == 0.5 or not q["mass"] else 3)
    for pieces, where, (n, of) in zip(it["equations"], it["where"], it["n"]):
        assert n == len(found) + 1 and of == len(it["equations"])
        w = World({**it, "where": where}, it["k"], data)
        w.ins = len(it["ins"])
        out = V(1)
        text = ""
        for q in pieces:
            if "text" in q:
                text += q["text"] + " "
                if text.count("[") > text.count("]"):
                    continue  # one factor in several pieces
                out = out * Reader(text, w).sum()
                text = ""
            else:
                assert "pre" not in q
                out = out * Reader(q["top"], w).sum() * V(1 / Reader(q["low"], w).sum().x)
        names = sorted(out.names)
        assert all(n[0] in "hk" for n in names), names
        found.append((names, out.x.transpose([out.names.index(n) for n in names]).ravel()))
    # A diagram without gluons keeps the colour of a quark as it is, and says so by its spinors.
    assert all(n == found[0][0] for n, _ in found), [n for n, _ in found]
    mine = np.array([[np.real(np.vdot(b, a)) for _, b in found] for _, a in found]) / share
    theirs = np.array(it["table"]).reshape(mine.shape)
    size = np.sqrt(np.outer(np.diag(mine), np.diag(mine))) + 1e-300
    off = np.max(np.abs(mine - theirs) / size)
    assert off < 1e-6, f"{name}: off by {off}\n{mine}\n{theirs}"
    seen |= set(it["kinds"])
    ok(f"{name}: {len(found)} equation{'s' * (len(found) > 1)}, to {off:.0e}")
assert seen == set(data["rules"]), set(data["rules"]) - seen
ok("and every one of the nineteen vertices is in there")

# --- the Lagrangian ---------------------------------------------------------------------------------------------------------------
# Every field is a sum of plane waves e^(−ipx) that come in, so ∂_μ is −i p_μ. A vertex is i times what is left of its term with each wave in it once, which is
# Σ (−1)^(n − |S|) ℒ(the waves in S) for a term with n fields. The propagator is i over what the free term leaves of two waves, p and −p.
FIELD = re.compile("|".join([
    r"∂(?P<how>[\^_])(?P<along>[α-ω])", r"(?P<dot1>W⁺|W⁻|A|Z)·(?P<dot2>W⁺|W⁻|A|Z)", r"(?P<strong>W⁺|W⁻|F|Z)(?P<s>[\^_])(?P<two>[α-ω]{2})", r"(?P<field>W⁺|W⁻|A|Z)(?P<at>[\^_])(?P<index>[α-ω])",
    r"G\^(?P<colour>[a-z])(?P<below>_?)(?P<gi>[α-ω])", r"(?P<row>ψ̄|ū|q̄)", r"(?P<column>ψ|q(?!̄)|d)", r"(?P<H>H)", r"(?P<free>T₃|Q|V|m(?!_))", r"(?P<power>[³⁴])",
]))


class Fields(World):
    """A term of the Lagrangian for the waves that are switched on: [(name of the field, momentum, wave, colour)], all indices up."""

    def __init__(self, waves_, k, data_, more=None):
        self.waves, self.k, self.d, self.more, self.slope = waves_, k, data_, more or {}, None

    def field(self, name, power=0):
        """The sum of the waves of this field, with its index up, each times −i p^μ for a derivative."""
        out = 0
        for n, p_, x, c in self.waves:
            if n == name:
                y = np.multiply.outer(x, c) if c is not None else np.asarray(x)
                out = out + (np.multiply.outer(-1j * p_, y) if power else y)
        size = ((4,) if power else ()) + {"H": (), "G": (4, 8), "ψ̄": (4,), "ψ": (4,)}.get(name, (4,))
        return out if isinstance(out, np.ndarray) else np.zeros(size, dtype=complex) + out

    def value(self, m):
        if m.re is TOKEN:
            return super().value(m)
        down = lambda x, axis: np.moveaxis(np.tensordot(eta, x, (1, axis)), 0, axis)
        slope, self.slope = self.slope, None
        if m["along"]:
            self.slope = (m["how"], m["along"])
            return V(1)
        if m["dot1"]:
            return V(self.field(m["dot1"]) @ eta @ self.field(m["dot2"]))
        if m["strong"]:
            x = self.field({"F": "A"}.get(m["strong"], m["strong"]), 1)
            x = x - x.T
            return V(down(down(x, 0), 1) if m["s"] == "_" else x, [(m["s"], i) for i in m["two"]])
        if m["row"] or m["column"]:
            return V(self.field("ψ̄" if m["row"] else "ψ"), ("R",) if m["row"] else ("L",))
        if m["free"]:
            return V(self.more[m["free"]])
        name = "H" if m["H"] else "G" if m["colour"] else m["field"]
        x = self.field(name, bool(slope))
        low = [] if slope is None else [slope]
        names = low + ([] if m["H"] else [("_" if (m["below"] if m["colour"] else m["at"] == "_") else "^", m["gi"] or m["index"])]) + ([("c", m["colour"])] if m["colour"] else [])
        for axis, n in enumerate(names):
            if n[0] == "_":
                x = down(x, axis)
        if slope and not m["H"] and slope[1] == names[1][1]:  # ∂^μ A_μ
            x, names = np.einsum("mm...->...", x), names[2:]
        return V(x, names)


class Term(Reader):
    """As before, with fields. What stands in a bracket with ² and has indices is multiplied by itself with the indices raised."""

    def __init__(self, text, world):
        self.w, self.t, self.i, at = world, [], 0, 0
        while at < len(text):
            m = FIELD.match(text, at) or TOKEN.match(text, at)
            assert m, f"cannot read {text[at:]!r} in {text!r}"
            if m.re is FIELD or not m["space"]:
                self.t.append(Shim(m))
            at = m.end()

    def term(self):
        out = V(1)
        while self.more() and not self.t[self.i]["close"] and self.t[self.i]["sign"] not in ("+", "−"):
            if self.t[self.i]["sign"] == "/":  # everything up to the next space is below: H³/2v
                self.i += 1
                below = self.atom()
                while self.more() and not self.t[self.i]["close"] and self.t[self.i].start() == self.t[self.i - 1].end():
                    below = below * self.atom()
                out = out * V(1 / below.x)
            else:
                out = out * self.atom()
        return out

    def atom(self):
        m = self.t[self.i]
        self.i += 1
        if m["open"]:
            out = self.sum()
            self.i += 1
        else:
            out = self.w.value(m.m)
        if self.more() and self.t[self.i]["power"]:
            out = V(out.x ** {"³": 3, "⁴": 4}[self.t[self.i]["power"]])
            self.i += 1
        elif self.more() and self.t[self.i]["sign"] == "²":
            up = out.x
            for axis, n in enumerate(out.names):
                if n[0] in "^_":
                    up = np.moveaxis(np.tensordot(eta, up, (1, axis)), 0, axis)
            out = V(np.sum(out.x * up))
            self.i += 1
        return out


class Shim:
    def __init__(self, m):
        self.m, self.re, self.start, self.end = m, m.re, m.start, m.end

    def __getitem__(self, k):
        return self.m[k] if k in self.re.groupindex else None


class Lone(World):
    """A single vertex, with any wave at all on each of its lines."""

    def __init__(self, p_, waves_, k, data_):
        self.p, self.waves, self.k, self.d = p_, waves_, k, data_

    def value(self, m):
        if m["spinor"]:
            n = int(m["of"].translate(SUB)[1:])
            _, _, x, c = self.waves[n - 1]
            row = len(m["spinor"]) > 1 or m["spinor"] == "ū"
            return V(np.multiply.outer(x, c), ("R", "r") if row else ("L", "l"))
        if m["wi"]:
            _, _, x, c = self.waves[int(m["wp"].translate(SUB)[1:]) - 1]
            return V(np.multiply.outer(eta @ x, c), (("_", m["wi"]), ("c", m["wc"]))) if m["wc"] else V(eta @ x, (("_", m["wi"]),))
        return super().value(m)


rng = np.random.default_rng(5)
some = lambda *size: rng.normal(size=size) + 1j * rng.normal(size=size)
K = data["runs"][10]["k"]
TERM = {t["id"]: t["term"] for t in data["terms"]}
assert len(TERM) == 25


def left(text, waves_, more):
    """What a term leaves with each of these waves in it once."""
    n = len(waves_)
    total = 0
    for on in product((0, 1), repeat=n):
        if any(on):
            it = Term(text, Fields([w for w, o in zip(waves_, on) if o], K, data, more)).sum()
            assert not it.names, it.names
            total = total + (-1) ** (n - sum(on)) * it.x
    return total


for it in data["lone"]:
    n = len(it["line"])
    ps = [rng.normal(size=4) for _ in range(n - 1)]
    ps.append(-sum(ps))
    matter = [data["particles"][c.rstrip("~+-")] for c in it["line"]]
    strong = it["id"] == "ffg"
    waves_ = []
    for c, q, p_ in zip(it["line"], matter, ps):
        if q["spin"] == 0.5:
            waves_.append(("ψ̄" if c.endswith("~") else "ψ", p_, some(4), some(3) if q["colours"] == 3 else some(1)))
        else:
            waves_.append(({"g": "G", "W+": "W⁺", "W-": "W⁻"}.get(c, c), p_, some(4) if q["spin"] else 1.0, some(8) if c == "g" else None))
    text = TERM[it["id"]]
    more = {}
    if matter[0]["spin"] == 0.5:
        more = {"Q": matter[0]["Q"], "T₃": matter[0]["T3"], "m": matter[0]["mass"]}
    if it["id"] == "ffW":
        assert text == "−(g/√2) V ū γ^μ P_L d W⁺_μ + h.c."
        up, down_ = sorted((c.rstrip("~") for c in it["line"][:2]), key=lambda c: -data["particles"][c]["T3"])
        re_, im = data["ckm"].get(up + down_, (1, 0))
        more["V"] = re_ + 1j * im if it["line"][0] == down_ else re_ - 1j * im
        text = "−(g/√2) V ū γ^μ P_L d W⁺_μ" if it["line"][0] == down_ else "−(g/√2) V ū γ^μ P_L d W⁻_μ"  # the other half: V* d̄ γ^μ P_L u W⁻_μ
    w = Lone({f"p{i + 1}": p_ for i, p_ in enumerate(ps)}, waves_, K, data)
    rule = V(1)
    whole = ""
    for q in it["pieces"]:
        whole += q + " "
        if whole.count("[") == whole.count("]"):
            rule = rule * Reader(whole, w).sum()
            whole = ""
    assert not rule.names, rule.names
    # Colours of matter: a term without T^a gives one factor for all of them
    flat = [(a, b, c, None if d is not None and a.startswith("ψ") else d) for a, b, c, d in waves_]
    if strong:
        ts = np.einsum("i,aij,j->a", waves_[1][3], T, waves_[0][3])
        flat[2] = ("G", ps[2], waves_[2][2], waves_[2][3])
        out = 1j * K["gs"] * np.einsum("i,ij,j->", waves_[1][2], np.einsum("m,mij->ij", eta @ waves_[2][2], G), waves_[0][2]) * (ts @ waves_[2][3])
        assert text == "g_s q̄ γ^μ T^a q G^a_μ"
    else:
        out = 1j * left(text, flat, more)
        if matter[0]["spin"] == 0.5:
            out = out * (waves_[0][3] @ waves_[1][3])
    assert abs(rule.x - out) < 1e-9 * abs(out), (it["id"], it["line"], rule.x, out)
ok(f"i times each of the nineteen terms is its rule, for {len(data['lone'])} choices of lines")

p_ = rng.normal(size=4)
p2 = p_ @ eta @ p_
unit = lambda i: np.eye(4)[i]
for name, field, other, lower in [("A", "A", "A", -1j * eta / p2), ("Z", "Z", "Z", None), ("W", "W⁺", "W⁻", None), ("g", "G", "G", -1j * eta / p2)]:
    m = data["particles"][name]["mass"]
    q = eta @ p_
    want = lower if lower is not None else -1j * (eta - np.outer(q, q) / m**2) / (p2 - m**2)
    c = np.eye(8)[3] if name == "g" else None
    kept = np.array([[left(TERM[name], [(field, p_, unit(i), c), (other, -p_, unit(j), c)], {}) for j in range(4)] for i in range(4)])
    # `unit` has its index up, so `kept` has both down, and what undoes it both up
    assert np.allclose(1j * np.linalg.inv(kept), eta @ want @ eta, rtol=1e-9), name
kept = left(TERM["H"], [("H", p_, 1.0, None), ("H", -p_, 1.0, None)], {})
assert abs(kept - (p2 - data["particles"]["H"]["mass"] ** 2)) < 1e-9 * abs(kept)
assert TERM["f"] == "ψ̄ (i γ^μ ∂_μ − m) ψ"
slash_ = np.einsum("m,mab->ab", eta @ p_, G)
assert np.allclose(1j * np.linalg.inv(slash_ - 0.7 * one4), 1j * (slash_ + 0.7 * one4) / (p2 - 0.49))
ok("and i over each free term is the propagator, in the gauges that the lab names")
print(f"{passed} passed")
