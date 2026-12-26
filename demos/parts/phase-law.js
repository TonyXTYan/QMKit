// What a turn of the phase makes of each term of the Lagrangian of a wave ψ, with ħ = 1. Each term is an exact polynomial in ψ, ψ*, their derivatives and the constants, and its change is
// worked out from it. A prime stands for the derivative along any one direction of space, and all directions go alike. The motion is in phase-field.js. Nothing here draws.

const { hypot } = Math;

// --- a little algebra ------------------------------------------------------------------------------------------------------------
// A polynomial is a Map from the powers of its symbols to a complex number. ψ and ψ* count as two symbols, as is usual, with dots and primes for their derivatives.
const nameOf = (p) => Object.keys(p).filter((s) => p[s]).sort().map((s) => `${s}^${p[s]}`).join(" ");
function gather(pieces) {
  const all = new Map();
  for (const [[re, im], p] of pieces) {
    const name = nameOf(p);
    const it = all.get(name) ?? { c: [0, 0], p };
    all.set(name, { c: [it.c[0] + re, it.c[1] + im], p });
  }
  return [...all.values()].filter(({ c }) => hypot(...c) > 1e-14).map(({ c, p }) => [c, p]);
}
const product = (...factors) => gather(factors.reduce((all, f) => all.flatMap(([[a, b], p]) => f.map(([[c, d], q]) => [[a * c - b * d, a * d + b * c], Object.fromEntries([...new Set([...Object.keys(p), ...Object.keys(q)])].map((s) => [s, (p[s] ?? 0) + (q[s] ?? 0)]))])), [[[1, 0], {}]]));
const add = (...all) => gather(all.flat());
const by = (poly, s) => gather(poly.filter(([, p]) => p[s]).map(([[a, b], p]) => [[a * p[s], b * p[s]], { ...p, [s]: p[s] - 1 }]));
const symbol = (s, re = 1, im = 0) => [[[re, im], { [s]: 1 }]];
const number = (re, im = 0) => [[[re, im], {}]];
export const same = (a, b) => add(a, product(number(-1), b)).length === 0;

// ψ and its derivatives are written W, W. and W'; those of ψ* are w, w. and w'; α' is the slope of α.
const [W, w, Wt, Wx, wx, A, q] = ["W", "w", "W.", "W'", "w'", "A", "q"].map((s) => symbol(s));
const over2m = [[[-0.5, 0], { m: -1 }]];
/** The terms of the Lagrangian. */
export const TERMS = ["time", "motion", "floor", "pairs"];
export function term(id, field) {
  if (id === "time") return product(number(0, 1), w, Wt);
  if (id === "floor") return product(number(-1), symbol("V"), w, W);
  if (id === "pairs") return product(number(-0.5), symbol("Δ"), add(product(W, W), product(w, w)));
  const D = field ? add(Wx, product(number(0, -1), q, A, W)) : Wx;
  const d = field ? add(wx, product(number(0, 1), q, A, w)) : wx;
  return product(over2m, d, D);
}
/** What a small change does to a term, one part for each thing that changes. Phases are turned back, by −α, so that the quantity is the number of particles and not its negative. */
const CHANGES = {
  all: (l) => [turned(l, false)],
  each: (l) => [turned(l, true), product(by(l, "A"), [[[-1, 0], { "α'": 1, q: -1 }]])], // the field goes along by α'/q
};
function turned(l, own) {
  const slope = (f, i) => (own ? product(number(0, i), symbol("α'"), f) : []);
  return add(
    product(by(l, "W"), number(0, -1), W), product(by(l, "W."), number(0, -1), Wt), product(by(l, "W'"), add(product(number(0, -1), Wx), slope(W, -1))),
    product(by(l, "w"), number(0, 1), w), product(by(l, "w'"), add(product(number(0, 1), wx), slope(w, 1))),
  );
}
/** The parts of a term's change that are not zero, and their sum. */
export function changeOf(which, id, field) {
  const parts = CHANGES[which](term(id, field)).filter((p) => p.length);
  return { parts, sum: add(...parts) };
}
const current = (field) => add(product([[[0, -0.5], { m: -1 }]], w, Wx), product([[[0, 0.5], { m: -1 }]], W, wx), field ? product([[[-1, 0], { m: -1 }]], q, A, w, W) : []); // Im ψ*(ψ' − iqAψ) / m
/** What stands on the sheet for each change that is not zero, with the polynomial that it means. tests/js/demos/symmetry.test.mjs holds the two against each other. */
export const WRITTEN = {
  all: { pairs: { words: "2Δ [Im] ψ²", lands: "2Δ ∫[Im] ψ² d²x", minus: true, means: () => product(number(0, 1), symbol("Δ"), add(product(W, W), product(number(-1), w, w))) } },
  each: { motion: { words: "∇α·j", lands: "∫∇α·j d²x", minus: false, means: (field) => product(symbol("α'"), current(field)) } },
};
