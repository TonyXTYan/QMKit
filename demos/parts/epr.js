// The pairs of the argument of Einstein, Podolsky and Rosen, with position and momentum: how sharply a reading on particle I tells of particle II,
// and a run of pairs. docs/epr.md derives it. ħ is 1, and lengths are in any unit, so momenta are in ħ over that unit.

import { qm } from "../kit/qm.js";

/** Δx·Δp of one particle is never below this for any wave function: ħ/2. */
export const LEAST = 0.5;
/** For pairs that are not entangled: how far their common place is spread. */
const SPREAD = 2;
/** What happens to the pair n, from n to n + 1 on the clock: when I is measured, and when II is. */
export const PASS = { first: 0.4, second: 0.74 };
/** The momentum's part of a pair is the position's with other numbers, so both go by the same names. */
export const BOTH = ["x", "p"];
const other = (of) => (of === "x" ? "p" : "x");

/**
 * What the readings on a pair tell, for x and p each: `size`, the spread of one particle's; `slope`, what II's should be for each unit of what I's was found
 * to be; `left`, how far II's then still strays from that. `true` are the same without the detectors' error, and in it `known` is how wide II itself is
 * after a reading on I that has its error: what is not measured has none. `product` is Δx·Δp of the two predictions.
 * `dx` is the spread of x₂ − x₁ − x₀, `dp` that of p₁ + p₂, and `error` that of each reading.
 */
export function pair({ source = "entangled", dx, dp, error = 0 }) {
  const made = source === "entangled" ? qm.ghost.entangled({ delta: dx, spread: 1 / (2 * dp) }) : qm.ghost.classical({ delta: dx, spread: SPREAD });
  const out = {};
  BOTH.forEach((of, i) => {
    const [{ var: v, cov }] = made.parts(["position", "momentum"][i]);
    const read = v + error * error;
    out[of] = {
      size: Math.sqrt(read), slope: cov / read, left: Math.sqrt(read - (cov * cov) / read),
      true: { size: Math.sqrt(v), slope: cov / v, left: Math.sqrt(v - (cov * cov) / v), known: Math.sqrt(v - (cov * cov) / read) },
    };
  });
  return { ...out, error, product: out.x.left * out.p.left, apart: made.product };
}

/** Two independent numbers from the bell curve of width 1, from two that are even between 0 and 1. */
const normals = (random) => {
  const r = Math.sqrt(-2 * Math.log(1 - random()));
  const a = 2 * Math.PI * random();
  return [r * Math.cos(a), r * Math.sin(a)];
};

const KEPT = 300; // pairs of each kind that a chart shows

/**
 * Pairs, one after the other. Of each, I is measured first and II later, and the question put to either is settled only then. The results are drawn as quantum
 * mechanics has them. Because the Wigner function of these pairs is nowhere negative, they are also what one gets if every pair sets out with x and p for both
 * and a detector only reads them: `values` are such numbers, and `results` are read off them, so both stories have the same results.
 */
export class Pairs {
  t = 0;
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.state = pair(params);
    this.error = params.error ?? 0;
    this.ask(params);
    this.tally = { x: { n: 0, sum: 0 }, p: { n: 0, sum: 0 } }; // of the pairs whose II was asked the same: how far off the predictions were, squared
    this.crossed = 0; // pairs whose II was asked the other thing
    this.recent = { x: [], p: [] };
    this.done = null;
    this.#next(0);
  }
  /** What will be measured from now on. A pair in flight is asked by the setting that stands when it gets there. */
  ask({ measure, check, every = 1 }) {
    Object.assign(this, { measure, check, every });
  }
  #next(n) {
    // As many random numbers for each pair, whatever is measured, so that a change of mind leaves the later pairs as they are.
    const { random, state, error } = this;
    const [[a, b], [c, d], [e, f]] = [normals(random), normals(random), normals(random)];
    const values = {};
    [["x", a, b], ["p", c, d]].forEach(([of, u, v]) => {
      const { size, slope, left } = state[of].true;
      values[of] = [size * u, slope * size * u + left * v];
    });
    this.now = { n, values, off: [error * e, error * f], coin: random() < 0.5 ? "x" : "p", first: null, second: null };
  }
  #measure() {
    const { now, state } = this;
    if (!now.first) {
      const of = this.measure === "chance" ? now.coin : this.measure;
      const value = now.values[of][0] + now.off[0];
      now.first = { of, value, told: state[of].slope * value };
      return;
    }
    const of = this.check === "other" ? other(now.first.of) : now.first.of;
    const value = now.values[of][1] + now.off[1];
    now.second = { of, value };
    if (of === now.first.of) {
      const { tally: { [of]: tally }, recent: { [of]: recent } } = this;
      tally.n++;
      tally.sum += (value - now.first.told) ** 2;
      recent.push([now.first.value, value]);
      if (recent.length > KEPT) recent.shift();
    } else this.crossed++;
    if (now.n % this.every === 0) this.done = now;
  }
  /** Its clock counts pairs. */
  advance(by) {
    this.t += by;
    for (;;) {
      const { now } = this;
      const next = now.n + (now.second ? 1 : now.first ? PASS.second : PASS.first);
      if (next > this.t + 1e-9) return;
      if (now.second) this.#next(now.n + 1);
      else this.#measure();
    }
  }
  frame() {
    const { t, now, done, every, tally, crossed, recent, state } = this;
    // With many pairs a second, one that is over stands for a while.
    const shown = every > 1 && done ? done : now;
    const found = Object.fromEntries(BOTH.map((of) => [of, { n: tally[of].n, left: tally[of].n ? Math.sqrt(tally[of].sum / tally[of].n) : null }]));
    const product = tally.x.n && tally.p.n ? found.x.left * found.p.left : null;
    return {
      t, going: shown === now ? Math.min(Math.max(t - now.n, 0), 1) : 1, standing: shown !== now, state, found, crossed, counted: tally.x.n + tally.p.n + crossed,
      product, sigma: product && product * Math.sqrt(1 / (2 * tally.x.n) + 1 / (2 * tally.p.n)),
      pair: { ...shown }, recent: { x: recent.x.slice(), p: recent.p.slice() },
    };
  }
}
