// Two masses, each in two places at once, that pull at each other: the phases of the four ways the pair can be, the entanglement they make, what a gas takes
// away, and what the measurements of it show. After Bose et al., Phys. Rev. Lett. 119, 240401 (2017), and Marletto and Vedral, 240402. SI units, plain numbers.

import { qm } from "../kit/qm.js";

const { PI, abs, cos, exp, hypot, max, min, sin, sinh, sqrt } = Math;
export const G = 6.6743e-11; // m³/(kg s²), CODATA 2022
export const HBAR = 1.054571817e-34;
const [LIGHT, BOLTZMANN, HELIUM] = [299792458, 1.380649e-23, 6.6464731e-27];

/** The four ways, first where A is and then where B is, each on its own left (0) or right (1). */
export const WAYS = [[0, 0], [0, 1], [1, 0], [1, 1]];
export const radius = (mass, density) => ((3 * mass) / (4 * PI * density)) ** (1 / 3);

/** How far A is from B in each of the ways. In line, `gap` is from A's right place to B's left one; side by side, between two places that face each other. */
export const distances = ({ layout, split, gap }) => (layout === "line"
  ? [gap + split, gap + 2 * split, gap, gap + split]
  : [gap, hypot(gap, split), hypot(gap, split), gap]);

/** How fast gravity turns the phase of a pair at a distance r, in radians a second: −U/ħ. */
export const pull = (mass, r) => (G * mass * mass) / (HBAR * r);
/** The same for the Casimir–Polder attraction of two small spheres far apart, U = −(23ħc/4π) ((ε−1)/(ε+2))² R⁶/r⁷. */
export const casimir = (size, eps, r) => ((23 * LIGHT) / (4 * PI)) * ((eps - 1) / (eps + 2)) ** 2 * (size ** 6 / r ** 7);
/** The part of four phases that neither mass has by itself. Only this one entangles. */
export const joint = ([ll, lr, rl, rr]) => ll + rr - lr - rl;
/** The four phases without that part: what is left are a phase for A's place and one for B's. */
export const apart = (phases) => phases.map((phase, k) => phase - (joint(phases) / 4) * (k === 0 || k === 3 ? 1 : -1));

/**
 * How often an atom of a thin helium gas hits a sphere, a second: n v̄ · 2πR², twice the sphere's outline, because the wave that goes past bends too. Its wavelength is far
 * shorter than any split here, so a single hit tells where the mass is and takes the coherence between its two places.
 */
export const hits = ({ pressure, temperature, size }) => (8 * PI * size * size * pressure) / sqrt(2 * PI * HELIUM * BOLTZMANN * temperature);

/** The density matrix of the pair, in the order of WAYS, with `keep` the share of its coherence that each mass still has. */
export function pairOf(phases, keep) {
  const rho = { n: 4, re: new Float64Array(16), im: new Float64Array(16) };
  WAYS.forEach(([a, b], i) => WAYS.forEach(([c, d], j) => {
    const size = 0.25 * (a === c ? 1 : keep) * (b === d ? 1 : keep);
    rho.re[4 * i + j] = size * cos(phases[i] - phases[j]);
    rho.im[4 * i + j] = size * sin(phases[i] - phases[j]);
  }));
  return rho;
}
/** Twice the size of the negative eigenvalue that the matrix has once B's half is transposed: 0 without entanglement and 1 at most. It is the concurrence for these states. */
export function entanglement({ re, im }) {
  const turned = { n: 4, re: new Float64Array(16), im: new Float64Array(16) };
  WAYS.forEach(([a, b], i) => WAYS.forEach(([c, d], j) => {
    const from = 4 * (2 * a + d) + 2 * c + b;
    turned.re[4 * i + j] = re[from];
    turned.im[4 * i + j] = im[from];
  }));
  return max(0, -2 * min(...qm.matrix.eigh(turned).values));
}
/** The same in closed form, for an entangling phase and the coherence that is kept. */
export const known = (phase, keep) => max(0, keep * abs(sin(phase / 2)) - (1 - keep * keep) / 2);
/** Whether there is any: |sin(Φ/2)| > sinh(γt), with keep = exp(−γt). So Φ has to grow faster than 2γ from the start, or never makes it. */
export const entangles = (phase, lost) => abs(sin(phase / 2)) > sinh(lost);

// --- what is measured. Each mass comes back together, and its spin has kept where it was: Z tells the place, and X and Y, or any phase between them, the fringes. ------
const [RE, IM] = [0, 1];
const PAULI = { I: [[[1, 0], [0, 0]], [[0, 0], [1, 0]]], X: [[[0, 0], [1, 0]], [[1, 0], [0, 0]]], Y: [[[0, 0], [0, -1]], [[0, 1], [0, 0]]], Z: [[[1, 0], [0, 0]], [[0, 0], [-1, 0]]] };
/** The mean of a product such as "YZ", A's part first. */
export function mean({ re, im }, [first, second]) {
  let sum = 0;
  WAYS.forEach(([a, b], i) => WAYS.forEach(([c, d], j) => {
    const [p, q] = [PAULI[first][c][a], PAULI[second][d][b]];
    sum += re[4 * i + j] * (p[RE] * q[RE] - p[IM] * q[IM]) - im[4 * i + j] * (p[RE] * q[IM] + p[IM] * q[RE]);
  }));
  return sum;
}
/** The chances of A's two exits together with B's two answers to `other`, once A's fringe is moved by `turn`: [++, +−, −+, −−]. */
export function chances(rho, turn, other) {
  const along = (b) => cos(turn) * mean(rho, `X${b}`) + sin(turn) * mean(rho, `Y${b}`);
  const [a, b, both] = [along("I"), mean(rho, `I${other}`), along(other)];
  return [1 + a + b + both, 1 + a - b - both, 1 - a + b - both, 1 - a - b + both].map((v) => max(v / 4, 0));
}
/** The three products that the witness of Chevalier, Paige and Kim adds up (Phys. Rev. A 102, 022428). No state without entanglement gets 1 − XX ∓ (YZ + ZY) below 0. */
export const WITNESS = ["XX", "YZ", "ZY"];
export const witness = ([xx, yz, zy], side) => 1 - xx - side * (yz + zy);
/** The largest S of a Bell test that the state allows, over all settings (Horodecki 1995). */
export function bell(rho) {
  const T = ["X", "Y", "Z"].map((a) => ["X", "Y", "Z"].map((b) => mean(rho, a + b)));
  const U = { n: 3, re: new Float64Array(9), im: new Float64Array(9) };
  for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) U.re[3 * i + j] = T.reduce((s, row) => s + row[i] * row[j], 0);
  const [, second, first] = qm.matrix.eigh(U).values;
  return 2 * sqrt(max(first + second, 0));
}
/** What gas is left of the coherence after a time. */
export const kept = (rate, time) => exp(-rate * time);

// --- two pictures of it ------------------------------------------------------------------------------------------------------------------
/** The amplitude that both masses leave by their upper exits, with a phase set at A and one at B, before anything is lost: [re, im]. */
export const amplitude = (phase, a, b) => {
  const [together, against] = [cos((a + b) / 2) / 2, cos((a - b) / 2) / 2];
  return [cos(phase / 4) * (together + against), sin(phase / 4) * (together - against)];
};
/** The chance of the same, with what is left of the coherence. */
export const both = (phase, keep, a, b) => (1 + keep * cos(phase / 2) * (cos(a) + cos(b)) + keep * keep * cos(a) * cos(b)) / 4;

/**
 * What stands in the way for two masses that come as near as `gap`, if gravity is a quantum link: `"touch"`, `"casimir"` where that force adds more than a tenth to what gravity does,
 * `"gas"` where coherence goes faster than gravity alone could entangle them, or null. `time` is how long gravity alone would take to
 * entangle them fully if nothing were lost, and `rate` and `lost` are what `most` needs to say how far it gets.
 */
export function verdict({ layout, split, gap, mass, density, eps, near, pressure, temperature, loss }) {
  const size = radius(mass, density);
  const r = distances({ layout, split, gap });
  const falls = abs(joint(r.map((v) => pull(mass, v))));
  const lost = hits({ pressure, temperature, size }) + loss;
  // Casimir comes before the gas: where that force is strong it can entangle the pair however fast the gas is, so "never" would be wrong there.
  const why = gap < 2.5 * size ? "touch" : near && abs(joint(r.map((v) => casimir(size, eps, v)))) > falls / 10 ? "casimir" : lost >= falls / 2 ? "gas" : null;
  return { why, time: PI / falls, rate: falls, lost };
}
/** The most entanglement that a phase growing at `rate` reaches against a loss of coherence `lost`, and when: `{ value, time }`. */
export function most(rate, lost) {
  // The loss takes ever more, so the best comes before the phase is at π. There the curve has one top, which halving the stretch between a rise and a fall finds.
  const slope = (t) => exp(-lost * t) * ((rate / 2) * cos((rate * t) / 2) - lost * sin((rate * t) / 2)) - lost * exp(-2 * lost * t);
  let [low, high] = [0, PI / rate];
  if (lost >= rate / 2) return { value: 0, time: 0 };
  for (let i = 0; i < 60; i++) {
    const mid = (low + high) / 2;
    if (slope(mid) > 0) low = mid;
    else high = mid;
  }
  return { value: known(rate * low, exp(-lost * low)), time: low };
}
