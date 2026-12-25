// What the Standard Model lab works out by formula, because it is a loop or has quarks at the end: the electric charge that runs, the electron's magnetic moment, hadrons from
// e⁻e⁺, and the decays of the Higgs. Everything else comes from the diagrams in feynman.js. ħ = c = 1, GeV.

import { ALPHA, GF, MH, MW, MZ, PB, S2_EFF, particle, strong } from "./standard-model.js";
import { gauss } from "./feynman.js";

const { PI, abs, asin, atan, log, max, sqrt } = Math;

// --- the charge that runs -------------------------------------------------------------------------------------------------------
/** By how much a loop of one fermion of charge 1 weakens the photon's line, Δα(q²) of on-shell QED at one loop. `q2` can be negative, as in scattering, or positive. */
export function loop(q2, m) {
  if (!q2) return 0;
  const z = (4 * m * m) / q2;
  if (abs(z) > 400) return ((-ALPHA * q2) / (15 * PI * m * m)) * (1 + (3 * q2) / (28 * m * m)); // the start of its series, where the rest loses its digits
  if (z > 1) {
    const r = sqrt(z - 1);
    return (ALPHA / (3 * PI)) * (-5 / 3 - z + (2 + z) * r * atan(1 / r));
  }
  const r = sqrt(1 - z);
  return (ALPHA / (3 * PI)) * (-5 / 3 - z + (1 + z / 2) * r * log(abs((r + 1) / (r - 1))));
}
/**
 * What quarks add cannot be worked out from diagrams, because at low energy they are hadrons. It is taken from measured e⁻e⁺ → hadrons: the shares of six stretches of energy
 * at the mass of the Z (Burkhardt and Pietrzyk, Phys. Rev. D 84, 037502, table I), each put at one place, and a steady rate above 12 GeV.
 */
const HADRONS = [[0.77, 0.00349], [2.6, 0.00184], [1.5, 0.00156], [3.2, 0.00371], [5.9, 0.00183], [9.2, 0.00304]];
const ABOVE = [12, 0.01203];
export function hadronic(Q) {
  const far = (at, q) => (q * q) / (q * q + at * at);
  const [from, share] = ABOVE;
  return HADRONS.reduce((s, [at, v]) => s + (v * far(at, Q)) / far(at, MZ), 0) + (share * Math.log1p((Q / from) ** 2)) / Math.log1p((MZ / from) ** 2);
}
export const RUNNERS = [["e", "electrons"], ["m", "muons"], ["l", "taus"], ["quarks", "quarks"]];
/** Each kind's part of Δα for a photon that carries Q, as in scattering. */
export const shifts = (Q) => RUNNERS.map(([id]) => (id === "quarks" ? hadronic(Q) : loop(-Q * Q, particle(id).mass)));
/** The strength of electricity at Q, with the loops that are `on`. */
export function alphaAt(Q, on = null) {
  const sum = shifts(Q).reduce((s, v, i) => s + (!on || on[i] ? v : 0), 0);
  return ALPHA / (1 - sum);
}
/** The factor that this puts on e² at a photon's line. */
export const running = (q2) => alphaAt(sqrt(abs(q2))) / ALPHA;

// --- the electron's magnetic moment ---------------------------------------------------------------------------------------------
/**
 * a = (g − 2)/2 in powers of α/π, one more loop each time, and how many diagrams each stands for. The first is Schwinger's ½. The second and third are known as formulas,
 * the fourth to over a thousand digits, and the fifth, done by computer, is Volkov's of 2024 (arXiv:2404.00649).
 * The older 6.737 was found to be off, and its authors corrected it a few months later (arXiv:2412.06473).
 */
export const MOMENT = [[0.5, 1], [-0.328478965579, 7], [1.181241456587, 72], [-1.912245764926, 891], [5.891, 12672]];
/** Loops of muons and taus, 2.75 × 10⁻¹², of hadrons, 1.69, and the weak force, 0.03. */
export const REST = 4.47e-12;
/** Measured in a Penning trap (Fan and others, Phys. Rev. Lett. 130, 071801, 2023), and its error. */
export const MEASURED = [0.00115965218059, 1.3e-13];
export const moment = (loops) => MOMENT.slice(0, loops).reduce((s, [c], i) => s + c * (ALPHA / PI) ** (i + 1), 0) + (loops >= 4 ? REST : 0);

// --- hadrons --------------------------------------------------------------------------------------------------------------------
/** The energy at which each quark first makes hadrons: twice the lightest meson that has it, but twice its own mass for the top, which decays before it can bind. */
const OPENS = { u: 0.28, d: 0.28, s: 0.99, c: 3.73, b: 10.56, t: 345.2 };
const near = (T3, Q) => [T3 - Q * S2_EFF, -Q * S2_EFF];
/** σ(e⁻e⁺ → f f̄) through γ and Z in picobarns, from the four combinations of handedness, without the masses. The same comes out of the diagrams. */
export function pairs(E, id, { photon = true, Z = true } = {}) {
  const f = particle(id);
  const s = E * E;
  const e2 = 4 * PI * (photon ? alphaAt(E) : 0);
  const gz2 = 4 * Math.SQRT2 * GF * MZ * MZ * (Z ? 1 : 0);
  const a = s - MZ * MZ;
  const b = MZ * particle("Z").width;
  const [re, im] = [(s * a) / (a * a + b * b), (-s * b) / (a * a + b * b)];
  let sum = 0;
  for (const l of near(-1 / 2, -1)) for (const r of near(f.T3, f.Q)) sum += (-e2 * f.Q + gz2 * l * r * re) ** 2 + (gz2 * l * r * im) ** 2;
  return (f.colours * sum * PB) / (48 * PI * s);
}
/** The hadrons for each pair of muons, R, quark by quark, with what the strong force adds. */
export function hadrons(E, which) {
  const open = Object.keys(OPENS).filter((id) => E > OPENS[id]);
  const a = strong(E) / PI;
  const more = 1 + a + 1.409 * a * a - 12.8 * a ** 3;
  const muons = pairs(E, "m", which);
  if (!(muons > 0)) return { open, more, parts: open.map(() => 0), R: null, muons: 0 };
  const parts = open.map((id) => (more * pairs(E, id, which)) / muons);
  return { open, more, parts, R: parts.reduce((s, v) => s + v, 0), muons };
}

// --- decays of the Higgs --------------------------------------------------------------------------------------------------------
/** The mass that a quark shows at a higher scale, four loops of running in their usual short form. */
export function runs(id, mu) {
  const short = { 4: [25 / 6, 12 / 25, 1.01413, 1.38921], 5: [23 / 6, 12 / 23, 1.17549, 1.50071] };
  const c = (scale, nf) => {
    const [b, p, x1, x2] = short[nf];
    const x = strong(scale) / PI;
    return (b * x) ** p * (1 + x1 * x + x2 * x * x);
  };
  const m = particle(id).mass;
  const mb = particle("b").mass;
  if (id === "b") return (m * c(mu, 5)) / c(m, 5);
  return (((m * c(mb, 4)) / c(m, 4)) * c(mu, 5)) / c(mb, 5);
}
/** Into a pair of fermions, GeV. */
export function toFermions(id, M = MH) {
  const f = particle(id);
  const a = strong(M) / PI;
  const [m, more] = f.colours === 3 ? [runs(id, M), 1 + 5.67 * a + 29.14 * a * a + 41.76 * a ** 3] : [f.mass, 1];
  const v2 = 1 - (4 * m * m) / (M * M);
  return v2 > 0 ? ((f.colours * GF * M * m * m) / (4 * Math.SQRT2 * PI)) * v2 ** 1.5 * more : 0;
}
/** Into two W or two Z, one or both of which may be lighter than usual for as long as they last. */
export function toBosons(id, M = MH, points = 10) {
  const { mass: m, width: g } = particle(id);
  const { x, w } = gauss(points);
  // Even steps in the angle of the Breit–Wigner curve, piece by piece: below its peak, on it and above it, and where the other boson stops having room for its own peak.
  const angle = (s) => atan((s - m * m) / (m * g));
  const over = (top, f) => {
    const cuts = [0, m * m - 12 * m * g, m * m, m * m + 12 * m * g, (M - m) ** 2, top].filter((v) => v >= 0 && v <= top).sort((a, b) => a - b).map(angle);
    let sum = 0;
    for (let k = 1; k < cuts.length; k++) {
      const [mid, wide] = [(cuts[k] + cuts[k - 1]) / 2, (cuts[k] - cuts[k - 1]) / 2];
      if (wide > 0) for (let i = 0; i < points; i++) sum += wide * w[i] * f(m * m + m * g * Math.tan(mid + wide * x[i]));
    }
    return sum;
  };
  const both = over(M * M, (s1) => over((M - sqrt(max(s1, 0))) ** 2, (s2) => {
    const l = (1 - s1 / (M * M) - s2 / (M * M)) ** 2 - (4 * s1 * s2) / M ** 4;
    return l > 0 ? sqrt(l) * (l + (12 * s1 * s2) / M ** 4) : 0;
  }));
  return ((id === "W" ? 2 : 1) * GF * M ** 3 * both) / (16 * Math.SQRT2 * PI ** 3);
}
/** f(τ) of the triangle, with τ = M²/4m² of what goes round, as [re, im]. Above τ = 1 the loop can fall apart into real particles. */
function triangle(tau) {
  if (tau <= 1) return [asin(sqrt(tau)) ** 2, 0];
  const r = sqrt(1 - 1 / tau);
  const l = log((1 + r) / (1 - r));
  return [-(l * l - PI * PI) / 4, (l * PI) / 2];
}
/** The amplitude of a loop of spin ½, 4/3 for a very heavy one, and of W bosons, −7 (Djouadi, Phys. Rept. 457, 1). */
export function half(tau) {
  const [re, im] = triangle(tau);
  return [(2 * (tau + (tau - 1) * re)) / tau ** 2, (2 * (tau - 1) * im) / tau ** 2];
}
export function one(tau) {
  const [re, im] = triangle(tau);
  return [-(2 * tau * tau + 3 * tau + 3 * (2 * tau - 1) * re) / tau ** 2, (-3 * (2 * tau - 1) * im) / tau ** 2];
}
export const LOOPS = [["W", "W"], ["t", "t"], ["b", "b"], ["l", "τ"]];
/** The arrows of H → γγ, one for each thing that can go round. */
export const lightLoops = (M = MH) => LOOPS.map(([id]) => {
  if (id === "W") return one((M / (2 * MW)) ** 2);
  const f = particle(id);
  const m = id === "b" ? 4.8 : f.mass; // in a loop a b counts with the mass it has when on its own
  return half((M / (2 * m)) ** 2).map((v) => v * f.colours * f.Q * f.Q);
});
export function toPhotons(M = MH, on = null) {
  const [re, im] = lightLoops(M).reduce((s, a, i) => (!on || on[i] ? [s[0] + a[0], s[1] + a[1]] : s), [0, 0]);
  return ((GF * ALPHA ** 2 * M ** 3) / (128 * Math.SQRT2 * PI ** 3)) * (re * re + im * im);
}
export function toGluons(M = MH) {
  const a = strong(M) / PI;
  const [re, im] = [["t", particle("t").mass], ["b", 4.8]].reduce((s, [, m]) => half((M / (2 * m)) ** 2).map((v, i) => s[i] + 0.75 * v), [0, 0]);
  return ((GF * (a * PI) ** 2 * M ** 3) / (36 * Math.SQRT2 * PI ** 3)) * (re * re + im * im) * (1 + 17.917 * a + 153 * a * a + 467.7 * a ** 3);
}
export const DECAYS = [
  ["bb", "b b̄", (M) => toFermions("b", M)], ["WW", "W W", (M) => toBosons("W", M)], ["gg", "g g", toGluons], ["ll", "τ τ", (M) => toFermions("l", M)],
  ["cc", "c c̄", (M) => toFermions("c", M)], ["ZZ", "Z Z", (M) => toBosons("Z", M)], ["AA", "γ γ", (M) => toPhotons(M)],
];
/** All of these widths in GeV, and their sum. */
export function decays(M = MH) {
  const parts = DECAYS.map(([, , f]) => f(M));
  return { parts, sum: parts.reduce((s, v) => max(0, v) + s, 0) };
}
