// Continuous spontaneous localisation (CSL): how fast a superposition of one body in two places loses its fringes, and what experiments
// leave of the model's two numbers, the rate λ and the length r_C. SI units, and masses in atomic mass units.
//
// CSL adds to the Schrödinger equation a noise that is coupled to the smeared mass density. For the density matrix that means
//
//     dρ/dt = −i/ħ [H, ρ] − λ/(2 π^{3/2} r_C³ u²) ∫ d³z [M(z), [M(z), ρ]],     M(z) = Σ mₙ exp(−(z − xₙ)²/2r_C²).
//
// A body in two places Δ apart then loses its coherence at a rate Γ(Δ), and one on a spring feels a random force of strength ħ²η.
// Both are worked out here for solid bodies, from their size and density. The atoms inside are smeared out, which is right for r_C well over 1 nm.

import { gauss } from "./billiard.js";

const { PI, abs, exp, expm1, hypot, log, max, min, sqrt } = Math;
export const U = 1.66053906892e-27; // kg
const HBAR = 1.054571817e-34; // J s
const ELECTRON = 5.48579909e-4; // u
const KB = 1.380649e-23;
const ROOT = sqrt(PI);

/** The error function, by a sum in which nothing cancels. */
export function erf(x) {
  const a = abs(x);
  if (a >= 6) return Math.sign(x);
  let term = a;
  let sum = a;
  for (let n = 1; term > 1e-17 * sum; n++) sum += term *= (2 * a * a) / (2 * n + 1);
  return Math.sign(x) * min((2 / ROOT) * exp(-a * a) * sum, 1);
}
/** exp(x²) erfc(x) for x ≥ 0: from the integral of exp(−x²t²)/(1 + t²), which neither overflows nor cancels. */
export function erfcx(x) {
  if (x < 2) return exp(x * x) * (1 - erf(x));
  let down = 0; // Laplace's continued fraction
  for (let k = 60; k > 0; k--) down = k / 2 / (x + down);
  return 1 / (ROOT * (x + down));
}

// --- a body in two places -----------------------------------------------------------------------------------------------------------------
/** The radius in metres of a ball of this mass, in u, and density, in kg/m³. */
export const radiusOf = (mass, density) => ((3 * mass * U) / (4 * PI * density)) ** (1 / 3);

const FINE = gauss(20);
const QUICK = gauss(10); // for curves and means, good to about a part in 10⁵
function integral(from, to, f, rule = FINE) {
  let sum = 0;
  if (to > from) for (const [x, w] of rule) sum += w * f(from + (to - from) * x);
  return sum * (to - from);
}
/** ln(sinh z / z) */
const lnSinhc = (z) => (z < 0.02 ? (z * z) / 6 - z ** 4 / 180 : z + log(-expm1(-2 * z) / (2 * z)));
/**
 * Γ(Δ)/(λ m²) for a solid ball: the chance-like factor that is 1 for a point in two places far apart. It is ∫ p(s) [g(s) − g(s − Δ)] d³s, where p is how
 * often two points of the ball are s apart and g = exp(−s²/4r_C²) how much of the noise they share.
 */
export function share(apart, radius, rc, rule = FINE) {
  const along = (from, to, f) => integral(from, to, f, rule);
  const [a, d] = [radius / rc, apart / rc]; // everything in units of r_C
  if (d === 0) return 0;
  if (a < 1e-4) return -expm1((-d * d) / 4);
  const p = (s) => { // 4πs² p(s), for 0 < s < 2a
    const x = s / a;
    return (3 * x * x * (1 - 0.75 * x + x ** 3 / 16)) / a;
  };
  if (d < 0.3) { // the two differ by little, so their difference is taken first
    const f = (s) => -p(s) * exp((-s * s) / 4) * expm1((-d * d) / 4 + lnSinhc((s * d) / 2));
    const end = min(2 * a, 13);
    return along(0, end / 3, f) + along(end / 3, (2 * end) / 3, f) + along((2 * end) / 3, end, f);
  }
  const self = (s) => p(s) * exp((-s * s) / 4);
  const other = (s) => (p(s) * (exp(-((s - d) ** 2) / 4) - exp(-((s + d) ** 2) / 4))) / (s * d);
  const cut = (from, to, f) => {
    const [x, y] = [max(from, 0), min(to, 2 * a)];
    return along(x, (x + y) / 2, f) + along((x + y) / 2, y, f);
  };
  return cut(0, 4, self) + cut(4, 13, self) - cut(d - 13, d - 4, other) - cut(d - 4, d, other) - cut(d, d + 4, other) - cut(d + 4, d + 13, other);
}
/**
 * The mean of `share` over a flight in which the two places move apart evenly, up to `apart`, and together again: the two arms of an interferometer. For a point it
 * is 1 − (√π/2) erf(x)/x with x = Δ/2r_C.
 */
export function meanShare(apart, radius, rc) {
  if (radius / rc < 1e-4) {
    const x = apart / (2 * rc);
    return x < 0.05 ? x * x * (1 / 3 - x * x * (1 / 10 - (x * x) / 42)) : 1 - (ROOT * erf(x)) / (2 * x);
  }
  // It climbs over about r_C, then over the size of the ball, and past that it stays.
  const flat = 2 * radius + 13 * rc;
  const stops = [0, 3 * rc, 3 * rc + radius / 2, flat].map((v) => min(v, apart));
  let sum = 0;
  for (let i = 0; i < 3; i++) sum += integral(stops[i], stops[i + 1], (d) => share(d, radius, rc, QUICK), QUICK);
  return (sum + max(apart - flat, 0) * share(max(apart, flat), radius, rc, QUICK)) / apart;
}
/**
 * What the collapse takes from the fringes, −ln of the contrast, for a ball of `mass` u and `density` kg/m³ that is in two places up to `apart` for `time` seconds in all,
 * per unit of λ. The contrast is exp(−λ · this).
 */
export const perRate = ({ mass, density, apart, time, rc }) => mass * mass * time * meanShare(apart, radiusOf(mass, density), rc);

/** Collisions a second with what gas is left, of nitrogen at 300 K, for a ball of this radius: each one tells where it was. `pressure` in mbar. */
export function collisions(radius, pressure, { gas = 28.0134, kelvin = 300 } = {}) {
  const speed = sqrt((8 * KB * kelvin) / (PI * gas * U));
  return (16 * PI * sqrt(2 * PI) * 100 * pressure * radius ** 2) / (sqrt(3) * speed * gas * U);
}

// --- a body that is shaken ----------------------------------------------------------------------------------------------------------------
/** ∫∫ exp(−(y − y′)²/4r²) over a length L twice: how much of the noise on a face pulls together. */
const face = (L, r) => 2 * r * (ROOT * L * erf(L / (2 * r)) + 2 * r * expm1(-(L * L) / (4 * r * r)));
/**
 * η/λ of the random force on a stack of plates along its axis: ħ²η is the strength of the force's noise, ⟨F(t)F(t′)⟩ = ħ²η δ(t − t′). The noise only pulls where the density
 * changes, so it is a sum over the faces: `steps` lists each one's place in metres and the step in density there, in kg/m³. The plates are `sides[0]` by `sides[1]`.
 */
export function shaking(steps, sides, rc) {
  let sum = 0;
  for (const [x, a] of steps) for (const [y, b] of steps) sum += a * b * exp(-((x - y) ** 2) / (4 * rc * rc));
  return (sum * face(sides[0], rc) * face(sides[1], rc)) / U ** 2;
}
/** η of the torque on a cube about an axis through its middle against that of the force on it, times the side squared (arXiv:2501.08971, eq. 11). */
export function twist(b) { // b = side / r_C
  const g = ROOT * b * erf(b / 2);
  const [e, e2] = [exp((-b * b) / 4), exp((-b * b) / 2)];
  const over = -2 * (b * b + 16) * e2 + e * (8 * (b * b + 8) - (b * b + 24) * g) - 6 * b * b - 3 * g * g + (b * b + 24) * g - 32;
  return over / (6 * (1 - e) * b * b * (g - 2 + 2 * e));
}

// --- what experiments leave ---------------------------------------------------------------------------------------------------------------
/** How much of the noise there is at a frequency in Hz when it fades above `cutoff`: 1 / (1 + (f/f_c)²), the usual choice. */
const left = (hz, cutoff) => 1 / (1 + (hz / cutoff) ** 2);

// Measured force noise is per Hz of positive frequencies, so that of one body is 2ħ²η. LISA Pathfinder gives half the difference of two bodies' forces, which has half of that.
const CUBE = { side: 0.046, mass: 1.928 }; // of its test masses, in m and kg
const cubeNoise = (rc) => {
  const density = CUBE.mass / CUBE.side ** 3;
  return HBAR ** 2 * shaking([[0, density], [CUBE.side, -density]], [CUBE.side, CUBE.side], rc);
};
/** 24 layers of tungsten oxide with 23 of silica between them, each 370 nm. */
const LAYERS = Array.from({ length: 48 }, (_, i) => [370e-9 * i, i === 0 ? 7170 : i === 47 ? -7170 : i % 2 ? 2200 - 7170 : 7170 - 2200]);

/** The record holder among clusters, and the exponent that its analysis allows: a classicalisation time of 2.84·10¹⁵ s for an electron, at ħ/σ_q = 10 nm. */
export const SODIUM = { mass: 172000, density: 970, time: (2 * 0.983) / 160 };
SODIUM.apart = (2 * PI * HBAR * SODIUM.time) / 2 / (SODIUM.mass * U * 133e-9);
const SODIUM_MOST = perRate({ ...SODIUM, rc: 10e-9 / sqrt(2) }) / (ELECTRON ** 2 * 2.84e15);
/** The best of the atoms: rubidium, first-order Bragg pulses 250 ms apart. */
export const RUBIDIUM = { mass: 86.909, density: 1530, time: 0.5 };
RUBIDIUM.apart = ((4 * PI) / 780.241e-9) * (HBAR / (RUBIDIUM.mass * U)) * 0.25;
const RUBIDIUM_MOST = 1.27e-5 * RUBIDIUM.mass ** 2 * RUBIDIUM.time * meanShare(RUBIDIUM.apart, 0, 1e-5);

/** The highest frequency in XENONnT's search, 140 keV. It fitted the spectrum of white noise from 1 keV up to there, so for noise that fades this endpoint attenuation gives a sensitivity estimate using the weakest signal factor in the band.
 *  The changed spectral shape requires a new likelihood fit to establish a confidence limit. */
const XRAY = 140e3 / 4.135667696e-15;
const HEAT = { limit: 3.1e-11 / 1e-14, sound: 3000 }; // s⁻¹ m⁻², and m/s in copper
/** How much of the noise a crystal takes up as sound waves, whose wavelength is about r_C (arXiv:1805.10100, eq. 23). */
function heard(rc, cutoff) {
  const a = (2 * PI * cutoff * rc) / HEAT.sound;
  return a > 60 ? 1 : (4 / 3) * a * a * (0.5 - a * a + ROOT * a ** 3 * erfcx(a));
}

/**
 * The limits on λ, each as a function of r_C in metres and of the frequency in Hz above which the noise fades, Infinity for white noise, which matters
 * only to those with `listens`: the others work at frequencies far below any likely cutoff. Each uses the paper's own measured number with the formulas above, so they can be a little off the published curves.
 */
export const LIMITS = [
  { id: "xray", name: "X-rays", listens: true, source: "XENONnT, arXiv:2506.05507v2, March 2026", most: (rc, cutoff = Infinity) => (3.7e-3 * rc * rc) / left(XRAY, cutoff) },
  { id: "space", name: "LISA Pathfinder", source: "Carlesso et al. 2018 and arXiv:2501.08971, 2025",
    most: (rc) => {
      const noise = cubeNoise(rc);
      return min(3.15e-30 / noise, 5.7e-34 / (noise * CUBE.side ** 2 * twist(CUBE.side / rc)));
    } },
  { id: "cantilever", name: "Cantilever", source: "Vinante et al., PRL 125, 100404 (2020)",
    most: (rc) => 2.07e-36 / (2 * HBAR ** 2 * shaking(LAYERS, [113e-6, 82e-6], rc)) },
  { id: "heat", name: "Heat", listens: true, source: "Adler and Vinante, PRA 97, 052119 (2018)", most: (rc, cutoff = Infinity) => (HEAT.limit * rc * rc) / heard(rc, cutoff) },
  { id: "atoms", name: "Cold atoms", source: "Bilardello et al., Physica A 462, 764 (2016)", most: (rc) => 5e6 * rc * rc },
  { id: "sodium", name: "Sodium clusters", source: "Pedalino et al., Nature 649, 866 (2026)", fringes: true, most: (rc) => SODIUM_MOST / perRate({ ...SODIUM, rc }) },
  { id: "rubidium", name: "Rubidium", source: "Zhu et al., arXiv:2605.26860, May 2026, a preprint", fringes: true,
    most: (rc) => RUBIDIUM_MOST / (RUBIDIUM.mass ** 2 * RUBIDIUM.time * meanShare(RUBIDIUM.apart, 0, rc)) },
];
/** Which displayed curves are exceeded, including the illustrative X-ray curve for finite cutoffs. */
export const ruledOut = ({ rate, rc, cutoff }) => LIMITS.filter(({ most }) => rate > most(rc, cutoff));

/**
 * Below this λ the model would no longer do what it was made for: a disc of graphene 10 µm in radius, just large enough to see, would stay in two places 10 µm apart for longer
 * than the 10 ms that an eye takes. The criterion is that of Toroš, Gasbarri and Bassi (arXiv:1601.03672), and another one could move it by some powers of ten.
 */
export function weakest(rc) {
  const [radius, sheet, apart, blink] = [1e-5, 7.61e-7, 1e-5, 0.01]; // m, kg/m², m, s
  const mass = (sheet * PI * radius ** 2) / U;
  const x = radius / rc;
  // ∫ p(s) exp(−s²/4r²) over pairs of points in a disc, by the angle at which they see its edge
  const together = integral(0, min(2, 13 / x), (s) => (4 * s * (Math.acos(s / 2) - (s / 2) * sqrt(1 - (s * s) / 4)) * exp((-s * s * x * x) / 4)) / PI);
  return 1 / (mass * mass * together * -expm1(-((apart / rc) ** 2) / 4) * blink);
}

/** Pairs of numbers that were proposed: [λ, r_C, powers of ten either way]. */
export const PROPOSED = { grw: [1e-16, 1e-7, 0], adler: [[1e-8, 1e-7, 2], [1e-6, 1e-6, 2]] };

/** Where a particle lands across one fringe, from 0 to 1, for `u` even between 0 and 1: the share u of all of them land before it. The light is brightest in the middle. */
export function landing(u, contrast) {
  // x − (C/2π) sin 2πx = u, which climbs all the way, so halving is safe where Newton's steps leave the bracket
  let [a, b, x] = [0, 1, u];
  for (let i = 0; i < 40; i++) {
    const off = x - (contrast * Math.sin(2 * PI * x)) / (2 * PI) - u;
    if (abs(off) < 1e-10) break;
    if (off > 0) b = x;
    else a = x;
    const slope = 1 - contrast * Math.cos(2 * PI * x);
    const next = x - off / slope;
    x = next > a && next < b ? next : (a + b) / 2;
  }
  return x;
}
/** The contrast that `n` landings show, from the mean of exp(2πix), with its standard error. */
export function seen(places) {
  const n = places.length;
  if (!n) return { contrast: 0, error: 1 };
  let [c, s] = [0, 0];
  for (const x of places) {
    c += Math.cos(2 * PI * x);
    s += Math.sin(2 * PI * x);
  }
  return { contrast: min((2 * hypot(c, s)) / n, 1), error: sqrt(2 / n) };
}
/** About how many particles it takes to tell the contrast that they show from one that is known, by `sigmas` standard errors, if the fringes' place is known too. */
export const needed = (one, two, sigmas = 5) => (one === two ? Infinity : (sigmas ** 2 * (2 - min(one, two) ** 2)) / (one - two) ** 2);
