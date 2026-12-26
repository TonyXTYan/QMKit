// How fast stars orbit in a galaxy, from what shines in it and from what else is put in: a halo of dark matter, another law of gravity, or both.
//
// Lengths in kpc, speeds in km/s, masses in solar masses. An orbit is a circle, so its speed is v² = r g with g the pull inwards at its distance r. What shines comes as
// the speeds that gas, disc and bulge would give by themselves (galaxy-data.js), and v² of parts adds up as long as gravity does. docs/galaxy.md derives all of it, with
// the sources, and says what is measured, what is fitted and where each model stops.

import { GALAXIES } from "./galaxy-data.js";

const { PI, abs, atan, cbrt, cosh, exp, expm1, floor, hypot, log, max, min, sinh, sqrt, tanh } = Math;
const KPC = 3.0856775814913673e19; // m
export const G = 1.3271244e20 / KPC / 1e6; // kpc (km/s)² for each solar mass: the IAU's nominal GM of the sun
const H0 = 67.4e-3; // km/s for each kpc: Planck 2018
const SMALL_H = 0.671; // the Hubble constant over 100 km/s/Mpc in the simulations of Dutton and Macciò
const GYR = 1e9 * 365.25 * 86400 / (KPC / 1e3); // a billion years in kpc/(km/s)
export const A0 = 1.2e-10; // m/s²: McGaugh, Lelli and Schombert 2016, with 0.02 for chance and 0.24 for the masses of stars
const ACCEL = KPC / 1e6; // (km/s)²/kpc for each m/s²
/** Solar masses for each solar luminosity at 3.6 µm, in the disc and in the bulge: what McGaugh, Lelli and Schombert take for every galaxy. */
export const STARS = Object.freeze({ disc: 0.5, bulge: 0.7 });

// --- the theories: their names here, and what goes into them ----------------------------------------------------------------------------------------------------
/**
 * What the dark matter is made of, by the names that the universe lab has for it. Orbits feel only its mass, so what matters is `halo`, which of the shapes below it has:
 * all heavy and slow particles have the same. `eV` is the mass of one, for its wavelength; for the first three that is what makes the right amount of it, or a usual guess.
 */
export const DARK = {
  none: { words: "None" },
  triplet: { words: "Weak triplet", halo: "cold", eV: 2.86e12 },
  doublet: { words: "Weak doublet", halo: "cold", eV: 1.08e12 },
  sterile: { words: "Sterile neutrino", halo: "cold", eV: 7e3 },
  axion: { words: "Axion", halo: "wave" },
  portal: { words: "Higgs portal", halo: "cold", eV: 1e12 },
  hidden: { words: "Hidden sector", halo: "warm", eV: 1e10 },
};
export const GRAVITY = {
  einstein: { words: "Einstein's gravity" },
  none: { words: "No gravity" },
  massive: { words: "A massive graviton" },
  scalar: { words: "An extra scalar field" },
  extra: { words: "Extra dimensions" },
  mond: { words: "MOND" },
};
/** What a setting is where nobody has set it. */
export const USUAL = Object.freeze({
  galaxy: "ngc3198", dark: "none", gravity: "einstein", stars: STARS.disc, bulge: STARS.bulge,
  halo: null, // the halo's mass M₂₀₀. Without it, the one that fits the measured speeds best
  spread: 0, // how much denser its middle is than the usual one of simulations, in powers of ten. The scatter there is 0.11
  light: 5.7e-6, // eV, the mass of the axion: this one also explains why the strong force has no preferred direction of time (Borsanyi et al. 2016)
  scatter: 3, // cm²/g, how readily dark matter of a hidden sector scatters on itself: what Ren et al. 2019 take for galaxies
  age: 10, // billions of years that it has had for that
  range: 100, // kpc, how far a massive graviton carries: ħ/mc
  extra: 1 / 3, // how strong the scalar's pull is against gravity's: 1/3 in f(R) theories
  screen: 0, // kpc, the distance from the middle inside which the scalar is hidden
  a0: A0,
});

/** Waves longer than this, in kpc, change what a galaxy does: shorter ones and heavy particles are the same to it. */
export const THIN = 0.003;
/** The reach of a graviton, in kpc, that clusters of galaxies ask for at least: ħ/mc for 10⁻²⁹ eV, the weaker of the limits that the Particle Data Group lists for them. */
export const TIGHT = 640;

// --- a halo ----------------------------------------------------------------------------------------------------------------------------------------------------
/** ln(1 + x) − x/(1 + x), the mass inside x scale radii of the usual halo, in units of 4πρ_s r_s³. */
export const cusp = (x) => (x < 1e-3 ? x * x * (0.5 - (2 / 3) * x + 0.75 * x * x) : log(1 + x) - x / (1 + x));
/** How dense the middle of a halo of the mass M₂₀₀ usually is, as c₂₀₀ = r₂₀₀/r_s: Dutton and Macciò 2014, equation 8. */
export const concentration = (mass) => 10 ** (0.905 - 0.101 * log(mass * SMALL_H / 1e12) / Math.LN10);
/** The radius inside which the mean density is 200 times that of a flat universe, from 100 H² r³ = GM. */
export const reach = (mass) => cbrt((G * mass) / (100 * H0 * H0));

/** Navarro, Frenk and White's halo, ρ = ρ_s/(x (1 + x)²) with x = r/r_s, which simulations of cold dark matter find: { mass(r), density(r), edge, scale, core }. */
export function cold(mass, spread = 0) {
  const edge = reach(mass);
  const c = concentration(mass) * 10 ** spread;
  const scale = edge / c;
  const core = mass / (4 * PI * scale ** 3 * cusp(c));
  return {
    edge, scale, core, total: mass,
    density: (r) => core / ((r / scale) * (1 + r / scale) ** 2),
    mass: (r) => (mass * cusp(r / scale)) / cusp(c),
  };
}

const [DIP, FIT] = [0.091, 1.9e9]; // the shape of the wave's core and its density in solar masses for each kpc³: Schive et al. 2014, equation 3
/** The mass inside u = √0.091 r/r_c of ρ = 1/(1 + u²)⁸, over 4π: ∫ u²/(1 + u²)⁸ du, done by parts. */
export function lump(u) {
  if (u < 0.05) return u ** 3 / 3 - (8 / 5) * u ** 5 + (36 / 7) * u ** 7;
  const q = 1 / (1 + u * u);
  let [part, power] = [atan(u), 1]; // ∫ du/(1 + u²)ⁿ from the one with n − 1
  for (let n = 2; n <= 8; n++) {
    power *= q;
    const before = part;
    part = (u * power) / (2 * (n - 1)) + ((2 * n - 3) / (2 * (n - 1))) * part;
    if (n === 8) return before - part;
  }
  return 0;
}
/**
 * The halo of an axion so light that its waves are as wide as a galaxy's middle: one lump of standing wave there and the usual halo around it.
 * `light` is the particle's mass in eV. How wide the lump is goes by the halo's mass, as in the simulations of Schive et al. 2014, equation 7. It ends at the outermost place
 * where it is as thin as the halo around it. Where it would be thinner everywhere it is made narrower, by as little as it takes to touch: a third at most, and simulations
 * scatter. The halo around it is then as dense as it takes for all of it to weigh `mass`. `missed` is 1 where a lump that wide has no place in a halo so light.
 */
export function fuzzy(mass, light, spread = 0) {
  const usual = cold(mass, spread);
  const mean = (1.6 / (light / 1e-22)) * (mass / 1e9) ** (-1 / 3);
  const lumped = (wide) => {
    const middle = (FIT / (light / 1e-23) ** 2) / wide ** 4;
    return { wide, middle, density: (r) => middle / (1 + DIP * (r / wide) ** 2) ** 8, mass: (r) => 4 * PI * middle * (wide / sqrt(DIP)) ** 3 * lump((sqrt(DIP) * r) / wide) };
  };
  const [NEAREST, FURTHEST, PLACES] = [0.3, 60, 130];
  const place = (k) => NEAREST * (FURTHEST / NEAREST) ** (k / PLACES); // in widths of the lump
  /** The outermost of some places at which the lump is denser than the halo around it, or 0. Far out the lump thins faster than the halo, so that a step at a time finds it there. */
  const outermost = (core, part) => {
    const denser = (r) => core.density(r) > part * usual.density(r);
    let r = core.wide * FURTHEST;
    if (denser(r)) { while (denser(r)) r *= 1.1; return r / 1.1; }
    for (let k = PLACES; k >= 0; k--) if (denser(core.wide * place(k))) return core.wide * place(k);
    return 0;
  };
  let [part, core, end, missed] = [1, lumped(mean), 0, 0];
  for (let turn = 0; turn < 40; turn++) {
    core = lumped(mean);
    end = outermost(core, part);
    if (!end) {
      let [lo, hi] = [0.5, 1]; // of the usual width: at lo it touches
      for (let k = 0; k < 24; k++) { const c = (lo + hi) / 2; if (outermost(lumped(c * mean), part)) lo = c; else hi = c; }
      core = lumped(lo * mean);
      end = outermost(core, part);
    }
    let far = end * 1.1;
    for (let k = 0; k < 40; k++) { const r = (end + far) / 2; if (core.density(r) > part * usual.density(r)) end = r; else far = r; }
    const next = (mass - core.mass(end)) / (mass - usual.mass(end));
    if (!(end > 0 && end < usual.edge && next > 0 && next < 10)) { missed = 1; break; }
    const change = abs(next - part);
    part = next;
    if (change < 1e-10) break;
  }
  if (missed) [part, core, end] = [1, lumped(mean), min(end || mean, usual.edge)];
  const inner = core.mass(end);
  return {
    ...usual, wide: core.wide, end, missed,
    density: (r) => (r < end ? core.density(r) : part * usual.density(r)), mass: (r) => (r < end ? core.mass(r) : inner + part * (usual.mass(r) - usual.mass(end))),
  };
}

const CM2G = (1e-4 / KPC / KPC) * 1e3 * (1.3271244e20 / 6.6743e-11); // kpc² for each solar mass, for one cm²/g
/** How far the two sides of a scattering halo may miss each other where they meet, as a part of the density and of the mass there: a tenth, no more than the sum itself is good for. */
export const NEAR = 0.1;
const [HEAT, PARTS] = [100, 6]; // steps from the middle to where scattering has done its work, and stages in which what shines is put in
/**
 * The halo of dark matter that scatters on itself. Where each particle has been hit at least once by now, inside r₁, all have the same warmth, as in a gas: the pressure
 * ρσ² holds against the pull of dark matter and of what shines, M_b(r) = `shines`. Outside it is the usual halo, and at r₁ the density and the mass inside go on without a
 * jump. That fixes σ and the middle's density. It is the model with which Ren, Kwa, Kaplinghat and Yu (2019) fitted these galaxies; `scatter` is in cm²/g, `age` in 10⁹ years.
 */
export function hidden(mass, scatter, age, spread = 0, shines = () => 0) {
  const outer = cold(mass, spread);
  const often = scatter * CM2G * age * GYR * (4 / sqrt(PI)); // hits a particle by now, for the density 1 and the warmth σ = 1 km/s
  /** Where a particle of the outer halo has been hit once. */
  const once = (warm) => {
    let [lo, hi] = [log(1e-6 * outer.scale), log(outer.edge)];
    for (let k = 0; k < 40; k++) { const x = (lo + hi) / 2; if (outer.density(exp(x)) * often * warm > 1) lo = x; else hi = x; }
    return exp(lo);
  };
  /** Goes outwards from the middle: ln of the density over that in the middle, h' = −G(M + M_b)/(σ² r²), and M' = 4πr²ρ. Even steps of √r, because h' is largest near 0. */
  const climb = (middle, warm, r1, lit, keep) => {
    const slope = (r, h, m) => [(-G * (m + lit * shines(r))) / (warm * warm * r * r), 4 * PI * r * r * middle * exp(min(h, 50))];
    const at = (k) => r1 * (k / HEAT) ** 2;
    let r = at(1) * 1e-3;
    let [h, m] = [0, (4 / 3) * PI * middle * r ** 3];
    if (keep) keep.push([r, h, m / r ** 3]);
    for (let k = 1; k <= HEAT; k++) {
      const next = at(k);
      const d = next - r;
      const [a, p] = slope(r, h, m);
      const [b, q] = slope(r + d / 2, h + (a * d) / 2, m + (p * d) / 2);
      const [c, s] = slope(r + d / 2, h + (b * d) / 2, m + (q * d) / 2);
      const [e, u] = slope(next, h + c * d, m + s * d);
      [h, m, r] = [h + (d * (a + 2 * b + 2 * c + e)) / 6, m + (d * (p + 2 * q + 2 * s + u)) / 6, next];
      if (keep) keep.push([r, h, m / r ** 3]);
    }
    return [h, m];
  };
  const miss = ([x, y], lit) => {
    const r1 = once(exp(y));
    const [h, m] = climb(exp(x), exp(y), r1, lit);
    return [x + h - log(outer.density(r1)), log(m / outer.mass(r1))];
  };
  // Newton's steps for ln ρ and ln σ, from the warmth and the density that the halo itself has around r₁. What shines is put in little by little, because with all of it at
  // once the steps can end at the other solution, a middle that has long fallen in.
  const top = sqrt(G * outer.mass(2.163 * outer.scale) / (2.163 * outer.scale));
  let y = log(0.65 * top);
  let x = log(outer.density(once(0.65 * top))) + 0.7;
  let off = [1, 1];
  for (let part = 0; part <= PARTS; part++) {
    const lit = part / PARTS;
    off = miss([x, y], lit);
    for (let k = 0; k < 25 && hypot(...off) > (part < PARTS ? 1e-3 : 1e-8); k++) {
      const e = 1e-5;
      const [p, q] = [miss([x + e, y], lit), miss([x, y + e], lit)];
      const [a, b, c, d] = [(p[0] - off[0]) / e, (q[0] - off[0]) / e, (p[1] - off[1]) / e, (q[1] - off[1]) / e];
      const det = a * d - b * c;
      let [dx, dy] = [(b * off[1] - d * off[0]) / det, (c * off[0] - a * off[1]) / det];
      const long = max(abs(dx) / 0.7, abs(dy) / 0.2, 1);
      [dx, dy] = [dx / long, dy / long];
      let after = miss([x + dx, y + dy], lit);
      for (let halved = 0; halved < 8 && !(hypot(...after) < hypot(...off)); halved++) { [dx, dy] = [dx / 2, dy / 2]; after = miss([x + dx, y + dy], lit); }
      [x, y, off] = [x + dx, y + dy, after];
    }
  }
  // Where the pull of the stars is strong there may be no answer at all, only a closest one: from there, damped steps (Levenberg and Marquardt) go down to the least miss.
  for (let k = 0, damp = 1e-2; k < 40 && hypot(...off) > 1e-8 && damp < 1e8; k++) {
    const e = 1e-5;
    const [p, q] = [miss([x + e, y], 1), miss([x, y + e], 1)];
    const [a, b, c, d] = [(p[0] - off[0]) / e, (q[0] - off[0]) / e, (p[1] - off[1]) / e, (q[1] - off[1]) / e];
    const [aa, bb, ab] = [(a * a + c * c) * (1 + damp), (b * b + d * d) * (1 + damp), a * b + c * d];
    const [u, v] = [a * off[0] + c * off[1], b * off[0] + d * off[1]];
    const det = aa * bb - ab * ab;
    const [dx, dy] = [min(max((ab * v - bb * u) / det, -0.7), 0.7), min(max((ab * u - aa * v) / det, -0.2), 0.2)];
    const after = miss([x + dx, y + dy], 1);
    const gain = hypot(...off) - hypot(...after);
    if (gain > 0) { [x, y, off, damp] = [x + dx, y + dy, after, damp / 5]; if (gain < 1e-6 * hypot(...off)) break; } else damp *= 4;
  }
  const [middle, warm] = [exp(x), exp(y)];
  const soft = once(warm);
  const steps = [];
  climb(middle, warm, soft, 1, steps);
  const inside = (r, which) => { // between two steps, even in √r
    const at = min(max(HEAT * sqrt(r / soft), 0), HEAT - 1e-9);
    const k = floor(at);
    return steps[k][which] + (at - k) * (steps[k + 1][which] - steps[k][which]);
  };
  return {
    ...outer, soft, warm, middle, missed: hypot(...off),
    density: (r) => (r < soft ? middle * exp(inside(r, 1)) : outer.density(r)),
    mass: (r) => (r < soft ? inside(r, 2) * r ** 3 : outer.mass(r)),
  };
}
/** The halo that a setting asks for, of the mass M₂₀₀, or null. */
export function haloOf({ dark, spread, light, scatter, age }, mass, shines) {
  const shape = DARK[dark].halo;
  if (!shape || !(mass > 0)) return null;
  return shape === "wave" ? fuzzy(mass, light, spread) : shape === "warm" ? hidden(mass, scatter, age, spread, shines) : cold(mass, spread);
}
/** The de Broglie wavelength h/mv in metres of a particle of so many eV at a speed in km/s. */
export const wavelength = (eV, speed) => 1.239841984e-6 / (eV * (speed / 299792.458));

// --- gravity. Each law takes a mass that grows outwards, mass(r), and gives v² ---------------------------------------------------------------------------------
/** What is left of the pull of a point on something x = r/λ away, if the graviton has a mass and so carries only about λ far. */
export const fading = (x) => (1 + x) * exp(-x);
const sinhc = (x) => (x < 0.02 ? 1 + (x * x) / 6 : sinh(x) / x);
const lean = (x) => (x < 0.1 ? (x ** 3 / 3) * (1 + (x * x) / 10 + x ** 4 / 280) : x * cosh(x) - sinh(x));
const SHELLS = 120;
/**
 * v² at r for a massive graviton, whose potential is −GM e^(−r/λ)/r. It has no shell theorem, so shells further out count too, and pull outwards. A disc is taken as if its
 * mass were in shells. Comparisons for a particular disc need not bound the error for other geometries or parameters.
 */
export function faded(mass, r, range, edge) {
  const over = (from, to, weight) => {
    let [sum, was] = [0, mass(from)];
    const ratio = (to / from) ** (1 / SHELLS);
    for (let k = 1; k <= SHELLS; k++) { const now = mass(from * ratio ** k); sum += (now - was) * weight((from * ratio ** (k - 0.5)) / range); was = now; }
    return sum;
  };
  const inner = mass(r * 1e-3) + over(r * 1e-3, r, sinhc);
  const outer = edge > r ? over(r, edge, (x) => exp(-x) / x) : 0;
  return (G / r) * (fading(r / range) * inner - lean(r / range) * outer);
}
/**
 * How many times stronger a scalar field makes the pull at r: 1 + α(1 − M(r_s)/M(r)) beyond the distance r_s inside which it is hidden, and nothing within. For a field that
 * reaches further than the galaxy. In f(R) theories α = 1/3. The mass that a disc's own pull stands for can fall a little further out, and then none is left to pull: 1.
 */
export const boost = (mass, r, extra, screen) => (r <= screen ? 1 : 1 + extra * (screen > 0 ? min(max(1 - mass(screen) / mass(r), 0), 1) : 1));
/** The pull that MOND makes of Newton's: g/(1 − e^(−√(g/a₀))), the curve of McGaugh, Lelli and Schombert 2016. Far below a₀ it is √(g a₀), and far above g itself. */
export const mond = (g, a0) => (g > 0 ? g / -expm1(-sqrt(g / a0)) : 0);
/**
 * How many times stronger the pull of a point is at a distance of x = r/R if there is one more dimension, rolled up to a circle of the radius R: coth ½x + ½x/sinh² ½x,
 * for G as it is measured far away. It is 1 but for something of the size of e^(−x), and x is above 10²⁴ here, so the lab leaves it at 1.
 */
export const rolled = (x) => (x > 700 ? 1 : 1 / tanh(x / 2) + x / 2 / sinh(x / 2) ** 2);

// --- a galaxy --------------------------------------------------------------------------------------------------------------------------------------------------
const square = (v) => v * abs(v);
/** Between two points of a list a straight line, before the first one a line to 0, and beyond the last what `after` says. */
function between(R, S, after) {
  const last = R.length - 1;
  let at = 0;
  return (r) => {
    if (r >= R[last]) return after(r, R[last], S[last]);
    if (r < R[0]) return (S[0] * r) / R[0];
    if (!(R[at] <= r && r < R[at + 1])) { at = 0; while (R[at + 1] <= r) at++; }
    return S[at] + ((S[at + 1] - S[at]) * (r - R[at])) / (R[at + 1] - R[at]);
  };
}
/** What shines, as v² = GM/r for the masses of stars given: `square(r)`, between the points of the table and with no more mass beyond them. */
export function shining(galaxy, { stars, bulge }) {
  const { rows } = GALAXIES[galaxy];
  const R = rows.map(([r]) => r);
  return between(R, rows.map(([, , , gas, disc, middle]) => square(gas) + stars * square(disc) + bulge * square(middle)), (r, far, s) => (s * far) / r);
}
/** What was measured there, in the same way, as a speed. Beyond the last point nobody knows, so there it is null. */
export const measured = (galaxy) => between(GALAXIES[galaxy].rows.map(([r]) => r), GALAXIES[galaxy].rows.map(([, v]) => v), (r, far, v) => (r <= far ? v : null));

/** v at every distance of a list, for a galaxy with a halo of the mass `halo`, or none. Numeric speeds retain zero placeholders for negative v²;
 * `v2` is the signed value at each radius, and `valid` distinguishes those placeholders from a genuine zero. The list also has `halo` and
 * `missed` (above NEAR if no halo can rest there). */
export function speeds(given, radii, halo = given.halo) {
  const p = { ...USUAL, ...given };
  const shines = shining(p.galaxy, p);
  const dark = haloOf(p, halo, (r) => max((r * shines(r)) / G, 0));
  const mass = (r) => (r * shines(r)) / G + (dark ? dark.mass(r) : 0);
  const v2 = radii.map((r) => {
    if (p.gravity === "none") return 0;
    const s = shines(r) + (dark ? (G * dark.mass(r)) / r : 0); // v² with Newton's gravity
    const v2 = p.gravity === "massive" ? faded(mass, r, p.range, max(dark?.edge ?? 0, GALAXIES[p.galaxy].rows.at(-1)[0]))
      : p.gravity === "scalar" ? s * boost(mass, r, p.extra, p.screen)
      : p.gravity === "mond" ? r * mond(s / r, p.a0 * ACCEL)
      : s;
    return v2;
  });
  const valid = Array.from(v2, (v) => Number.isFinite(v) && v >= 0);
  return Object.assign(v2.map((v, k) => valid[k] ? sqrt(v) : 0), { v2, valid, halo: dark, missed: dark?.missed ?? 0 });
}
/** How far a curve is from the measured one: the mean of squares over the errors, as χ² for each point, and the plain root mean square in km/s. */
export function misfit(given, halo = given.halo) {
  const { rows } = GALAXIES[given.galaxy ?? USUAL.galaxy];
  const v = speeds(given, rows.map(([r]) => r), halo);
  if (v.missed > NEAR || v.valid.some((ok) => !ok)) return { chi: Infinity, off: Infinity }; // no such halo, or no circular speed at a measured radius
  const [chi, plain] = rows.reduce(([a, b], [, seen, error], k) => [a + ((v[k] - seen) / error) ** 2, b + (v[k] - seen) ** 2], [0, 0]);
  return { chi: chi / rows.length, off: sqrt(plain / rows.length) };
}
/** The halo mass that fits best, between 10⁷ and 10¹³ solar masses: the least of a coarse search, closed in on by golden sections. */
export function fitted(given) {
  if (!DARK[given.dark ?? USUAL.dark].halo || given.gravity === "none") return null;
  let best = 7;
  let least = Infinity;
  let invalid = false;
  const at = (x) => { const c = misfit(given, 10 ** x).chi; if (c < least) [best, least] = [x, c]; if (!Number.isFinite(c)) invalid = true; return c; };
  for (let x = 7; x <= 13; x += 0.25) at(x);
  let [a, b] = [max(best - 0.25, 7), min(best + 0.25, 13)];
  const part = (sqrt(5) - 1) / 2;
  let [x, y] = [b - part * (b - a), a + part * (b - a)];
  let [p, q] = [at(x), at(y)];
  for (let k = 0; k < 22; k++) {
    if (p < q) { [b, y, q] = [y, x, p]; x = b - part * (b - a); p = at(x); } else { [a, x, p] = [x, y, q]; y = a + part * (b - a); q = at(y); }
  }
  // Retain the best valid candidate even if a golden-section bracket crosses an invalid region.
  const middle = (a + b) / 2;
  at(middle);
  return 10 ** (invalid ? best : middle);
}
