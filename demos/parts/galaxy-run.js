// A galaxy that turns, twice over: once as it was measured and once as a theory of gravity and dark matter says, from the same stars at the same places. The speeds are
// those of galaxy.js, so nothing here knows any physics besides going round at a given speed.

import { DARK, G, NEAR, USUAL, fitted, measured, misfit, shining, speeds, wavelength } from "./galaxy.js";
import { GALAXIES } from "./galaxy-data.js";

const { PI, cos, floor, hypot, max, min, sin, sqrt } = Math;
/** Seconds in which the outermost point goes round once, as measured. After that the marked stars line up again. */
export const TURN = 18;
/** Without gravity all is gone sooner. */
const GONE = 7;
/** How long a tail is, in seconds: that of a marked star, and of the others. */
const [LONG, SHORT] = [0.9, 0.3];
const [STARS, GAS, MARKED, STEPS] = [620, 260, 9, 120];
const MYR = 977.792; // million years that 1 km/s takes for 1 kpc
const METRES = 3.0856775814913673e19; // in 1 kpc

/** The numbers behind a picture for one choice of settings: speeds against distance, the halo and how well all of it fits. `radii` in kpc, speeds in km/s. */
export function curves(given) {
  const p = { ...USUAL, ...given };
  const { rows, words, kind } = GALAXIES[p.galaxy];
  const edge = rows.at(-1)[0];
  const radii = Array.from({ length: STEPS + 1 }, (_, k) => (edge * max(k, 0.05)) / STEPS);
  const halo = DARK[p.dark].halo && p.gravity !== "none" ? p.halo ?? fitted(p) : null;
  const theory = speeds(p, radii, halo);
  const [light, seen] = [shining(p.galaxy, p), measured(p.galaxy)];
  const dark = theory.halo;
  const here = speeds(p, rows.map(([r]) => r), halo);
  const [off, last] = [misfit(p, halo), rows.at(-1)];
  const within = dark ? dark.mass(edge) : 0;
  return {
    galaxy: p.galaxy, words, kind, edge, radii, theory: theory.map((v, k) => theory.valid[k] ? v : null), v2: theory.v2, invalidRadii: theory.valid.filter((ok) => !ok).length, invalidMeasured: here.valid.filter((ok) => !ok).length, missed: theory.missed, none: theory.missed > NEAR,
    shines: radii.map((r) => sqrt(max(light(r), 0))), dark: dark ? radii.map((r) => sqrt((G * dark.mass(r)) / r)) : null,
    seen: radii.map((r) => seen(r) ?? last[1]), points: rows.map(([r, v, e]) => [r, v, e]), top: max(...rows.map(([, v, e]) => v + e)),
    halo, fits: p.halo === null, off: off.off, chi: off.chi, outer: [last[1], here.valid.at(-1) ? here.at(-1) : null],
    share: dark ? within / (within + (edge * max(light(edge), 0)) / G) : 0, // how much of the mass inside the last point is dark
    column: dark ? radii.filter((_, k) => k % 4 === 0).map((r) => [r, columnOf(dark, max(r, edge / 200))]) : null,
    wave: DARK[p.dark].halo === "wave" ? wavelength(p.light, last[1]) / METRES : null, wide: dark?.wide ?? null, soft: dark?.soft ?? null, warm: dark?.warm ?? null,
  };
}
/** All dark matter along a line of sight that passes the middle at R, in solar masses for each square parsec. */
function columnOf(halo, R) {
  let sum = 0;
  let was = 0;
  for (let k = 0; k < 60; k++) { const next = 0.05 * R * 1.16 ** (k + 1); const z = (was + next) / 2; sum += halo.density(hypot(R, z)) * (next - was); was = next; }
  return (2 * sum) / 1e6;
}
/** Values on even steps from the middle to the edge, read between two of them. */
const reads = (list, edge) => (r) => {
  const at = min(max((r / edge) * STEPS, 0), STEPS - 1e-9);
  const k = floor(at);
  return list[k] + (at - k) * (list[k + 1] - list[k]);
};
/** Circular speed on the sampled curve, or null if an inward circular orbit does not exist there in this approximation.
 *  Keep the existing speed interpolation between valid samples; interpolate signed v² across a sign change. */
export function orbitAt(g, r) {
  if (r <= g.radii[0]) return g.theory[0];
  if (r >= g.edge) return g.theory.at(-1);
  const k = min(max(g.radii.findIndex((v) => v >= r), 1), g.radii.length - 1);
  const u = (r - g.radii[k - 1]) / (g.radii[k] - g.radii[k - 1]);
  const [a, b] = [g.theory[k - 1], g.theory[k]];
  if (u === 0) return a;
  if (u === 1) return b;
  if (a !== null && b !== null) return a + u * (b - a);
  const v2 = g.v2[k - 1] + u * (g.v2[k] - g.v2[k - 1]);
  return Number.isFinite(v2) && v2 >= 0 ? sqrt(v2) : null;
}
/** What of the settings changes a speed. */
const keyOf = (p) => JSON.stringify(["galaxy", "dark", "gravity", "stars", "bulge", "halo", "spread", "light", "scatter", "age", "range", "extra", "screen", "a0"].map((k) => p[k]));

export class Spinning {
  t = 0;
  /** `given` as USUAL of galaxy.js has it. The dots stand for stars where the light of the disc is, and for gas evenly over all of it. */
  constructor(given, random) {
    this.random = random;
    this.#take(given);
  }
  #take(given) {
    this.given = { ...USUAL, ...given };
    this.key = keyOf(this.given);
    const was = this.it;
    this.it = curves(this.given);
    const { edge, points } = this.it;
    if (was?.galaxy !== this.it.galaxy) this.#scatter();
    else this.angles = this.stars.map(({ r }, k) => { const a = this.#turned(k); return { r, seen: a[0], made: a[1] }; }); // go on from where each one is
    this.from = this.t;
    this.pace = ((2 * PI * edge) / points.at(-1)[1]) * MYR / TURN; // million years in a second
    const seen = reads(this.it.seen, edge);
    const made = (r) => orbitAt(this.it, r);
    const turn = (v, r) => ((v / r) * this.pace) / MYR; // radians in a second
    // How fast each one leaves when gravity goes: as it went until then, or, where there was no gravity to begin with, as measured.
    const gone = this.given.gravity === "none";
    const old = was?.galaxy === this.it.galaxy ? this.marks : null;
    const go = (s, r, before) => { const v = made(r); const [a, b] = [turn(seen(r), r), turn(v ?? 0, r)]; return { ...s, r, seen: a, made: b, valid: v !== null, leaves: gone ? before?.leaves ?? a : v === null ? null : b }; };
    this.stars = this.stars.map((s) => go(s, s.r, old && s));
    this.marks = Array.from({ length: MARKED }, (_, k) => go({}, (edge * (k + 1)) / MARKED, old?.[k]));
    this.loop = this.given.gravity === "none" ? GONE : TURN;
  }
  #scatter() {
    const { rows } = GALAXIES[this.it.galaxy];
    const { random } = this;
    const { edge } = this.it;
    // How much light there is inside each distance: straight lines between the points of the table, and the first value to the middle.
    const light = (r) => { const k = rows.findIndex(([R]) => R >= r); if (k <= 0) return k ? 0 : rows[0][6]; const [a, b] = [rows[k - 1], rows[k]]; return a[6] + ((b[6] - a[6]) * (r - a[0])) / (b[0] - a[0]); };
    const sums = [0];
    for (let k = 1; k <= 400; k++) { const r = (edge * (k - 0.5)) / 400; sums.push(sums.at(-1) + r * light(r)); }
    const drawn = () => { const goal = random() * sums.at(-1); let k = 1; while (sums[k] < goal) k++; return (edge * (k - 1 + (goal - sums[k - 1]) / (sums[k] - sums[k - 1] || 1))) / 400; };
    this.stars = Array.from({ length: STARS + GAS }, (_, k) => ({ r: max(k < STARS ? drawn() : edge * sqrt(random()), edge * 0.012), gas: k >= STARS }));
    this.angles = this.stars.map(() => { const a = 2 * PI * random(); return { seen: a, made: a }; });
  }
  #turned(k, t = this.t) {
    const [s, a] = [this.stars[k], this.angles[k]];
    return [a.seen + s.seen * (t - this.from), a.made + s.made * (t - this.from)];
  }
  /** Another choice of settings. The stars go on from where they are, and the marked ones line up again. */
  set(given) {
    const next = { ...USUAL, ...given };
    if (keyOf(next) !== this.key) this.#take(next);
  }
  /** Lines the marked stars up again. */
  line() {
    this.angles = this.stars.map((_, k) => { const [seen, made] = this.#turned(k); return { seen, made }; });
    this.from = this.t;
  }
  advance(by) { this.t += by; }
  /** Every dot as [x, y, x, y a moment ago], and every marked star as the places on its way until now, in kpc, for the galaxy as it was measured and as the theory has it. */
  frame() {
    const { it, loop } = this;
    const since = (this.t - this.from) % loop;
    const start = this.t - since; // when the marked stars were last in line
    const gone = this.given.gravity === "none";
    const around = (r, angle, turn, tail) => { const back = angle - min(turn * tail, 0.5); return [r * cos(angle), r * sin(angle), r * cos(back), r * sin(back)]; };
    const straight = (r, angle, turn, tail) => { const [s, b] = [r * turn * since, r * turn * max(since - tail, 0)]; const [c, d] = [cos(angle), sin(angle)]; return [r * c - s * d, r * d + s * c, r * c - b * d, r * d + b * c]; };
    const all = this.stars.map((s, k) => {
      const [seen, made] = this.#turned(k);
      return { gas: s.gas, seen: around(s.r, seen, s.seen, SHORT), made: gone ? straight(s.r, this.#turned(k, start)[1], s.leaves, SHORT) : s.valid ? around(s.r, made, s.made, SHORT) : null };
    });
    const top = PI / 2;
    const tail = min(LONG, since);
    const trail = (at) => Array.from({ length: 9 }, (_, k) => at(since - (tail * (8 - k)) / 8)); // where it was, the newest place last
    const circle = (r, turn) => trail((s) => [r * cos(top + turn * s), r * sin(top + turn * s)]);
    const marks = this.marks.map(({ r, seen, made, leaves, valid }) => ({ r, seen: circle(r, seen), made: gone ? trail((s) => [-r * leaves * s, r]) : valid ? circle(r, made) : null }));
    return { ...it, given: this.given, stars: all, marks, gone, since: since * this.pace, age: min(1, since / 0.6, (loop - since) / 0.6), pace: this.pace };
  }
}
