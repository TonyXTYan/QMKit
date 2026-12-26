// Light through filters and wave plates in a row. The state of the light is its Stokes vector [s0, s1, s2, s3]: its power, and how much more of it lies at 0° than at
// 90°, at 45° than at 135°, and in the circle that goes anticlockwise for someone who faces the light than in the other. Divided by s0 the last three are a point in
// the Poincaré sphere, which for one photon is its Bloch sphere. The same numbers serve a bright beam and single photons: s0 is the share of the power, or the chance.
//
// Angles are in degrees from the horizontal, anticlockwise for someone who faces the light. The field is Re(J exp(i(kx − ωt))), so a plate's slow axis gains the phase.
// Nothing here draws.

const radians = (v) => (v * Math.PI) / 180;
/** Twice an angle on the bench, as a direction round the equator of the sphere. */
const round = (angle) => [Math.cos(radians(2 * angle)), Math.sin(radians(2 * angle))];

/** Light of power 1: "plain" for unpolarised, "linear" at an angle, "left" and "right" for circular, anticlockwise and clockwise for someone who faces it. */
export function light(kind, angle = 0) {
  if (kind === "plain") return [1, 0, 0, 0];
  if (kind === "linear") return [1, ...round(angle), 0];
  if (kind === "left" || kind === "right") return [1, 0, 0, kind === "left" ? 1 : -1];
  throw new RangeError(`light can be plain, linear, left or right, not "${kind}"`);
}

/** A filter: `passes` is the share of the power it lets through along its axis, and `leaks` the share across it. */
export function filter([s0, s1, s2, s3], { angle, passes = 1, leaks = 0 }) {
  const [c, s] = round(angle);
  const along = s1 * c + s2 * s;
  const across = s2 * c - s1 * s;
  const both = Math.sqrt(passes * leaks);
  const a = ((passes - leaks) * s0 + (passes + leaks) * along) / 2;
  return [((passes + leaks) * s0 + (passes - leaks) * along) / 2, a * c - both * across * s, a * s + both * across * c, both * s3];
}

/** A polarising beam splitter, which absorbs nothing: the light that goes ahead, polarised along `angle`, and the light that goes aside, polarised across it. */
export const split = (s, angle) => [filter(s, { angle }), filter(s, { angle: angle + 90 })];

/** A wave plate with its fast axis at an angle, whose slow axis comes out `delay` degrees later: 180 for a half-wave plate, 90 for a quarter-wave plate. */
export function plate([s0, s1, s2, s3], { angle, delay }) {
  const [c, s] = round(angle);
  const [cd, sd] = [Math.cos(radians(delay)), Math.sin(radians(delay))];
  const along = s1 * c + s2 * s;
  const across = s2 * c - s1 * s;
  const b = across * cd - s3 * sd;
  return [s0, along * c - b * s, along * s + b * c, across * sd + s3 * cd];
}
const pass = (s, piece) => (piece.delay === undefined ? filter(s, piece) : plate(s, piece));

/** The light before the first piece and after each: one more state than there are pieces. A piece with a `delay` is a plate, any other a filter. */
export function stages(start, pieces) {
  const all = [start];
  for (const piece of pieces) all.push(pass(all.at(-1), piece));
  return all;
}
/** The share of the power that comes out at the end. */
export const share = (start, pieces) => stages(start, pieces).at(-1)[0] / start[0];

/** A first filter at 0°, a last one at 90°, and `between` more in equal steps from the one to the other. */
export const ladder = (between, more = {}) => Array.from({ length: between + 2 }, (_, i) => ({ angle: (90 * i) / (between + 1), ...more }));

/** The chance that a photon in the state `s` gets through a piece, given that it has come so far. */
export const chance = (s, piece) => (s[0] > 1e-300 ? Math.min(Math.max(pass(s, piece)[0] / s[0], 0), 1) : 0);

/** How much of the light is polarised at all, from 0 to 1. */
export const degree = ([s0, ...s]) => (s0 > 1e-300 ? Math.min(Math.hypot(...s) / s0, 1) : 0);
/**
 * The field of the polarised part, as [re, im] along the horizontal and along the vertical, with |J|² its power. Its phase is free, and is the one that
 * goes on best from the field `was` after a piece, if that is given.
 */
export function field(s, was = null, piece = null) {
  const power = degree(s) * s[0];
  const x = Math.sqrt(Math.max(power + s[1], 0) / 2);
  const y = Math.sqrt(Math.max(power - s[1], 0) / 2);
  const angle = Math.atan2(s[3], s[2]);
  const J = [[x, 0], [y * Math.cos(angle), y * Math.sin(angle)]];
  if (!was || !piece) return J;
  const [px, py] = through(was, piece);
  // The phase of ⟨J, what comes out⟩.
  const re = J[0][0] * px[0] + J[0][1] * px[1] + J[1][0] * py[0] + J[1][1] * py[1];
  const im = J[0][0] * px[1] - J[0][1] * px[0] + J[1][0] * py[1] - J[1][1] * py[0];
  const size = Math.hypot(re, im);
  if (size < 1e-12) return J;
  return J.map(([a, b]) => [(a * re - b * im) / size, (a * im + b * re) / size]);
}
/** What a piece does to a field: a filter projects it on its axis, and a plate holds the part along its slow axis back. */
export function through([x, y], { angle, passes = 1, leaks = 0, delay }) {
  const [c, s] = [Math.cos(radians(angle)), Math.sin(radians(angle))];
  const along = [0, 1].map((k) => x[k] * c + y[k] * s);
  const across = [0, 1].map((k) => y[k] * c - x[k] * s);
  const [a, b] = delay === undefined ? [[Math.sqrt(passes), 0], [Math.sqrt(leaks), 0]] : [[1, 0], [Math.cos(radians(delay)), Math.sin(radians(delay))]];
  const times = (p, q) => [p[0] * q[0] - p[1] * q[1], p[0] * q[1] + p[1] * q[0]];
  const [u, v] = [times(along, a), times(across, b)];
  return [[0, 1].map((k) => u[k] * c - v[k] * s), [0, 1].map((k) => u[k] * s + v[k] * c)];
}

/**
 * Single photons sent into a row one after the other. At each piece a photon goes on whole or is gone, by the chance for the state that it has there.
 * With a beam splitter at the end, passing on what is polarised along `splitter`, it goes whole one way or the other.
 */
export class Photons {
  n = 0; // that have been counted
  constructor(start, pieces, { random = Math.random, splitter = null } = {}) {
    this.random = random;
    this.states = stages(start, pieces);
    this.chances = pieces.map((piece, i) => chance(this.states[i], piece));
    this.passed = pieces.map(() => 0); // those of them that got through each piece
    this.ways = [0, 0]; // those that went ahead at the beam splitter, and aside
    this.ahead = splitter === null ? 1 : chance(this.states.at(-1), { angle: splitter });
  }
  /** Sends one photon, and says which piece will stop it, from 0, or null if none does. */
  send() {
    const stop = this.chances.findIndex((p) => p < 1 && !(this.random() < p));
    return stop < 0 ? null : stop;
  }
  /** The way that a photon takes which no piece has stopped: 0 for ahead and 1 for aside. */
  choose() {
    return this.ahead >= 1 || (this.ahead > 0 && this.random() < this.ahead) ? 0 : 1;
  }
  /** Counts a photon that has come to its end. */
  count(stop, way = 0) {
    this.n++;
    if (stop === null) this.ways[way]++;
    for (let i = 0; i < (stop ?? this.passed.length); i++) this.passed[i]++;
  }
  get through() {
    return this.passed.at(-1) ?? this.n;
  }
}
