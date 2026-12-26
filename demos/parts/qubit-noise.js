// What noise does to every state of a qubit at once, and to many single qubits whose average that is. No drawing and no page.
//
// The states of a qubit fill a ball: ρ = ½(1 + xσx + yσy + zσz), with the pure ones on its surface. Whatever noise does is linear in ρ, so it takes
// the ball to an ellipsoid inside it, r → M r + b. Four matrices are enough to know M and b, and the library's master equation moves them:
//
//     dρ/dt = −i[H, ρ] + Σ (L ρ L† − ½{L†L, ρ}).
//
// docs/decoherence.md derives what comes out for each kind of noise, and decoherence.test.mjs holds the two against each other.

import { qm } from "../kit/qm.js";

const { PI, cos, exp, floor, hypot, log, max, min, sin, sqrt } = Math;

/** The Pauli matrices as the library takes them, row by row, and the axis that each turns about. */
const PAULI = {
  x: { re: [0, 1, 1, 0], im: [0, 0, 0, 0] },
  y: { re: [0, 0, 0, 0], im: [0, -1, 1, 0] },
  z: { re: [1, 0, 0, -1], im: [0, 0, 0, 0] },
};
export const AXES = ["x", "y", "z"];
const scaled = ({ re, im }, k) => ({ re: re.map((v) => v * k), im: im.map((v) => v * k) });

/**
 * The jumps of a qubit with state 0 at the top. Each rate is that of what fades, so all three are 1 − e^{−rate·t} through after a time t:
 *   dephase      the part of the arrow across `axis` falls as e^{−rate·t}: L = √(rate/2) σ
 *   depolarise   the whole arrow does: √(rate/4) times each of σx, σy and σz
 *   damp         the excess of 1 over its share at rest does, and the part across z half as fast: √(rate(1 − warm)) |0⟩⟨1| and √(rate·warm) |1⟩⟨0|
 */
export function jumpsOf({ dephase = 0, axis = "z", depolarise = 0, damp = 0, warm = 0 }) {
  return [
    [dephase / 2, PAULI[axis]],
    ...AXES.map((a) => [depolarise / 4, PAULI[a]]),
    [damp * (1 - warm), { re: [0, 1, 0, 0], im: [0, 0, 0, 0] }],
    [damp * warm, { re: [0, 0, 1, 0], im: [0, 0, 0, 0] }],
  ].filter(([rate]) => rate > 0).map(([rate, L]) => scaled(L, sqrt(rate)));
}
/** H of a qubit whose lower level is 0 and whose arrow goes round `turning` times in one unit of time, the way it does then: with the clock, seen from above. */
export const turningBy = (turning) => scaled(PAULI.z, -PI * turning);

/** `{ m, b }`: where noise has taken every state after a time, r → m·r + b, with m row by row. */
export function imageOf(noise, t) {
  const system = { H: turningBy(noise.turning ?? 0), jumps: jumpsOf(noise), times: [t] };
  /** ½ Tr(σ · what the matrix A has become), for each of the three. */
  const arrow = (A) => arrowOf(qm.lindblad.evolve({ ...system, rho: A })[0]).map((v) => v / 2);
  const columns = AXES.map((a) => arrow(PAULI[a]));
  return { m: [0, 1, 2].flatMap((i) => columns.map((c) => c[i])), b: arrow({ re: [1, 0, 0, 1], im: [0, 0, 0, 0] }) };
}
/** Tr(σ ρ) for σx, σy and σz: the Bloch vector of a density matrix. */
export const arrowOf = ({ re, im }) => [re[1] + re[2], im[2] - im[1], re[0] - re[3]];
export const moved = ({ m, b }, [x, y, z]) => [0, 1, 2].map((i) => m[3 * i] * x + m[3 * i + 1] * y + m[3 * i + 2] * z + b[i]);
/** det m: how much of the ball's volume is left. */
export const volumeOf = ({ m: [a, b, c, d, e, f, g, h, i] }) => a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g);
export const pointAt = (polar, azimuth) => [sin(polar) * cos(azimuth), sin(polar) * sin(azimuth), cos(polar)];

/** The arrow from `start` at `steps` + 1 even times up to `end`. Noise forgets how it came to a state, so one short step does for all of them. */
export function pathOf(noise, start, end, steps) {
  const step = imageOf(noise, end / steps);
  const out = [start];
  for (let k = 0; k < steps; k++) out.push(moved(step, out[k]));
  return out;
}

// --- one qubit at a time -------------------------------------------------------------------------------------------------------------------

export const LUCK = { qubits: 400, steps: 240 };
const EACH = 8; // numbers for each qubit and step: four from a normal distribution, for its turns, and four even ones, for its jumps
/** The arrow of the qubit whose step is being worked out. There is one for all, because a new list for each of 100,000 steps took most of the time. */
const one = new Float64Array(3);
const length = (x, y, z) => sqrt(x * x + y * y + z * z); // hypot is much slower
function set(x, y, z) {
  one[0] = x;
  one[1] = y;
  one[2] = z;
}
/** Turns `one` about the unit axis (a, b, c) by the angle with this cosine and sine. */
function turn(a, b, c, co, si) {
  const x = one[0], y = one[1], z = one[2];
  const along = (a * x + b * y + c * z) * (1 - co);
  set(x * co + (b * z - c * y) * si + a * along, y * co + (c * x - a * z) * si + b * along, z * co + (a * y - b * x) * si + c * along);
}
/** `one` goes down with the chance that a quantum is given off, up with the chance that one is taken in, and otherwise to the state after nothing has happened. */
function leak(lost, kept, warm, u, v) {
  const p0 = (1 + one[2]) / 2, p1 = (1 - one[2]) / 2;
  if (u < (1 - warm) * lost * p1) return set(0, 0, 1);
  if (u > 1 - warm * lost * p0) return set(0, 0, -1);
  const cold = (1 - warm) * (1 - lost * p1), hot = warm * (1 - lost * p0);
  const none = v * (cold + hot) < cold;
  const a = none ? p0 : p0 * (1 - lost), b = none ? p1 * (1 - lost) : p1;
  set((one[0] * kept) / (a + b), (one[1] * kept) / (a + b), (a - b) / (a + b));
}

/** The chance in a run, for as many qubits and steps as there can be. */
export function throwLuck(random) {
  const luck = new Float32Array(LUCK.qubits * LUCK.steps * EACH);
  for (let q = 0; q < luck.length; q += EACH) {
    for (let k = 0; k < 4; k += 2) {
      const [r, a] = [sqrt(-2 * log(1 - random())), 2 * PI * random()];
      luck[q + k] = r * cos(a);
      luck[q + k + 1] = r * sin(a);
    }
    for (let k = 4; k < EACH; k++) luck[q + k] = random();
  }
  return luck;
}

/**
 * How far noise from all sides turns a qubit about each axis, as a variance, so that the average of all shrinks by e^{−a}. A turn by the length of a vector of three
 * such numbers takes the average to ⅓(1 + 2(1 − v)e^{−v/2}), which is e^{−a} for v = a only as long as a is small.
 */
export function shakeOf(a) {
  let v = a;
  for (let k = 0; k < 4; k++) v += ((1 + 2 * (1 - v) * exp(-v / 2)) / 3 - exp(-a)) / (exp(-v / 2) * (1 - v / 3)); // Newton's
  return v;
}

/**
 * Qubits that each stay pure, and whose average is the arrow of `imageOf`. Noise in the phase and noise from all sides turn each one by small
 * random angles. A qubit that loses its energy does so in one jump that gives off a quantum, and as long as none has come, 1 gets less likely.
 *
 * The luck is thrown once, so that a time always shows the same qubits, and they move only a little when a setting does. For each kind of noise by itself
 * the average is right at every time, within a step too, but for the luck. Where kinds that do not commute act together they take turns, the outer ones in
 * halves: a leak, the turning, the blur, the turning and the leak. That is off by the square of a step, less than 0.01 for all that the lab can be set to.
 */
export class Single {
  /** `luck` is from `throwLuck`. They all start at the place `from`, and at `end` the luck runs out. */
  constructor(luck, noise, from, end, count) {
    Object.assign(this, { luck, noise, dt: end / LUCK.steps, count, rows: [new Float32Array(3 * count)] });
    for (let i = 0; i < count; i++) this.rows[0].set(from, 3 * i);
    this.axis = AXES.map((a) => (a === (noise.axis ?? "z") ? 1 : 0));
  }
  /** Where all of them are at a time: x, y and z of one after the other. */
  at(t) {
    const steps = min(max(t / this.dt, 0), LUCK.steps);
    const whole = min(floor(steps + 1e-9), LUCK.steps);
    while (this.rows.length <= whole) this.rows.push(this.#step(this.rows.at(-1), this.rows.length - 1, 1));
    const rest = steps - whole;
    return rest > 1e-6 ? this.#step(this.rows[whole], whole, rest) : this.rows[whole].slice();
  }
  /** The share `part` of step k. The same luck counts for all of it, and random turns grow as the root of the time, so a jump stays done. */
  #step(from, k, part) {
    const { noise: { dephase = 0, depolarise = 0, damp = 0, warm = 0, turning = 0 }, dt, count, luck, axis: [u0, u1, u2] } = this;
    const out = new Float32Array(from.length);
    const swing = -PI * turning * dt * part; // half of it
    const [across, aside] = [cos(swing), sin(swing)];
    const blur = sqrt(2 * dephase * dt * part);
    const shake = sqrt(shakeOf(depolarise * dt * part));
    const lost = 1 - exp((-damp * dt * part) / 2); // in each half
    const kept = sqrt(1 - lost);
    for (let i = 0; i < 3 * count; i += 3) {
      const q = (k * LUCK.qubits + i / 3) * EACH;
      for (let j = 0; j < 3; j++) one[j] = from[i + j];
      if (lost) leak(lost, kept, warm, luck[q + 4], luck[q + 5]);
      if (swing) turn(0, 0, 1, across, aside);
      if (blur) turn(u0, u1, u2, cos(blur * luck[q]), sin(blur * luck[q]));
      if (shake) {
        const long = length(luck[q + 1], luck[q + 2], luck[q + 3]) || 1;
        turn(luck[q + 1] / long, luck[q + 2] / long, luck[q + 3] / long, cos(shake * long), sin(shake * long));
      }
      if (swing) turn(0, 0, 1, across, aside);
      if (lost) leak(lost, kept, warm, luck[q + 6], luck[q + 7]);
      const size = length(one[0], one[1], one[2]) || 1; // rounding errors only
      for (let j = 0; j < 3; j++) out[i + j] = one[j] / size;
    }
    return out;
  }
}
export const meanOf = (points) => {
  const sum = [0, 0, 0];
  points.forEach((v, q) => (sum[q % 3] += v));
  return sum.map((v) => (3 * v) / points.length);
};
