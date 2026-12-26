// Light in pulses, from a laser that parts/laser.js has worked out: one that is held back and let go, one whose modes run in step, and the comb of frequencies that the second makes. Nothing here draws.
// SI units. docs/laser.md derives what is here.

const { PI, abs, acosh, atan, cos, cosh, exp, hypot, log, max, min, sin, sqrt } = Math;
const C = 299792458;
const TAU = 2 * PI;

// --- held back and let go ---------------------------------------------------------------------------------------------------------
/** The gain that a pulse leaves behind when it finds `g`, both against threshold: g − f = ln(g/f), f < 1 < g. */
export function left(g) {
  if (!(g > 1)) return g;
  if (g > 690) return 0; // less than a number here can say
  let f = g > 1.5 ? exp(-g) * g : 2 - g; // Newton from below, where the curve is steeper than its chord
  for (let k = 0; k < 60; k++) {
    const by = (f - log(f) - (g - log(g))) / (1 - 1 / f);
    f = min(max(f - by, f / 4), 1 - 1e-12);
    if (abs(by) < 1e-15 * f) break;
  }
  return f;
}
/**
 * A laser whose cavity is shut for most of the time and opened `rate` times a second, for as long as a pulse needs. The atoms and the light go as in `switchOn`, and nothing is pumped while a pulse lasts.
 *   over, life { atom, light, steep }, power    as parts/laser.js gives them, for the laser when it runs steadily
 * Gives the gain before and after, the energy of a pulse (J), its highest power (W), how long it is at half of that (s), and `shape`: [s, W, gain] through the pulse.
 */
export function giant({ over, life, power }, rate, points = 320) {
  const { atom, light, steep } = life;
  const gain = (x) => 1 + steep * (x - 1);
  const fades = exp(-1 / (rate * atom));
  // From pulse to pulse until each finds what the last one did. It closes in by at least `fades` a time, so look for where it stands still.
  const finds = (x) => over - (over - x) * fades; // the excitation after a wait that began with x
  const leaves = (x) => { const g = gain(x); return g > 1 ? 1 + (left(g) - 1) / steep : x; };
  let [lo, hi] = [1, over];
  for (let k = 0; k < 60; k++) {
    const x = (lo + hi) / 2;
    if (finds(leaves(x)) > x) lo = x;
    else hi = x;
  }
  const before = (lo + hi) / 2;
  const g = gain(before);
  const f = left(g);
  if (!(over > 1) || g < 1 + 1e-6) return { works: false, before: g, after: g, energy: 0, peak: 0, lasts: 0, shape: [] };
  const each = power / (over - 1); // W for a unit of light
  const floor = f ? log(f) : log(g) - g; // The gain goes down to so little after a strong pulse that only its logarithm w can be followed.
  const strong = (w) => (atom / (steep * light)) * (g - exp(w) - log(g) + w); // the light when the gain is down to e^w
  const energy = each * (atom / steep) * (g - f); // which is ln(g/f)
  const peak = each * strong(0);
  /** The time that the gain takes from e^a to e^b, by the slope dw/dt = −steep·s/τ. */
  const takes = (a, b, n = 200) => {
    let sum = 0;
    for (let i = 0; i < n; i++) { sum += 1 / strong(a + (b - a) * ((i + 0.5) / n)); }
    return (((a - b) / n) * sum * atom) / steep;
  };
  const crosses = (from, to) => { // where the light is half of its highest
    for (let k = 0; k < 60; k++) { const w = (from + to) / 2; if (strong(w) < strong(0) / 2) from = w; else to = w; }
    return (from + to) / 2;
  };
  const [up, down] = [crosses(log(g), 0), crosses(floor, 0)];
  const lasts = takes(up, down, 400);
  // The pulse in time, forward and backward from its highest point.
  const shape = [[0, peak, 1]];
  for (const [way, limit] of [[1, floor], [-1, log(g)]]) {
    let [w, t] = [0, 0];
    for (let i = 0; i < points; i++) {
      const next = w + (limit - w) * 0.025;
      t += way * abs(takes(max(w, next), min(w, next), 6));
      w = next;
      const now = [t, each * strong(w), exp(w)];
      if (way > 0) shape.push(now);
      else shape.unshift(now);
      if (strong(w) < 1e-3 * strong(0)) break;
    }
  }
  return { works: true, before: g, after: f, energy, peak, lasts, shape, takes: 1 - f / g };
}

// --- modes in step ----------------------------------------------------------------------------------------------------------------
/** Kerr's index of the crystals in m²/W: how much a watt on a square metre adds to the index. */
export const KERR = Object.freeze({ ndyag: 6e-20, ybyag: 6e-20, tisa: 3e-20 });
export const SECH = 2 * acosh(Math.SQRT2); // the full width at half height of sech²(t)

/**
 * The pulse that comes back to itself in every round trip, after Haus: sech(t/T)^(1 + iβ), where
 *
 *     (D_g + iD)(1 + iβ)(2 + iβ)/T² = q/2 − iφ.
 *
 *   filter   D_g in s²: what the gain, and what else picks the wavelength, takes from a wide spectrum, for the amplitude
 *   gdd      group delay dispersion of a round trip in s², so D = gdd/2
 *   depth    q: how much less the top of the pulse loses in a round trip than weak light, for the power
 *   phase    how much a watt turns the light's phase in a round trip, in rad/W
 *   energy   of the pulse on its way round, in J. Its highest power is energy/2T, and φ is that times `phase`
 * Gives null if nothing fits, and else T, β, `lasts` (full width at half height), `wide` (of the spectrum, in Hz), `turns` (φ) and `calm`: whether weak light beside the pulse dies out.
 */
export function locked({ filter, gdd, depth, phase, energy }) {
  const D = gdd / 2;
  const size = hypot(filter, D);
  const slant = atan(D / filter);
  const at = (T) => {
    const turns = (phase * energy) / (2 * T);
    const R = (2 * turns) / depth;
    const angle = -atan(R) - slant; // that (1 + iβ)(2 + iβ) must have
    // tan(angle) = 3β/(2 − β²), and β has the sign of the angle.
    const beta = abs(angle) < 1e-12 ? 0 : chirp(angle);
    const square = (2 * size * sqrt((1 + beta * beta) * (4 + beta * beta))) / (depth * sqrt(1 + R * R));
    return { T, beta, turns, square };
  };
  // From long pulses to short ones: the first that fits. T = 1 ns is longer than any here.
  let was = at(1e-9);
  let found = null;
  for (let k = 1; k <= 560 && !found; k++) {
    const now = at(1e-9 * 10 ** (-k / 70));
    if (now.square > now.T ** 2 && was.square <= was.T ** 2) {
      let [lo, hi] = [now.T, was.T];
      for (let j = 0; j < 60; j++) { const mid = sqrt(lo * hi); if (at(mid).square > mid * mid) lo = mid; else hi = mid; }
      found = at(sqrt(lo * hi));
    }
    was = now;
  }
  if (!found) return null;
  const { T, beta, turns } = found;
  return { T, beta, turns, lasts: SECH * T, wide: acosh(2 + cosh(PI * beta)) / (PI * PI * T), calm: filter * (1 - beta * beta) - 2 * beta * D > 0, spare: (filter * (1 - beta * beta) - 2 * beta * D) / (T * T) };
}
/** The β at which (1 + iβ)(2 + iβ) points along `angle`, between −π and π. */
export function chirp(angle) {
  const c = cos(angle) / sin(angle); // β² + 3cβ − 2 = 0
  const s = sqrt(2.25 * c * c + 2);
  return angle > 0 ? -1.5 * c + s : -1.5 * c - s;
}
/** The spectrum of such a pulse at ω from its middle, against that at the middle. */
export const spectrum = (omega, { T, beta }) => (1 + cosh(PI * beta)) / (cosh(PI * omega * T) + cosh(PI * beta));

// --- the comb ---------------------------------------------------------------------------------------------------------------------
/** The index of fused silica and its slope dn/dλ in 1/m, for λ in m in vacuum: Malitson (1965). */
export function silica(lambda) {
  const l = lambda * 1e6;
  let [sum, slope] = [1, 0];
  for (const [b, c] of [[0.6961663, 0.0684043], [0.4079426, 0.1162414], [0.8974794, 9.896161]]) {
    const d = l * l - c * c;
    sum += (b * l * l) / d;
    slope -= (2 * b * l * c * c) / (d * d);
  }
  const n = sqrt(sum);
  return { n, slope: (slope / (2 * n)) * 1e6 };
}
/**
 * The two frequencies that fix a comb, f_n = n·spacing + offset. In glass the waves run ahead of the pulse that they make up, by L(n_g − n) = −Lλ·dn/dλ on the way through. What that is over whole waves
 * shifts all teeth by the same share of their spacing. `start` is that share with no glass, an accident of the cavity.
 */
export function comb({ spacing, lambda, glass, start = 0.3 }) {
  const slips = start + (-2 * glass * silica(lambda).slope); // in waves, in a round trip, for glass passed twice
  const share = ((slips % 1) + 1) % 1;
  return { spacing, offset: share * spacing, slips: share, tooth: Math.round((C / lambda) / spacing - share), glass: -1 / (2 * silica(lambda).slope) };
}
