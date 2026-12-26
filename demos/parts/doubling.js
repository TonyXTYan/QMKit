// A poled crystal in the beam of a laser: what light of half the wavelength comes out of it, steady or in pulses. The crystal itself is js/crystals.js. Nothing here draws. SI units, but where a
// name says otherwise.

import { crystals, cut, doubleBeam, given, matchPeriod, matchTemperature } from "../../js/crystals.js";

const { abs, cosh, exp, log, max, min, sqrt } = Math;
const C = 299792458;
export const ROOM = 40; // °C, the temperature for which a crystal is poled

/** Whether the measured indices of a crystal reach down to half this wavelength, in nm. */
export const reaches = (crystal, lambda) => lambda / 2000 >= crystals[crystal].from;

/**
 * How well the light that pulses of sech²(t/T) leave behind in each slice of a crystal overlaps at its end, if the doubled pulse falls behind by `slip` = delay/T over the whole length. `beta` is
 * the sweep of colour, as in sech^{1 + iβ}. 1 if nothing slips. ∫∫ G(slip(z − z′)) dz dz′ with G the overlap of the doubled pulse with itself.
 */
export function together(slip, beta = 0) {
  const q = abs(slip);
  if (q < 1e-6) return 1;
  const own = (x) => { // for x ≥ 0
    if (x < 1e-3) return 1;
    let sum = 0;
    const [from, step] = [-9 - x, 0.09];
    for (let t = from; t <= 9; t += step) {
      const [a, b] = [1 / cosh(t), 1 / cosh(t + x)];
      sum += a * a * b * b * Math.cos(2 * beta * log(a / b));
    }
    return (sum * step) / (4 / 3);
  };
  // 2∫₀¹ (1 − u) G(qu) du, but only as far as G reaches
  const end = min(1, 12 / q);
  const n = 48;
  let all = 0;
  for (let i = 0; i <= n; i++) {
    const u = (end * i) / n;
    all += (i === 0 || i === n ? 1 : i % 2 ? 4 : 2) * (1 - u) * own(q * u);
  }
  return max((2 * all * end) / (3 * n), 0);
}

/** The mean of `given` over a pulse, weighed by its power: how much of its energy is doubled. `weak` is at the top. `shape` is a list of [time, power], or nothing for sech². */
export function overPulse(weak, shape = null) {
  const points = shape ?? SECH;
  let [got, all] = [0, 0];
  const top = max(...points.map((r) => r[1]));
  for (let i = 1; i < points.length; i++) {
    const [[a, p], [b, q]] = [points[i - 1], points[i]];
    const f = (v) => v * given((weak * v) / top);
    got += ((f(p) + f(q)) / 2) * (b - a);
    all += ((p + q) / 2) * (b - a);
  }
  return all ? got / all : 0;
}
const SECH = Array.from({ length: 161 }, (_, i) => { const t = (i - 80) / 10; return [t, 1 / cosh(t) ** 2]; });

/** The crystal as it is poled: right for doubling `made` nm at 40 °C. In µm. */
export const poledFor = (crystal, made) => matchPeriod({ crystal, type: "0", temperature: ROOM }, { pump: made / 2000 });

/**
 * What comes out behind a crystal. `power` in W and `lambda` in nm of the light that goes in, `length` of the crystal and `waist` in m, `oven` in °C. For pulses `pulse` holds
 * `{ kind: "lock", T, peak, beta }` or `{ kind: "gate", peak, shape }`, with the peak power outside. Gives null for light that the crystal's indices don't reach.
 */
export function doubled({ crystal, made, oven, length, waist, lambda, power, pulse = null }) {
  if (!reaches(crystal, lambda) || !reaches(crystal, made)) return null;
  const [fundamental, long, wide] = [lambda / 1000, length * 1e6, waist * 1e6];
  const period = poledFor(crystal, made);
  const at = (temperature) => cut({ crystal, type: "0", period, temperature });
  const strong = pulse ? pulse.peak : power;
  const weak = (temperature) => doubleBeam(at(temperature), { fundamental, length: long, waist: wide, power: strong }).weak;
  const share = (temperature) => {
    const it = at(temperature);
    const beam = doubleBeam(it, { fundamental, length: long, waist: wide, power: strong });
    // The doubled pulse is slower than the one that makes it
    const delay = ((it.groupIndex(it.pump, fundamental / 2) - it.groupIndex(it.signal, fundamental)) * length) / C;
    const keeps = pulse?.kind === "lock" ? together(delay / pulse.T, pulse.beta) : 1;
    return { ...beam, delay, keeps, share: pulse ? overPulse(beam.weak * keeps, pulse.shape ?? null) : beam.share };
  };
  const now = share(oven);
  const { coldest, hottest } = crystals[crystal];
  const flat = matchTemperature({ crystal, type: "0", period }, { pump: fundamental / 2 }); // for a wide beam
  // How far from the best temperature sin x/x is down to half: Δk·L/2 = 1.392
  const slope = flat === null ? 0 : abs(missing(at(min(flat + 0.5, hottest)), fundamental) - missing(at(max(flat - 0.5, coldest)), fundamental)) / (min(flat + 0.5, hottest) - max(flat - 0.5, coldest));
  const width = slope ? (2 * 2 * 1.39156) / (slope * long) : null;
  // A focused beam gets ahead of itself on its way through the focus, so it wants the crystal a little out of step
  let best = flat;
  if (flat !== null && width) {
    let [lo, hi] = [max(flat - width, coldest), min(flat + width, hottest)];
    for (let k = 0; k < 24; k++) {
      const [a, b] = [lo + (hi - lo) / 3, hi - (hi - lo) / 3];
      if (weak(a) < weak(b)) lo = a;
      else hi = b;
    }
    best = (lo + hi) / 2;
  }
  return { ...now, lambda: lambda / 2, power: power * now.share, left: power * (1 - now.share), period, best, width, at: (temperature) => share(temperature).share * power, coldest, hottest };
}
const missing = (it, fundamental) => {
  const k = (p, l) => (2 * Math.PI * it.index(p, l)) / l;
  return k(it.pump, fundamental / 2) - 2 * k(it.signal, fundamental) - it.grating;
};
