// A laser put together from parts: what each combination of gain, mirrors, grating, filter and amplifier gives, and why. Nothing here draws. SI units, but where a name says otherwise.
//
// A laser on a chip has light going round in the chip and, if something outside sends light back, in the space outside as well. Whatever stands on one side of the chip is one mirror whose
// reflectivity depends on the frequency,
//
//     r(ν) = (r₂ + r_x e^{iθ}) / (1 + r₂ r_x e^{iθ}),     θ = 4πνL_x/c,
//
// with r₂ the facet and r_x what comes back from outside. A mode is a frequency at which the light is in step with itself after a round trip. The one that needs the least gain is the one that lases.
// A crystal between two mirrors has only the outer cavity. docs/laser.md derives what is here.

const { PI, abs, asin, atan2, ceil, cos, exp, floor, hypot, log, max, min, round, sin, sqrt } = Math;
export const C = 299792458;
export const H = 6.62607015e-34;
export const Q = 1.602176634e-19;
const TAU = 2 * PI;

// --- what can be bought ---------------------------------------------------------------------------------------------------------
/**
 * Lasers and gain on a chip. Lengths in m, losses and gains in 1/m, λ in nm.
 *   peak, hot      where the gain is largest at 25 °C and no current, and how far that moves in nm/K
 *   back, front    reflectivities of the two facets. Outside mirrors stand before the front one
 *   loss, gain, clear, bend   the gain is gain·ln(I/clear) − bend·(λ − peak)², less the loss
 *   turn           how much the frequency of a mode of the chip falls with a kelvin, as a share of itself
 *   heat           how much warmer the junction gets with an ampere, in K/A
 *   warm           clear grows by a factor e over this many K
 *   made           photons for each electron over threshold
 */
export const CHIPS = Object.freeze({
  diode: { long: 0.25e-3, n: 3.5, back: 0.85, front: 0.02, peak: 777.9, hot: 0.254, loss: 1000, gain: 6900, clear: 8e-3, bend: 29, turn: 7.8e-5, heat: 100, warm: 120, made: 0.76, most: 0.15 },
  coated: { long: 0.25e-3, n: 3.5, back: 0.85, front: 1e-4, peak: 777.9, hot: 0.254, loss: 1000, gain: 6900, clear: 8e-3, bend: 29, turn: 7.8e-5, heat: 100, warm: 120, made: 0.76, most: 0.15 },
  dfb: { long: 1e-3, n: 3.5, back: 0.9, front: 0.03, peak: 777.9, hot: 0.2, loss: 1000, gain: 5000, clear: 20e-3, bend: 29, turn: 6.5e-5, heat: 48, warm: 120, made: 0.95, most: 0.15, line: 780 },
  chip: { long: 3e-3, n: 3.5, back: 0.1, front: 1e-5, peak: 1079, hot: 0.33, loss: 100, gain: 1430, clear: 32e-3, bend: 0.78, turn: 6.6e-5, heat: 12.4, warm: 200, made: 0.9, most: 0.6 },
});
/**
 * Crystals, pumped by light. `sigma` is the cross section in m² for emission and absorption together, at the line's top, and `slope` how it falls with a kelvin, `takes` what the crystal takes of its own light when nothing pumps it, in 1/m,
 * `gives` the share of `sigma` that is emission, 1 if not said, `lives` how long an atom stays excited, `wide` the full width of the line in nm.
 */
export const CRYSTALS = Object.freeze({
  ndyag: { peak: 1064.2, wide: 0.6, sigma: 2.8e-23, takes: 0, lives: 228e-6, pump: 808, n: 1.82, long: 10e-3, loss: 0.3 },
  ybyag: { peak: 1030, wide: 9.7, sigma: 2.436e-24, gives: 0.944, takes: 187, lives: 951e-6, pump: 940, n: 1.82, long: 2e-3, loss: 0 },
  tisa: { peak: 796, wide: 222, sigma: 3.0e-23, takes: 0, lives: 3.2e-6, pump: 532, n: 1.76, long: 10e-3, loss: 0 },
});
export const isChip = (gain) => Object.hasOwn(CHIPS, gain);

// --- light that comes back ------------------------------------------------------------------------------------------------------
/** The share of a Gaussian beam of radius w that is still in the same beam after it was turned by `angle`: |∫E*E′|² = exp(−(πwα/λ)²). */
export const tilted = (w, angle, lambda) => exp(-(((PI * w * angle) / lambda) ** 2));
/** The angle, in radians, at which a grating with this many lines to the metre sends λ straight back: λ = 2d sin θ. NaN if none does. */
export const littrow = (lambda, lines) => asin((lambda * lines) / 2);
/** How far λ may be off, in m, before exp(−1) of the light comes back into the beam: the first order turns by dλ/(d cos θ). */
export const gratingWidth = (lambda, lines, w) => (lambda * cos(littrow(lambda, lines))) / (PI * w * lines);

/** Whether the far end is a grating so fine that it sends λ back at no angle at all. */
const toofine = (p) => p.end === "grating" && p.tune * 1e-9 * p.lines >= 2;

/** The part of θ that ends up in r: D = z(1 − r₂²)/((r₂ + z)(1 + r₂z)) with z = r_x e^{iθ}. Then d ln r = D d ln z. As [Re r, Im r, Re D, Im D]. */
export function compound(r2, rx, theta) {
  const [a, b] = [rx * cos(theta), rx * sin(theta)];
  const [n, d] = [[r2 + a, b], [1 + r2 * a, r2 * b]];
  const size = d[0] ** 2 + d[1] ** 2;
  const r = [(n[0] * d[0] + n[1] * d[1]) / size, (n[1] * d[0] - n[0] * d[1]) / size];
  const both = [n[0] * d[0] - n[1] * d[1], n[0] * d[1] + n[1] * d[0]];
  const s = both[0] ** 2 + both[1] ** 2 || 1e-300;
  const k = 1 - r2 * r2;
  return [r[0], r[1], (k * (a * both[0] + b * both[1])) / s, (k * (b * both[0] - a * both[1])) / s];
}

/** What stands in front of a chip, as a function of frequency: the amplitude r_x and its slope d ln r_x/dν, how much gets out, and the time to there and back. */
function outside(p, chip) {
  if (chip.line || !p.lens || p.end === "none" || toofine(p)) return null;
  const lambda = p.tune * 1e-9;
  const w = p.end === "eye" ? 10e-6 : p.beam;
  const back = p.reflect * p.couple * tilted(w, 2 * p.tilt, lambda);
  const at = C / lambda;
  const grating = p.end === "grating";
  const lineWide = grating ? (gratingWidth(lambda, p.lines, p.beam) * at) / lambda : Infinity; // 1/e in frequency
  const filterWide = p.filter ? (p.pass * 1e-9 * at) / lambda / 2 : Infinity; // half width at half height
  const wide = min(lineWide * 4.6, filterWide * 16);
  return {
    at, wide, length: p.length + p.piezo, round: (2 * (p.length + p.piezo)) / C, back,
    amplitude(nu) {
      const [x, y] = [(nu - at) / lineWide, (nu - at) / filterWide];
      return sqrt(back) * exp(-x * x / 2) * (p.filter ? CLEAR_FILTER / (1 + y * y) : 1);
    },
    slope(nu) {
      const [x, y] = [(nu - at) / lineWide, (nu - at) / filterWide];
      return (grating ? -x / lineWide : 0) - (p.filter ? (2 * y) / (1 + y * y) / filterWide : 0);
    },
    /** What gets through to the outside of what leaves the chip. */
    through(nu) {
      const y = (nu - at) / filterWide;
      return (1 - p.reflect) * (p.filter ? CLEAR_FILTER / (1 + y * y) : 1);
    },
  };
}
export const CLEAR_FILTER = 0.9; // what a filter lets through at its best

// --- a chip ---------------------------------------------------------------------------------------------------------------------
const PLAIN = { alpha: 4, spread: 2 };

/**
 * What a laser on a chip does. `p` holds
 *   gain ("diode", "coated", "dfb", "chip"), current in A, temp in °C
 *   lens, filter (true or false), end ("none", "coupler", "eye", "grating"), reflect, tilt in rad, length and piezo in m, tune in nm
 *   beam (radius in m), couple, lines (1/m), pass (nm), alpha, spread, back (another reflectivity for the back facet)
 */
export function chipLaser(p) {
  const chip = { ...CHIPS[p.gain], ...(p.back === undefined ? {} : { back: p.back }) };
  const { long, n, loss, gain, bend } = chip;
  const { alpha, spread } = { ...PLAIN, ...p };
  const [rl, r2] = [sqrt(chip.back), sqrt(chip.front)];
  const warmer = p.temp - 25 + chip.heat * p.current; // of the junction, against 25 °C
  const peak = chip.peak + chip.hot * warmer;
  const within = (2 * n * long) / C;
  const bare = loss + log(1 / (rl * r2)) / long; // what the chip needs alone
  const top = C / (peak * 1e-9);
  // A mode of the chip alone stands at `home`, which moves with the junction's temperature. How far from the peak it is at 25 °C is an accident of the chip.
  const home = (C / ((chip.line ?? chip.peak) * 1e-9)) * (1 - chip.turn * warmer);
  const out = outside(p, chip);
  const falls = (nu) => bend * ((C / nu) * 1e9 - peak) ** 2; // how much less gain there is than at the peak
  const clear = chip.clear * exp((warmer - chip.heat * 0.03) / chip.warm);
  const starts = (need) => clear * exp(need / gain);

  /** All there is to know at one frequency: the phase of a round trip, in turns, the gain that lasing here takes, and how the phase grows. */
  function look(nu) {
    const rx = out ? out.amplitude(nu) : 0;
    const theta = out ? TAU * ((nu * out.round) % 1) : 0;
    const [a, b, re, im] = compound(r2, rx, theta);
    const size = hypot(a, b);
    const need = loss + log(1 / (rl * size)) / long;
    const phase = TAU * (nu - home) * within + atan2(b, a) - alpha * (need - bare) * long;
    const sx = out ? out.slope(nu) / TAU : 0;
    const grows = 1 + ((out ? out.round : 0) * (re - alpha * im) + sx * (im + alpha * re)) / within; // F: how many times as slowly the frequency follows the chip
    return { nu, rx, theta, size, need, phase, grows, pull: re - alpha * im };
  }
  const modes = [];
  const cost = (it) => it.need + falls(it.nu);
  if (chip.line) modes.push(look(home));
  else {
    // The chip's own modes, where nothing comes back from outside.
    const gap = 1 / within;
    const reach = sqrt((1.5 * gain) / bend) * 1e-9 * (top / (peak * 1e-9));
    const lonely = (nu) => !out || abs(nu - out.at) > out.wide;
    for (let m = ceil((top - reach - home) / gap); home + m * gap < top + reach; m++) if (lonely(home + m * gap)) modes.push(look(home + m * gap));
    if (out) {
      const [from, to] = Number.isFinite(out.wide) ? [out.at - out.wide, out.at + out.wide] : [top - max(3 * gap, 25 / out.round), top + max(3 * gap, 25 / out.round)];
      const step = 1 / (out.round + within) / 14;
      const count = min(ceil((to - from) / step), 40000);
      const by = (to - from) / count;
      const fold = (x) => x - TAU * round(x / TAU);
      /** Looks for modes between two frequencies, more finely where the phase turns fast, as it does where the two reflections nearly cancel. */
      const between = (was, now, deeper) => {
        const [a, b] = [fold(was.phase), fold(now.phase)];
        if (deeper && abs(fold(b - a)) > 0.8) {
          const mid = look((was.nu + now.nu) / 2);
          between(was, mid, deeper - 1);
          between(mid, now, deeper - 1);
        } else if (a < 0 && b >= 0 && b - a < PI) { // it comes into step here, and with the right slope to be stable
          let [lo, hi] = [was.nu, now.nu];
          let at = now;
          for (let k = 0; k < 40 && hi - lo > 1; k++) {
            at = look((lo + hi) / 2);
            if (fold(at.phase) < 0) lo = at.nu;
            else hi = at.nu;
          }
          if (at.grows > 0) modes.push(at);
        }
      };
      let was = look(from);
      for (let i = 1; i <= count; i++) {
        const now = look(from + i * by);
        between(was, now, 5);
        was = now;
      }
    }
  }
  modes.sort((a, b) => cost(a) - cost(b));
  const best = modes[0];
  const need = cost(best);
  const threshold = starts(need);
  const hv = H * best.nu;
  const over = max(p.current - threshold, 0);
  const speed = C / n;
  const mirror = log(1 / (rl * best.size)) / long;
  const inside = chip.made * (hv / Q) * over; // power made
  const leaves = (inside * mirror) / (mirror + loss);
  const front = ((1 - best.size ** 2) * rl) / ((1 - best.size ** 2) * rl + (1 - rl * rl) * best.size); // the share of it that goes to the front
  const passes = out ? ((1 - chip.front) * out.through(best.nu)) / (1 + 2 * r2 * best.rx * cos(best.theta) + (r2 * best.rx) ** 2) / (1 - best.size ** 2) : 1;
  const [ahead, behind] = [leaves * front * passes, leaves * (1 - front)];
  const photons = leaves / (hv * speed * mirror); // in the chip
  const born = spread * speed * best.need; // a photon by chance, a second
  const quantum = over > 0 ? (born * (1 + alpha ** 2)) / (4 * PI * photons) / best.grows ** 2 : NaN;
  // The others get only light by chance, and as much as their lack of gain lets stay.
  const lines = modes.slice(1).map((m) => ({ nu: m.nu, share: over > 0 ? born / (speed * max(cost(m) - need, 1e-12)) / photons : 0 }));
  const second = max(...lines.map((l) => l.share), 0);
  return {
    kind: "chip", works: over > 0, nu: best.nu, lambda: C / best.nu, threshold, over: p.current / threshold, power: p.gain === "chip" ? behind : ahead, other: p.gain === "chip" ? ahead : behind,
    lost: leaves - ahead - behind, made: inside, need: best.need, best, modes, lines, peak, warmer, bare, quantum, second,
    outside: out, feedback: out ? out.amplitude(best.nu) ** 2 : 0, slowed: best.grows,
    spacing: out ? 1 / (out.round + within) : 1 / within, chipSpacing: 1 / within,
    ring: 1 / (TAU * photonLife(speed, best.need, best.grows)), // the full width of the cavity with nothing in it
    moves: { // of the frequency, in Hz for 1 A, 1 K and 1 m
      current: (-home * chip.turn * chip.heat) / best.grows, temp: (-(C / ((chip.line ?? chip.peak) * 1e-9)) * chip.turn) / best.grows, length: out ? (-best.nu * (2 / C) * best.pull) / (within * best.grows) : 0,
    },
    gainAt: (nu) => gain * log(max(min(p.current, threshold), 1e-6) / clear) - falls(nu), needAt: (nu) => look(nu).need, life: { atom: 2e-9, light: photonLife(speed, best.need, best.grows), steep: gain / need },
  };
}
const photonLife = (speed, need, slowed) => max(slowed, 1) / (speed * need);

// --- a crystal between two mirrors -----------------------------------------------------------------------------------------------
/** ABCD matrices act on [height, angle]. */
const times = ([a, b, c, d], [e, f, g, h]) => [a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h];
const free = (l) => [1, l, 0, 1];
const bounce = (r) => [1, 0, -2 / r, 1];
/** The two numbers that tell whether light stays between two mirrors, g = 1 − L/R, for a length without a crystal. */
export const stability = (length, r1, r2) => [1 - length / r1, 1 - length / r2];
/**
 * The beam that comes back to itself between two mirrors: its radius at a distance `at` from the first one, and on both. Null if there is none, because the light walks out sideways.
 * `length` is the length for a ray, in which a crystal counts as its length over its index.
 */
export function cavityMode(length, r1, r2, lambda, at = 0) {
  const [g1, g2] = stability(length, r1, r2);
  if (!(g1 * g2 > 0 && g1 * g2 < 1)) return null;
  const [a, b, , d] = [free(length - at), bounce(r2), free(length), bounce(r1), free(at)].reduce((m, next) => times(next, m));
  const [a0, b0, , d0] = [free(length), bounce(r2), free(length), bounce(r1)].reduce((m, next) => times(next, m));
  const [a1, b1, , d1] = [free(length), bounce(r1), free(length), bounce(r2)].reduce((m, next) => times(next, m));
  const radius = (A, B, D) => sqrt((lambda * abs(B)) / (PI * sqrt(max(1 - ((A + D) / 2) ** 2, 1e-18))));
  return { here: radius(a, b, d), first: radius(a0, b0, d0), second: radius(a1, b1, d1), g1, g2 };
}
/** How far from the middle the light runs, at a distance `at` from the first mirror, once the mirrors are turned by these angles: along the line through both centres of curvature. */
export function wander(length, r1, r2, tilt1, tilt2, at) {
  const [g1, g2] = stability(length, r1, r2);
  const k = length / (1 - g1 * g2);
  const [x1, x2] = [k * (g2 * tilt1 + tilt2), k * (tilt1 + g1 * tilt2)];
  return { first: x1, second: x2, here: x1 + ((x2 - x1) * at) / length };
}
// Points and weights of Gauss and Legendre on (0, 1).
const RULE = (() => {
  const n = 24;
  return Array.from({ length: n }, (_, i) => {
    let x = cos((PI * (i + 0.75)) / (n + 0.5));
    let slope = 1;
    for (let k = 0; k < 50; k++) {
      let [p0, p1] = [1, x];
      for (let j = 2; j <= n; j++) [p0, p1] = [p1, ((2 * j - 1) * x * p1 - (j - 1) * p0) / j];
      slope = (n * (x * p1 - p0)) / (x * x - 1);
      const by = p1 / slope;
      x -= by;
      if (abs(by) < 1e-15) break;
    }
    return [(1 - x) / 2, 1 / ((1 - x * x) * slope * slope)];
  });
})();
/** a∫₀¹ uᵃ/(1 + Su) du: how much of the pumped crystal's gain a beam still finds once it is S times as strong as saturates it. a is (radius of the beam / radius of the pump)². */
export function shared(a, s) {
  // With v = uᵃ the kink at 0 is gone where a is small. Where a is large nearly all of it sits next to u = 1, and v = uᵃ⁺¹ spreads that out.
  if (a < 1) return RULE.reduce((sum, [v, w]) => sum + (w * v ** (1 / a)) / (1 + s * v ** (1 / a)), 0);
  if (a > 30) return (a / (a + 1)) * RULE.reduce((sum, [v, w]) => sum + w / (1 + s * v ** (1 / (a + 1))), 0);
  return RULE.reduce((sum, [u, w]) => sum + (a * w * u ** a) / (1 + s * u), 0);
}
/** ∫₀¹ du/(1 + Su), the same for what an evenly filled crystal takes. */
export const evenly = (s) => (s < 1e-6 ? 1 - s / 2 : log(1 + s) / s);

/**
 * What a crystal between two mirrors does. `p` holds gain ("ndyag", "ybyag", "tisa"), pump (the W that the crystal takes up), spot (radius of the pump in m), length (from mirror to mirror in m),
 * piezo, curve1 and curve2 (radii of the mirrors in m, Infinity if flat), tilt and tilt1 in rad, reflect (of the front mirror), lossy (other losses in a round trip), filter, tune, pass, and
 * mirror and end ("none" if one is missing).
 */
export function crystalLaser(p) {
  const it = CRYSTALS[p.gain];
  const grating = p.end === "grating";
  const long = p.length + p.piezo;
  const gone = 0.01; // the crystal stands this far from the first mirror, at its middle
  const ray = long - it.long * (1 - 1 / it.n);
  const optical = long + it.long * (it.n - 1);
  const spacing = C / (2 * optical);
  const bothThere = p.mirror !== "none" && p.end !== "none";
  const r2 = grating || p.end === "eye" ? Infinity : p.curve2;
  const top = C / (it.peak * 1e-9);
  const centre = C / (p.tune * 1e-9);
  const lambda = it.peak * 1e-9;
  const blind = toofine(p);
  const mode = bothThere && !blind ? cavityMode(ray, p.curve1, r2, lambda, gone) : null;
  const wide = ((it.wide * 1e-9) / 2) * (top / lambda); // half width of the line in Hz
  const shape = (nu) => 1 / (1 + ((nu - top) / wide) ** 2);
  const sigma = it.sigma;
  const taken = it.takes * it.long;
  const base = { kind: "crystal", works: false, power: 0, other: 0, mode, spacing, optical, ray, modes: [], lines: [], peak: it.peak, sigma, over: 0, threshold: Infinity, outside: null, feedback: 0, slowed: 1, moves: { current: 0, temp: 0, length: 0 }, quantum: NaN, second: 0, warmer: 0 };
  if (!mode) return { ...base, nu: top, lambda, why: !bothThere ? "open" : blind ? "blind" : "unstable", off: null };
  const off = wander(ray, p.curve1, r2, p.tilt1, p.tilt, gone);
  const w = mode.here;
  const half = grating ? (gratingWidth(p.tune * 1e-9, p.lines, mode.second) * centre) / (p.tune * 1e-9) : Infinity;
  const filterWide = p.filter ? (p.pass * 1e-9 * centre) / (p.tune * 1e-9) / 2 : Infinity;
  const passes = (nu) => (p.filter ? CLEAR_FILTER / (1 + ((nu - centre) / filterWide) ** 2) : 1);
  const bends = (nu) => (grating ? ((nu - centre) / half) ** 2 : 0);
  /** What a round trip loses, as −ln. */
  const costs = (nu) => -log(p.reflect) + p.lossy + 2 * it.loss * it.long - 2 * log(passes(nu)) + bends(nu);
  const spare = sigma * it.lives * p.made;
  const hp = H * (C / (it.pump * 1e-9));
  const square = p.spot ** 2 + w * w;
  const aside = exp((-2 * off.here ** 2) / square);
  /** Gain in one pass at a line's top, for a beam S times as strong as saturates it. */
  const passed = (watts, s) => (spare * watts * 2 * aside * shared((w / p.spot) ** 2, s)) / (hp * PI * w * w);
  const net = (nu, watts, s) => shape(nu) * (passed(watts, s) - taken * evenly(s));
  // The modes stand `spacing` apart. The one that needs the least pumping starts.
  const needs = (nu) => ((costs(nu) / 2 / shape(nu) + taken) * hp * PI * square) / (2 * spare) / aside;
  // What it needs is a smooth curve with a dip at the line's top and one where the grating or the filter points. Look along it for the lowest place, then at the modes next to that.
  const sharp = min(half, filterWide);
  const tries = [top, centre];
  for (let k = -60; k <= 60; k++) tries.push(top + (k * (centre - top)) / 60, top + (k * wide) / 20);
  if (Number.isFinite(sharp)) for (let k = -40; k <= 40; k++) tries.push(centre + (k * sharp) / 10);
  tries.sort((a, b) => a - b);
  const low = tries.reduce((at, nu, i) => (needs(nu) < needs(tries[at]) ? i : at), 0);
  let [from, to] = [tries[max(low - 1, 0)], tries[min(low + 1, tries.length - 1)]];
  for (let k = 0; k < 60 && to - from > spacing / 4; k++) {
    const [a, b] = [from + (to - from) / 3, to - (to - from) / 3];
    if (needs(a) < needs(b)) to = b;
    else from = a;
  }
  const near = round((from + to) / 2 / spacing);
  let best = near * spacing;
  for (let m = near - 3; m <= near + 3; m++) if (needs(m * spacing) < needs(best)) best = m * spacing;
  const threshold = needs(best);
  const loss = costs(best);
  let s = 0;
  if (p.pump > threshold) {
    let [lo, hi] = [0, 1];
    while (2 * net(best, p.pump, hi) > loss) hi *= 2;
    for (let k = 0; k < 60; k++) {
      s = (lo + hi) / 2;
      if (2 * net(best, p.pump, s) > loss) lo = s;
      else hi = s;
    }
  }
  const nu = best;
  const full = (H * nu) / (sigma * shape(nu) * it.lives);
  const round_ = (s * full * PI * w * w) / 4; // the power going one way inside
  const power = round_ * (1 - p.reflect);
  const life = (2 * optical) / (C * loss);
  const ring = 1 / (TAU * life);
  const quantum = power > 0 ? (PI * H * nu * ring * ring * (-log(p.reflect) / loss)) / power * (it.gives ?? 1) * (1 + taken / max(loss / 2, 1e-12)) : NaN;
  // How many modes would have more gain than loss, had the first one not taken it.
  const ratio = p.pump / threshold;
  const span = ratio > 1 ? wide * sqrt(ratio - 1) : 0;
  const reach = min(span, p.filter ? filterWide * sqrt(max(net(best, p.pump, 0) / max(loss, 1e-9), 0)) : Infinity, grating ? half * sqrt(max(2 * net(best, p.pump, 0) - loss, 0)) : Infinity);
  return {
    ...base, works: power > 0, nu, lambda: C / nu, threshold, over: ratio, power, round: round_, off, aside, loss, life: { atom: it.lives, light: life, steep: 1 + (2 * taken) / loss }, ring, quantum, modes: [], could: 1 + 2 * floor(reach / spacing),
    grip: s, long: it.long, band: loss / 2 / (TAU * wide) ** 2 + (p.filter ? 1 / (TAU * filterWide) ** 2 : 0) + (grating ? 0.5 / (TAU * half) ** 2 : 0), moves: { current: 0, temp: 0, length: -nu / optical }, gainAt: (x) => net(x, min(p.pump, threshold), 0) * 2, needAt: costs, wide,
    slopeAt: null,
  };
}

// --- both ------------------------------------------------------------------------------------------------------------------------
export const laser = (p) => (isChip(p.gain) ? chipLaser(p) : crystalLaser(p));

/** How wide a line looks whose own shape is `lorentz` wide, smeared by a jitter with this standard deviation: the Voigt profile after Olivero and Longbothum (1977), good to 0.03 %. */
export const smeared = (lorentz, sigma) => 0.5346 * lorentz + sqrt(0.2166 * lorentz ** 2 + 8 * log(2) * sigma ** 2);
/** The jitter of the frequency, in Hz, that a noisy current (A) and shaking mirrors (m) make. */
export const jitter = (moves, noise) => hypot(moves.current * noise.current, moves.length * noise.length);

/** How far the outer mirror can move the frequency before it jumps, in Hz, with the gain, grating or filter left where they are or, for `track` = 1, moving along. */
export function hopFree(p, { track = p.track ?? 0, feed = 0, steps = 60 } = {}) {
  const start = laser(p);
  if (!start.outside) return 0;
  const gap = start.spacing;
  let total = 0;
  for (const way of [1, -1]) {
    let last = start.nu;
    for (let i = 1; i <= 40 * steps; i++) {
      const moved = (way * i * C) / start.nu / 2 / steps; // half a wavelength is one spacing of the outer cavity
      const now = laser({ ...p, piezo: p.piezo + moved, tune: C / (C / (p.tune * 1e-9) - (track * start.nu * moved) / (p.length + p.piezo)) * 1e9, current: p.current + feed * moved });
      if (abs(now.nu - last) > gap / 3) break;
      last = now.nu;
    }
    total += abs(last - start.nu);
  }
  return total;
}

// --- when it is switched on -------------------------------------------------------------------------------------------------------
/**
 * Atoms and light after the pump comes on at once, r times as strong as threshold: dx/dt = (r − x − Gs)/τ, ds/dt = ((G − 1)s + chance·x)/τ_c.
 * G = 1 + steep·(x − 1) is the gain against that at threshold. x is the excitation against that at threshold,
 * s the light, which settles at r − 1. Gives [t, x, s] at `points` even times up to `end`.
 */
export function switchOn(r, { atom, light, steep }, end, points = 400, chance = 1e-6) {
  const stiff = light / atom;
  const f = ([x, y]) => { const s = exp(y); const more = steep * (x - 1); return [r - x - (1 + more) * s, (more + (chance * x) / s) / stiff]; }; // y = ln s, so that a pulse and the darkness before it are as easy
  const out = [[0, 0, chance]];
  let v = [0, log(chance)];
  let step = min(1e-3, stiff);
  let t = 0;
  for (let i = 1; i < points; i++) {
    const to = (i * end) / (points - 1) / atom;
    for (let n = 0; t < to && n < 20000; n++) {
      const h = min(step, to - t);
      const add = (a, b, k) => [a[0] + k * b[0], a[1] + k * b[1]];
      const k1 = f(v);
      const k2 = f(add(v, k1, h / 2));
      const k3 = f(add(v, k2, h * 0.75));
      const next = [0, 1].map((j) => v[j] + (h * (2 * k1[j] + 3 * k2[j] + 4 * k3[j])) / 9);
      const k4 = f(next);
      const wrong = max(...[0, 1].map((j) => abs((h * (-5 * k1[j] + 6 * k2[j] + 8 * k3[j] - 9 * k4[j])) / 72)));
      if (wrong < 1e-5 || h < 1e-12) { v = next; t += h; }
      step = h * min(max(0.9 * (1e-5 / (wrong + 1e-300)) ** (1 / 3), 0.2), 4);
    }
    out.push([t * atom, v[0], exp(v[1])]);
  }
  return out;
}
/** The angular frequency and the damping, in 1/s, of the small swings with which the light settles: ω² = steep(r − 1)/(ττ_c) − γ², where γ = (1 + steep(r − 1))/2τ is the damping. */
export function swings(r, { atom, light, steep }) {
  const damp = (1 + steep * (r - 1)) / (2 * atom);
  const square = (steep * (r - 1)) / (atom * light) - damp * damp;
  return { omega: square > 0 ? sqrt(square) : 0, damp };
}

// --- amplifiers ------------------------------------------------------------------------------------------------------------------
/** A tapered amplifier at 780 nm: its output for a seed, after what Voigt and others measured, 140 times 2 mW and 80 times 4 mW at 1.2 A. `current` in A, λ in nm. */
export const TAPER = Object.freeze({ slope: 0.45, starts: 0.37, seed: 0.667e-3, at: 780, wide: 10, most: 2 });
export function tapered(seed, current, lambda) {
  const best = max(TAPER.slope * (current - TAPER.starts), 0);
  const fits = max(1 - ((lambda - TAPER.at) / TAPER.wide) ** 2, 0); // how much gain there is at this wavelength
  return { power: seed > 0 ? (best * fits * seed) / (seed + TAPER.seed) : 0, best, fits };
}

/** Cross sections of ytterbium in glass, in m², for absorbing and for giving light: Marciante and Zuegel's sums of Gaussians. λ in nm. */
const YB = [[180, 950, 70, 1, 0], [360, 895, 24, 1, 0], [510, 918, 22, 1, 0], [160, 971, 12, 1, 0], [2325, 975, 4, 1, 1], [160, 978, 12, 0, 1], [340, 1025, 20, 0, 1], [175, 1050, 60, 0, 1], [150, 1030, 90, 0, 1]];
export const ytterbium = (lambda) => YB.reduce(([a, e], [size, at, wide, takes, gives]) => {
  const v = size * 1e-27 * exp(-(((lambda - at) / wide) ** 2));
  return [a + takes * v, e + gives * v];
}, [0, 0]);
export const YB_LIFE = 0.84e-3;
const BINS = Array.from({ length: 71 }, (_, i) => 1000 + 2 * i); // nm, for the light that the fibre gives by itself

/**
 * An ytterbium fibre pumped at 976 nm in its cladding. The gain of every wavelength depends only on the mean share x of excited ions, ln G = Γρ L[(σₑ + σₐ)x − σₐ], and photons are neither lost
 * nor made: those that the pump and the seed leave in the fibre are those that fall out again. That fixes x. Light that the fibre gives by itself is counted at the mean x, in both directions.
 *   seed, pump in W, λ in nm, length in m, core and clad (diameters in m), takes (1/m of the pump at its weakest)
 */
export function fibre({ seed, pump, lambda, length, core = 10e-6, clad = 125e-6, takes = 6.5 / (10 * Math.log10(Math.E)) }) {
  const area = (PI * core * core) / 4;
  const [ga, gp] = [0.85, (core / clad) ** 2];
  const [pa, pe] = ytterbium(976);
  const ions = takes / (gp * pa); // 1/m³
  const load = (sa, se, g, x) => g * ions * length * ((sa + se) * x - sa);
  const [sa, se] = ytterbium(lambda);
  const [hp, hs] = [(H * C) / 976e-9, (H * C) / (lambda * 1e-9)];
  const [store, own] = [(ions * area * length) / YB_LIFE, BINS.map((l) => [l, ...ytterbium(l), (2 * C * 2e-9) / (l * 1e-9) ** 2])]; // two polarisations
  const byItself = (x) => own.map(([l, a, e, wide]) => {
    const u = load(a, e, ga, x);
    return [l, (wide * e * x * (abs(u) < 1e-6 ? ga * ions * length : (ga * ions * length * Math.expm1(u)) / u))]; // photons a second, one way
  });
  const left = (x) => (pump / hp) * (1 - exp(load(pa, pe, gp, x))) + (seed / hs) * (1 - exp(load(sa, se, ga, x))) - 2 * byItself(x).reduce((s, [, v]) => s + v, 0) - store * x;
  let [lo, hi] = [0, 1];
  for (let k = 0; k < 60; k++) {
    const x = (lo + hi) / 2;
    if (left(x) > 0) lo = x;
    else hi = x;
  }
  const x = (lo + hi) / 2;
  const gain = exp(load(sa, se, ga, x));
  const spill = byItself(x).reduce((s, [l, v]) => s + (v * H * C) / (l * 1e-9), 0);
  const mode = (area * 2) / log(1 / (1 - ga)); // the area πw² of the Gaussian beam of which this share runs in the core
  const grown = log(max(gain, 1 + 1e-9));
  const effective = (length * (1 - exp(-grown))) / grown;
  return {
    power: seed * gain, gain, excited: x, spill, spare: pump * exp(load(pa, pe, gp, x)), noise: (se * x) / max((se + sa) * x - sa, 1e-9 * se), best: max(...own.map(([, a, e]) => load(a, e, ga, x))),
    scatters: (21 * mode) / (5e-11 * effective), ions,
  };
}
