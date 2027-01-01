// Build a laser: drag gain, a lens, mirrors, a grating, a filter and an amplifier onto a bench, line them up, and set the current and the temperature. The physics is in parts/laser.js, the
// pictures and the hand in parts/laser-view.js, and docs/laser.md derives what is shown.

import { STORY, choice, define, range } from "./kit/define.js";
import { canvas } from "./kit/pictures.js";
import { signed } from "./kit/draw.js";
import { C, CHIPS, CRYSTALS, fibre, isChip, jitter, laser, littrow, smeared, swings, switchOn, tapered } from "./parts/laser.js";
import { Lasing } from "./parts/lasing.js";
import { doubled, reaches } from "./parts/doubling.js";
import { crystalStatus } from "./parts/crystal-status.js";
import { KERR, comb, giant, locked, spectrum } from "./parts/pulses.js";
import { MARKS, chart, draw, hand } from "./parts/laser-view.js";

const { abs, exp, floor, log10, max, min, round, sqrt } = Math;
const TICK = 1 / 30; // s, from one look at the laser to the next
const SETTLES = 0.7; // s, how fast the temperature controller gets there
const [ON, RISES] = [1.6, 1.6]; // s: when the pump comes on, and how long it takes to come up
const GATE = { every: 8, opens: 4.6 }; // s: how slowly a Q-switch works in the picture of the atoms
const KEEPS = 360; // looks on the strip of paper
const SWEEP = 4; // s, for one sweep of the piezo there and back

/** Whether light of this gain can go through a doubling crystal: half of 780 nm lies outside what is known of the two here. */
const longer = (gain) => !["diode", "coated", "dfb"].includes(gain);
const doubles = (p) => p.double !== "none" && longer(p.gain);
/** Which parts stand on the bench, by name, in the order in which they go on. */
export function partsOf(p) {
  const chip = isChip(p.gain);
  const alone = p.gain === "dfb";
  return [
    "gain", ...(!chip && p.mirror !== "none" ? ["mirror"] : []), ...(chip && !alone && p.lens === "on" ? ["lens"] : []), ...(!alone && p.filter === "on" ? ["filter"] : []),
    ...(!chip && p.pulse !== "none" ? ["pulse"] : []), ...(!alone && p.end !== "none" ? ["end"] : []), ...(p.amp !== "none" ? ["amp"] : []), ...(doubles(p) ? ["double"] : []),
  ];
}
/** The settings of the lab in SI units, as parts/laser.js wants them. */
export function inUnits(p) {
  const flat = (mm) => (mm >= 10000 ? Infinity : mm / 1000);
  const chip = isChip(p.gain);
  return {
    gain: p.gain, current: p.current / 1000, temp: p.temp, lens: p.lens === "on", filter: p.filter === "on", end: p.end === "eye" && !chip ? "coupler" : p.end,
    reflect: chip ? p.reflect / 100 : 1 - p.through / 100, tilt: p.tilt / 1000, tilt1: p.tilt1 / 1000, length: p.length / 1000, piezo: p.piezo / 1e6, tune: p.tune, beam: p.beam / 1000, couple: p.couple / 100,
    lines: p.lines * 1000, pass: p.pass, alpha: p.alpha, spread: 2, mirror: p.mirror, curve1: p.mirror === "flat" ? Infinity : flat(p.curve1), curve2: flat(p.curve2), pump: p.pump, spot: p.spot / 1e6,
    lossy: p.lossy / 100, made: 0.95, track: p.track / 100, ...(chip && p.gain === "chip" ? { back: p.facet / 100 } : {}),
  };
}

export class Bench {
  t = 0;
  ticks = 0;
  trace = [];
  born = new Map();
  slow = 0; // the wandering of the temperature, in units of its spread
  #known = {};
  constructor(params, { random = Math.random } = {}) {
    this.random = random;
    this.inside = new Lasing(random);
    this.p = params;
    this.temp = params.temp;
    partsOf(params).forEach((name, k) => this.born.set(name, 0.12 + 0.24 * k));
    this.#look();
  }
  set(params, changed) {
    this.p = params;
    const now = partsOf(params);
    for (const name of [...this.born.keys()]) if (!now.includes(name)) this.born.delete(name);
    for (const name of now) if (!this.born.has(name) || (changed.includes(name) && name !== "lens")) this.born.set(name, this.t);
    this.#look();
    return true;
  }
  /** How far the pump has come up. */
  get up() {
    const s = min(max((this.t - ON) / RISES, 0), 1);
    return s * s * (3 - 2 * s);
  }
  /** Whether the gate is drawn shut at this moment. */
  get shut() {
    return !isChip(this.p.gain) && this.p.pulse === "gate" && (this.t % GATE.every) < GATE.opens;
  }
  get swept() {
    if (!this.p.scan) return 0;
    const s = (this.t / SWEEP) % 1;
    return (this.p.scan / 2) * (s < 0.25 ? 4 * s : s < 0.75 ? 2 - 4 * s : 4 * s - 4);
  }
  /** Works something out only when what it depends on has changed. */
  #once(name, key, make) {
    const had = this.#known[name];
    if (had?.key === key) return had.is;
    const is = make();
    this.#known[name] = { key, is };
    return is;
  }
  #look() {
    const { p, up } = this;
    const temp = round(this.temp * 1e3) / 1e3;
    const swept = this.swept;
    const now = { ...inUnits(p), temp };
    now.current *= up;
    now.pump *= up;
    now.piezo += swept / 1e6;
    now.current = max(now.current + (p.feed / 1000) * swept, 0);
    // A mirror that is moved by a well-placed pivot turns the grating along with it.
    if (now.track && (p.piezo || swept)) now.tune = 1 / (1 / now.tune - (now.track * now.piezo) / now.length / now.tune);
    this.now = now;
    this.key = JSON.stringify([now, p.gain]);
    this.is = this.#once("laser", this.key, () => laser(now));
  }
  advance(by) {
    this.t += by;
    for (const last = floor(this.t / TICK + 1e-6); this.ticks < last; this.ticks++) {
      const to = this.p.temp;
      this.temp = abs(to - this.temp) < 1e-3 ? to : this.temp + (to - this.temp) * (1 - exp(-TICK / SETTLES));
      this.slow = this.slow * (1 - TICK / 3) + sqrt((2 * TICK) / 3) * this.#chance();
      const fast = this.#chance();
      const at = this.t;
      this.t = (this.ticks + 1) * TICK;
      this.#look();
      this.t = at;
      const { is, p, up } = this;
      // Between mirrors that hold no beam the atoms are lifted all the same.
      this.inside.step(TICK, is.why ? 2 * up * (p.pump > 0) : is.over, is.why ? [p.mirror !== "none" && is.why === "open", p.end !== "none" && is.why === "open"] : [true, true], this.shut);
      const quick = jitter(is.moves, this.noise);
      this.trace.push([(this.ticks + 1) * TICK, is.works ? is.nu + is.moves.temp * (p.warmth / 1000) * this.slow + quick * fast : null, is.power, is.spacing]);
      if (this.trace.length > KEEPS) this.trace.shift();
    }
  }
  #chance() { // a bell curve of spread 1
    return sqrt(-2 * Math.log(1 - this.random())) * Math.cos(2 * Math.PI * this.random());
  }
  get noise() {
    return { current: this.p.hiss / 1e9, length: this.p.shake / 1e12 };
  }
  /** The curves over wavelength: what gain there is and what lasing takes, in % of a round trip for a crystal and in 1/cm for a chip. */
  #wide() {
    const { is, now, p } = this;
    const chip = isChip(p.gain);
    const [from, to] = VIEW[p.gain];
    const at = Array.from({ length: 141 }, (_, i) => from + ((to - from) * i) / 140);
    const near = is.outside || now.filter || now.end === "grating" ? [0, 0.05, 0.1, 0.2, 0.35, 0.6, 1, 1.6, 2.5, 4].flatMap((d) => [now.tune - d * 0.3, now.tune + d * 0.3]) : [];
    const all = [...at, ...near.filter((l) => l > from && l < to), now.tune].filter((l) => l >= from && l <= to).sort((a, b) => a - b);
    if (is.kind === "crystal" && !is.mode) return all.map((l) => [l, null, null]);
    return all.map((l) => {
      const nu = C / (l * 1e-9);
      if (!chip) return [l, 100 * is.gainAt(nu), 100 * is.needAt(nu)];
      const it = CHIPS[p.gain];
      const [r2, rx] = [sqrt(it.front), is.outside?.amplitude(nu) ?? 0];
      const rl = sqrt(now.back ?? it.back);
      const need = p.gain === "dfb" ? (abs(l - is.lambda * 1e9) < (to - from) / 200 ? is.bare : 2.2 * is.bare) : it.loss + Math.log((1 + r2 * rx) / (rl * (r2 + rx))) / it.long; // at the best phase
      return [l, is.gainAt(nu) / 100, need / 100];
    });
  }
  /** What the light does in time, with a Q-switch or a mode locker in the cavity. */
  #pulses() {
    const { is, p } = this;
    if (isChip(p.gain) || p.pulse === "none" || !is.works) return null;
    if (p.pulse === "gate") return this.#once("gate", JSON.stringify([is.over, is.life, is.power, p.rate]), () => ({ kind: "gate", rate: p.rate * 1000, ...giant(is, p.rate * 1000) }));
    return this.#once("lock", JSON.stringify([is.round, is.spacing, is.lambda, is.band, is.mode.here, p.gdd, p.depth, p.glass]), () => {
      const energy = is.round / is.spacing;
      const phase = (4 * Math.PI * KERR[p.gain] * is.long) / (is.lambda * Math.PI * is.mode.here ** 2);
      const it = locked({ filter: is.band, gdd: p.gdd * 1e-30, depth: p.depth / 100, phase, energy });
      return {
        kind: "lock", rate: is.spacing, energy: is.power / is.spacing, inside: energy, ...(it ?? {}), works: Boolean(it?.calm && it.turns <= 1), why: !it || !it.calm ? "wild" : it.turns > 1 ? "strong" : null,
        peak: it ? is.power / is.spacing / (2 * it.T) : 0, comb: comb({ spacing: is.spacing, lambda: is.lambda, glass: p.glass / 1000 }),
      };
    });
  }
  /** What the doubling crystal makes of `power` on average, and how much it would make at other temperatures. `mean` is what the laser itself gives. */
  #green(power, mean, pulse) {
    const { is, p } = this;
    if (!doubles(p)) return null;
    const lambda = is.lambda * 1e9;
    if (p.amp === "octave") return { why: "wide" };
    if (!reaches(p.double, lambda) || !reaches(p.double, p.made)) return { why: "short" };
    if (!is.works || !(power > 0)) return { why: "dark" };
    const train = pulse?.works ? { kind: pulse.kind, peak: (pulse.peak * power) / mean, ...(pulse.kind === "gate" ? { shape: pulse.shape } : { T: pulse.T, beta: pulse.beta }) } : null;
    const all = { crystal: p.double, made: p.made, length: p.thick / 1000, waist: p.focus / 1e6, lambda, power, pulse: train };
    const key = JSON.stringify([p.double, p.made, p.thick, p.focus, round(lambda * 1e5), power.toPrecision(5), train && [train.kind, train.peak.toPrecision(5), pulse.lasts]]);
    return this.#once("green", `${key} ${p.oven}`, () => {
      const { at, ...it } = doubled({ ...all, oven: p.oven });
      const curve = this.#once("ovens", key, () => {
        const half = min(4 * (it.width ?? 10), 60);
        const [from, to] = it.best === null ? [it.coldest, it.hottest] : [max(it.best - half, it.coldest), min(it.best + half, it.hottest)];
        return Array.from({ length: 121 }, (_, i) => from + ((to - from) * i) / 120).map((t) => [t, at(t)]);
      });
      return { why: null, ...it, curve };
    });
  }
  /** Power against pump, up to a bit past where it stands. */
  #curve() {
    const { p, is } = this;
    const full = this.#once("full", JSON.stringify([inUnits(p)]), () => laser(inUnits(p)));
    const chip = isChip(p.gain);
    // Below threshold the line is that of the same laser with a little more than it takes.
    const lit = chip && this.#once("lit", JSON.stringify([inUnits(p)]), () => {
      const run = full.works ? p.current / 1000 : 1.2 * full.threshold;
      return { run, ...laser({ ...inUnits(p), current: run }) };
    });
    const to = chip ? max(p.current * 1.25, 60) : max(p.pump * 1.25, 1);
    return { to, mark: chip ? p.current * this.up : p.pump * this.up, power: is.power, points: this.#once("points", JSON.stringify([inUnits(p)]), () => Array.from({ length: 33 }, (_, i) => {
      const x = (to * i) / 32;
      if (chip) { // with the mode that lases now
        const it = CHIPS[p.gain];
        const less = full.threshold * exp(((x / 1000 - p.current / 1000) * it.heat) / it.warm);
        const over = max(x / 1000 - less, 0);
        const steep = lit.power / (lit.run - lit.threshold);
        return [x, over * steep];
      }
      return [x, full.mode ? laser({ ...inUnits(p), pump: x }).power : 0];
    })) };
  }
  frame() {
    const { is, p, now, up } = this;
    const lambda = is.lambda * 1e9;
    const pulse = this.#pulses();
    const mean = pulse?.kind === "gate" && pulse.works ? pulse.energy * pulse.rate : is.power; // a Q-switched laser gives less than a steady one, all told
    const seed = p.lens === "off" && (p.gain === "diode" || p.gain === "coated") ? 0 : mean; // a wide cone finds no way into an amplifier
    const amp = p.amp === "none" ? null : p.amp === "octave" ? { kind: "octave", power: pulse?.kind === "lock" && pulse.works ? 0.6 * seed : seed, wide: pulse?.kind === "lock" && pulse.works } : this.#once("amp", JSON.stringify([p.amp, seed, lambda, p.drive, p.feedin, p.fibre]), () => (p.amp === "taper"
      ? { kind: "taper", ...tapered(seed, p.drive, lambda) } : { kind: "fibre", ...fibre({ seed, pump: p.feedin, lambda, length: p.fibre }) }));
    const shaking = jitter(is.moves, this.noise);
    const drift = abs(is.moves.temp) * (p.warmth / 1000);
    const green = this.#green(amp ? amp.power : seed, mean, pulse);
    const graph = p.graph === "double" ? (green ? "double" : "trace") : p.graph === "pulse" || p.graph === "comb" ? (isChip(p.gain) || p.pulse === "none" ? "trace" : p.pulse === "gate" ? "pulse" : p.graph) : p.graph;
    const swing = is.works && is.over > 1.02 ? swings(is.over, is.life) : null;
    const start = graph === "start" && swing ? this.#once("start", `${is.over.toPrecision(5)} ${JSON.stringify(is.life)}`, () => {
      const [{ atom }, r] = [is.life, is.over];
      const end = swing.omega > swing.damp ? min(1.3 * atom * Math.log(r / (r - 1)) + (2 * Math.PI * 24) / swing.omega, 6 * atom) : 6 * atom; // some two dozen swings
      return switchOn(is.over, is.life, end, 700).map(([t, , s]) => [t, s / (is.over - 1)]);
    }) : null;
    return {
      kind: is.kind, works: is.works, why: is.why ?? null, lambda, nu: is.nu, power: is.power, other: is.other, threshold: is.threshold, over: is.over, slowed: is.slowed, spacing: is.spacing, feedback: is.feedback,
      quantum: Number.isFinite(is.quantum) ? is.quantum : null, shaking, drift, seen: smeared(is.quantum || 0, shaking), second: is.second, moves: is.moves, could: is.could ?? null, ring: is.ring, chipSpacing: is.chipSpacing ?? null,
      mode: is.mode ? { ...is.mode } : null, off: is.off ? { ...is.off } : null, amp, green, mean, out: amp ? amp.power : mean, temp: this.temp, up, swept: this.swept, piezo: now.piezo * 1e6, tune: now.tune, ray: is.ray ?? null,
      inside: p.inside === "on" ? this.inside.frame(min((this.t - this.ticks * TICK) / TICK, 1)) : null, warmer: is.warmer, peak: is.peak, swing, graph, start, pulse, shut: this.shut, flash: pulse?.kind === "gate" && pulse.works ? this.t % GATE.every - GATE.opens : null,
      parts: partsOf(p).map((name) => ({ name, age: this.t - this.born.get(name) })),
      wide: this.#once("wide", this.key, () => this.#wide()),
      lines: pulse?.kind === "lock" && pulse.works ? near(is).map(([d]) => [d, spectrum(2 * Math.PI * d, pulse)]) : this.#once("lines", this.key, () => near(is)),
      curve: graph === "power" ? this.#curve() : null,
      trace: this.trace.slice(),
    };
  }
}
/** What the picture of the wavelengths reaches over, in nm. */
const VIEW = { diode: [760, 800], coated: [760, 800], dfb: [772, 788], chip: [1010, 1150], ndyag: [1062.4, 1066], ybyag: [1012, 1056], tisa: [650, 1000] };
/** The modes next to the one that lases, as [distance in Hz, how much light, against it]. */
function near(is) {
  if (!is.works) return [];
  const reach = max(is.spacing * 6, is.kind === "chip" && !is.outside ? is.chipSpacing * 3 : 0);
  if (is.kind === "chip") return is.lines.filter((l) => abs(l.nu - is.nu) < reach * 1.05).map((l) => [l.nu - is.nu, min(l.share, 1)]);
  return Array.from({ length: 13 }, (_, i) => [(i - 6) * is.spacing, 0]).filter(([d]) => d);
}

// --- in words ---------------------------------------------------------------------------------------------------------------------
const digits = (v, n = 3) => String(+v.toPrecision(n));
const unitOf = (v, list) => { const [size, name] = list.find(([s]) => abs(v) >= s * 0.9995) ?? list.at(-1); return `${digits(v / size)} ${name}`.replace("-", "−"); };
export const watts = (v) => (v <= 0 ? "0 mW" : unitOf(v, [[1e9, "GW"], [1e6, "MW"], [1e3, "kW"], [1, "W"], [1e-3, "mW"], [1e-6, "µW"], [1e-9, "nW"]]));
export const hertz = (v) => unitOf(v, [[1e12, "THz"], [1e9, "GHz"], [1e6, "MHz"], [1e3, "kHz"], [1, "Hz"], [1e-3, "mHz"], [1e-6, "µHz"]]);
const seconds = (v) => unitOf(v, [[1, "s"], [1e-3, "ms"], [1e-6, "µs"], [1e-9, "ns"], [1e-12, "ps"], [1e-15, "fs"]]);
const joules = (v) => unitOf(v, [[1, "J"], [1e-3, "mJ"], [1e-6, "µJ"], [1e-9, "nJ"], [1e-12, "pJ"]]);
const metres = (v) => unitOf(v, [[1, "m"], [1e-3, "mm"], [1e-6, "µm"]]);
const GAINS = [["diode", "Laser diode, 780 nm"], ["coated", "Coated diode, 780 nm"], ["dfb", "DFB diode, 780 nm"], ["chip", "Gain chip, 1080 nm"], ["ndyag", "Nd:YAG crystal, 1064 nm"], ["ybyag", "Yb:YAG crystal, 1030 nm"], ["tisa", "Ti:sapphire crystal, 800 nm"]];
const percentOf = (v) => (v >= 0.995 ? "100%" : v < 1e-4 ? "nothing" : `${digits(100 * v, 2)}%`);

/** What the doubling crystal does, or null if there is none or the laser needs a word first. */
function greener(f, p) {
  const it = f.green;
  if (!it || !f.works || p.graph !== "double") return null;
  if (it.why === "wide") return "After the octave fibre there is light of every colour, and one crystal doubles only a narrow piece of it. Take the fibre away, or leave out the crystal.";
  if (it.why === "short") return `Half of ${f.lambda.toFixed(0)} nm lies outside what was measured of this crystal. KTP is known down to 430 nm, lithium niobate to 500.`;
  if (it.best === null) return "At no temperature of this oven do the two colours keep step. This is a result of the idealised index model.";
  const off = p.oven - it.best;
  if (it.width && abs(off) > 0.6 * it.width) return `Two photons become one of half the wavelength, but only if light made at the front of the crystal is in step with what is made at the back. At ${p.oven.toFixed(1)} °C it is not. This idealised model peaks at ${it.best.toFixed(1)} °C; that is not a calibrated temperature.`;
  const share = it.power / (it.power + it.left);
  if (f.pulse?.kind === "lock" && f.pulse.works && it.keeps < 0.5 && share < 0.3) return `Such short pulses fall apart in the crystal: the doubled one lags by ${seconds(it.delay)} at the end, so only ${percentOf(it.keeps)} of what each slice makes adds up. The illustration assumes idealised propagation.`;
  if (share > 0.3) return `${percentOf(share)} of the light is doubled. Strong light doubles much better than weak light, and a pulse is strong, because a laser's whole power comes in short bursts.`;
  return `In step from front to back. Even so, only ${percentOf(share)} of ${watts(it.power + it.left)} is doubled, since twice the power would give four times as much. This is the lossless model, not a real-equipment prediction.`;
}
/** What is wrong, or what to try next. */
export function advice(f, p) {
  const chip = isChip(p.gain);
  const about = greener(f, p);
  if (about) return about;
  if (f.up < 1 && !f.works) return "The parts go on one after the other. Then the pump comes up, and once the gain makes good every loss of a round trip, the light starts.";
  if (!chip) {
    if (f.why === "open") return `The pumped crystal only glows. Light has to go through it many times: ${p.mirror === "none" ? "put a mirror behind it" : "put a mirror in front of it"}${p.mirror === "none" && p.end === "none" ? " and one in front" : ""}.`;
    if (f.why === "blind") return "This grating is too fine: at no angle does it send light of this wavelength straight back. Take one with fewer lines.";
    if (f.why === "unstable") return "No beam stays between these mirrors: after some round trips it has walked out sideways. Bring them closer together, or make one of them more or less curved.";
    if (!f.works) return `${f.threshold < 1000 ? `It takes ${watts(f.threshold)} of pump light to start, and there are ${watts(p.pump * f.up)}.` : "No pump could start this laser."} ${abs(f.off.here) > f.mode.here ? "The mirrors are turned so far that the beam misses the pumped spot. Turn them back." : "Pump harder, let less light out, or make the pumped spot smaller."}`;
    const aside = abs(f.off.here);
    const it = f.pulse;
    if (it?.kind === "gate") return it.works
      ? `The gate stays shut while the pump fills the crystal. Then it opens, and all of that comes out in ${seconds(it.lasts)}: ${watts(it.peak)} at the top, out of a laser that gives ${watts(f.power)} when it runs steadily. ${it.takes < 0.8 ? "Open it less often and each pulse gets more." : "Opening it less often hardly adds to a pulse, since the crystal loses what it cannot hold."}`
      : "The gate opens so often that no more gain gathers between two pulses than the light takes away at once.";
    if (it?.kind === "lock") {
      if (it.why === "wild") return p.gdd < 0 ? "These pulses would be too short to last. Their wide spectrum loses more at the edges of the gain than the locker gives them, and weak light beside them grows. More negative dispersion makes them longer." : "Without negative dispersion the crystal's own push on the light tears these pulses apart. Make the dispersion negative, or strongly positive for long pulses with a sweep of colour.";
      if (it.why === "strong") return `In one round trip the crystal would turn the light's phase by ${digits(it.turns, 2)} rad at the top of the pulse. Real pulses split up at some such point, and this model ends before it. Make the dispersion more negative, or let more light out.`;
      if (f.graph === "comb") return f.amp?.wide ? "The spectrum now reaches from red to twice that frequency. Double the red end, let it beat with the blue one, and what is left is the offset of the whole comb. Push the glass in and watch it move." : "All modes run in step, so the light is a comb of evenly spaced lines. A photodiode sees how far apart they are, but not where the comb starts: that takes a spectrum an octave wide. Put the octave fibre behind the laser.";
      return `${digits(it.wide / it.rate, 2)} modes run in step and add up to one pulse that goes to and fro. ${it.beta < -0.5 ? "Its colour sweeps from red to blue, which makes it longer than its spectrum needs." : f.moves.length && p.gdd < 0 && it.turns > 0.01 ? "In it the crystal's push on the phase and the dispersion undo each other: a soliton. Less negative dispersion makes it shorter." : "How short it gets is up to the gain, which is too narrow for less."}`;
    }
    return `${aside > 0.3 * f.mode.here ? `The mirrors are turned, so the beam runs ${metres(aside)} beside the middle of the pumped spot and finds less gain. ` : ""}Light goes to and fro between the mirrors as a beam with a waist, and the crystal gives it back what it loses.${f.could > 1 && p.filter === "off" ? " Without a filter several modes can run at once, because each leaves some gain unused where its own standing wave is dark." : ""}`;
  }
  if (p.gain === "dfb") return f.works ? "This diode has its grating etched along the chip, so it needs nothing outside. Its wavelength follows the temperature and the current, without a jump." : "Raise the current: this diode is still below threshold.";
  const outside = p.end !== "none";
  if (p.end === "grating" && !Number.isFinite(littrow(p.tune * 1e-9, p.lines * 1000))) return "This grating is too fine: at no angle does it send light of this wavelength straight back. Take one with fewer lines.";
  if (outside && p.lens === "off") return "The beam leaves the chip in a wide cone, so nearly nothing finds its way back from out there. Put a lens in front of the chip.";
  if (!f.works) {
    if (!outside && p.gain !== "diode") return "The front of this chip is coated so that light leaves it. By itself it hardly lases: put a lens and a grating in front, and they become the missing mirror.";
    return `Below threshold: it takes ${digits(1000 * f.threshold)} mA. ${outside && abs(p.tilt) > 0.15 ? "The mirror sends the light past the chip. Turn it back." : "Raise the current."}`;
  }
  if (!outside) return "The two ends of the chip are its mirrors. Its modes stand far apart, and the one nearest to the top of the gain wins. Warm the chip and the wavelength slides, then jumps to the next mode.";
  const picks = p.end === "grating" || p.filter === "on";
  if (!picks) return "The mirror outside makes the line narrow, but nothing says which wavelength. Put a filter in, or a grating in place of the mirror.";
  if (abs(f.lambda - f.tune) > 0.6) return `The ${p.end === "grating" ? "grating" : "filter"} is set for ${f.tune.toFixed(2)} nm, but the chip does as it likes: ${abs(p.tilt) > 0.12 ? "too little light comes back, because the mirror is turned." : "out there it has too little gain."}`;
  const mark = MARKS[p.aim];
  const off = mark ? C / (mark[0] * 1e-9) - f.nu : Infinity;
  const atom = p.aim === "rb" ? "rubidium" : "helium";
  if (f.graph === "trace" && p.scan) return "The piezo moves the mirror to and fro. The frequency follows it, until another mode has less loss, and then it jumps back.";
  if (abs(off) < 0.1e9) return `On the line of ${atom}, to ${hertz(abs(off))}. Here an experiment would lock it. A look at the figures says how far a milliampere or a millikelvin would carry it off again.`;
  if (abs(off) < 100e9) return `The line of ${atom} is ${hertz(abs(off))} to the ${off > 0 ? "blue" : "red"}. The piezo moves the laser smoothly until it jumps. The ${p.end === "grating" ? "grating" : "filter"}, the current and the temperature take it further.`;
  return `The ${p.end === "grating" ? "grating" : "filter"} picks the wavelength, and the long way outside makes the line ${digits(f.slowed ** 2, 2)} times as narrow as the chip's own. The strip shows the frequency in time: move the piezo, the current or the temperature, and watch for jumps.`;
}

const typed = { exact: true };
const chips = (p) => isChip(p.gain);
const crystals = (p) => !isChip(p.gain);
const cavity = (p) => p.gain !== "dfb" && p.end !== "none";
const picking = (p) => p.gain !== "dfb" && ((p.end === "grating") || p.filter === "on");
const locks = (p) => crystals(p) && p.pulse === "locker";
const DIODE = {  current: 80, temp: 25, tune: 780.241, length: 15, reflect: 20, lines: 1800, beam: 1.1, tilt: 0, tilt1: 0, piezo: 0, aim: "rb" };
const CHIP = { ...DIODE, made: 1083.331, current: 195, tune: 1083.331, length: 25, reflect: 80, lines: 1200, beam: 1.5, aim: "he" };
const CRYSTAL = { ...DIODE, length: 100, pump: 5, spot: 200, curve1: 10000, curve2: 300, through: 5, aim: "none" };
const BRINGS = { diode: DIODE, coated: DIODE, dfb: DIODE, chip: CHIP, ndyag: { ...CRYSTAL, tune: 1064.2, made: 1064.2 }, ybyag: { ...CRYSTAL, tune: 1030, made: 1030, pump: 10, spot: 100, curve2: 110 }, tisa: { ...CRYSTAL, tune: 796, made: 900, spot: 25, curve1: 10.2, curve2: 90.5 } };
const PARTS = { lens: "off", filter: "off", end: "none", mirror: "none", pulse: "none", amp: "none", double: "none", oven: 40, scan: 0 };
const made = (gain, parts, more = {}) => ({ gain, ...BRINGS[gain], ...PARTS, ...parts, ...more });

export default define({
  name: "laser",
  title: "Build a laser",
  tab: "Build a laser",
  kind: "games",
  line: "Snap gain, mirrors and a grating together, line them up, and tune the light.",
  thumb: { from: 4, to: 11, seconds: 7, width: 640, params: { scan: 0.4 } },
  groups: [["parts", "Parts"], ["tune", "Controls"], ["pulse", "Pulses"], ["amp", "Behind the laser"]],
  params: {
    gain: choice("Gain", GAINS, "diode", { group: "parts", brings: (v) => BRINGS[v] }),
    mirror: choice("Mirror behind", [["none", "None"], ["flat", "Flat"], ["curved", "Curved"]], "none", { group: "parts", when: crystals }),
    lens: choice("Lens", [["off", "None"], ["on", "In front of the chip"]], "on", { group: "parts", when: (p) => chips(p) && p.gain !== "dfb" }),
    filter: choice("Filter", [["off", "None"], ["on", "In the cavity"]], "off", { group: "parts", when: (p) => p.gain !== "dfb" }),
    end: choice("At the far end", [["none", "Nothing"], ["coupler", "Half-silvered mirror"], ["eye", "Cat's eye"], ["grating", "Grating"]], "grating", { group: "parts", when: (p) => p.gain !== "dfb" }),
    amp: choice("Amplifier", [["none", "None"], ["taper", "Tapered chip, 780 nm"], ["fibre", "Ytterbium fibre"], ["octave", "Fibre that widens to an octave"]], "none", { group: "amp" }),
    double: choice("Crystal that doubles the light", [["none", "None"], ["ktp", "Poled KTP"], ["mgln", "Poled lithium niobate"]], "none", { group: "amp", when: (p) => longer(p.gain), brings: (v) => ({ graph: v === "none" ? "trace" : "double" }) }),
    pulse: choice("Pulses", [["none", "None"], ["gate", "Q-switch"], ["locker", "Mode locker"]], "none", { group: "pulse", when: crystals, brings: (v) => ({ graph: v === "none" ? "trace" : "pulse" }) }),
    current: range("Current", [0, 600, 0.1], DIODE.current, { ...typed, unit: "mA", group: "tune", text: (v) => `${digits(v, 4)} mA`, when: chips, limits: (p) => (isChip(p.gain) ? [0, 1000 * CHIPS[p.gain].most] : [0, 600]) }),
    temp: range("Temperature", [5, 50, 0.01], DIODE.temp, { ...typed, unit: "°C", group: "tune", text: (v) => `${v.toFixed(2)} °C`, when: chips }),
    pump: range("Pump light taken up", [0, 20, 0.05], 5, { ...typed, unit: "W", group: "tune", text: (v) => `${digits(v)} W`, when: crystals }),
    tune: range("Grating or filter set for", [700, 1150, 0.001], DIODE.tune, { ...typed, unit: "nm", group: "tune", text: (v) => `${v.toFixed(3)} nm`, when: picking, limits: (p) => VIEW[p.gain] }),
    piezo: range("Piezo", [-2, 2, 0.001], 0, { ...typed, unit: "µm", group: "tune", text: (v) => `${signed(v, 3)} µm`, when: cavity }),
    tilt: range("Far mirror turned by", [-3, 3, 0.005], 0, { ...typed, unit: "mrad", group: "tune", text: (v) => `${signed(v, 3)} mrad`, when: cavity }),
    tilt1: range("Near mirror turned by", [-3, 3, 0.005], 0, { ...typed, unit: "mrad", group: "tune", text: (v) => `${signed(v, 3)} mrad`, when: (p) => crystals(p) && p.mirror !== "none" }),
    length: range("Length of the cavity", [5, 500, 0.1], DIODE.length, { ...typed, log: true, unit: "mm", group: "tune", text: (v) => `${digits(v, 4)} mm`, when: cavity, limits: (p) => (isChip(p.gain) ? [5, 200] : [20, 500]) }),
    scan: range("Sweep the piezo by", [0, 2, 0.01], 0, { group: "tune", text: (v) => (v ? `${v} µm` : "not at all"), when: cavity }),
    reflect: range("The far end sends back", [1, 99, 0.5], DIODE.reflect, { ...typed, unit: "%", group: "tune", text: (v) => `${v}%`, when: (p) => chips(p) && cavity(p) }),
    through: range("The far mirror lets out", [0.1, 50, 0.1], 5, { ...typed, log: true, unit: "%", group: "tune", text: (v) => `${digits(v)}%`, when: (p) => crystals(p) && cavity(p) }),
    curve1: range("Radius of the near mirror", [10, 10000, 0.1], 10000, { ...typed, log: true, unit: "mm", group: "tune", text: (v) => (v >= 10000 ? "flat" : `${digits(v, 4)} mm`), when: (p) => crystals(p) && p.mirror === "curved" }),
    curve2: range("Radius of the far mirror", [10, 10000, 0.1], 300, { ...typed, log: true, unit: "mm", group: "tune", text: (v) => (v >= 10000 ? "flat" : `${digits(v, 4)} mm`), when: (p) => crystals(p) && p.end === "coupler" }),
    rate: range("The gate opens", [0.1, 200, 0.1], 10, { ...typed, log: true, unit: "kHz", group: "pulse", text: (v) => `${digits(v)} thousand times a second`, when: (p) => crystals(p) && p.pulse === "gate" }),
    gdd: range("Dispersion of a round trip", [-20000, 20000, 1], -1000, { ...typed, unit: "fs²", group: "pulse", text: (v) => `${signed(v, 0)} fs²`, when: locks, limits: (p) => (p.gain === "tisa" ? [-2000, 2000] : [-20000, 20000]) }),
    glass: range("Glass wedge pushed in by", [0, 0.1, 0.0005], 0, { ...typed, unit: "mm", group: "pulse", text: (v) => `${digits(1000 * v)} µm`, when: locks }),
    drive: range("Current of the tapered chip", [0, 2, 0.01], 1.2, { ...typed, unit: "A", group: "amp", text: (v) => `${v} A`, when: (p) => p.amp === "taper" }),
    feedin: range("Pump light into the fibre", [0, 20, 0.1], 6, { ...typed, unit: "W", group: "amp", text: (v) => `${digits(v)} W`, when: (p) => p.amp === "fibre" }),
    fibre: range("Length of the fibre", [0.5, 20, 0.1], 3, { ...typed, unit: "m", group: "amp", text: (v) => `${digits(v)} m`, when: (p) => p.amp === "fibre" }),
    oven: range("Temperature of the doubling crystal", [20, 150, 0.05], 40, { ...typed, unit: "°C", group: "amp", text: (v) => `${v.toFixed(2)} °C`, when: doubles }),
    focus: range("The light is focused to a radius of", [10, 500, 1], 30, { ...typed, log: true, unit: "µm", group: "amp", text: (v) => `${digits(v)} µm`, when: doubles }),
    thick: range("Length of the doubling crystal", [0.5, 40, 0.1], 10, { ...typed, log: true, unit: "mm", group: "amp", text: (v) => `${digits(v)} mm`, when: doubles }),
    made: range("The crystal is poled to double", [860, 1150, 0.1], 1064.2, { ...typed, unit: "nm", group: "amp", text: (v) => `${v.toFixed(1)} nm`, when: doubles, note: "At 40 °C. The width of the poled stripes is worked out for that. Other light needs another temperature, or another crystal." }),
    graph: choice("On the right", [["trace", "Frequency in time"], ["power", "Power against pump"], ["double", "Doubled light"], ["start", "Just after switching on"], ["pulse", "A pulse"], ["comb", "The comb"]], "trace", { group: "parts" }),
    inside: choice("Look inside the gain", [["on", "Yes"], ["off", "No"]], "on", { group: "parts", look: true }),
    aim: choice("Mark a line of", [["none", "Nothing"], ["rb", "Rubidium, 780 nm"], ["he", "Helium, 1083 nm"]], DIODE.aim, { group: "parts", look: true }),
    hiss: range("Noise of the current", [0, 5000, 1], 100, { ...typed, unit: "nA", advanced: true, text: (v) => `${digits(v)} nA`, when: chips, note: "Its standard deviation. A quiet driver stays under some 100 nA." }),
    shake: range("Shaking of the cavity", [0, 100, 0.1], 2, { ...typed, unit: "pm", advanced: true, text: (v) => `${digits(v)} pm`, note: "How much sound and vibration change its length, as a standard deviation. 2 pm is what the usual width of 100 kHz comes to." }),
    warmth: range("Wandering of the temperature", [0, 50, 0.1], 1, { ...typed, unit: "mK", advanced: true, text: (v) => `${digits(v)} mK`, when: chips, note: "It is slow, so it moves the line and does not make it wide." }),
    couple: range("Light that finds back into the chip", [5, 100, 1], 50, { advanced: true, text: (v) => `${v}%`, when: (p) => chips(p) && cavity(p), note: "Of what the far end sends back with everything in line. A lens never makes the beam quite round." }),
    beam: range("Radius of the beam", [0.2, 5, 0.05], DIODE.beam, { ...typed, unit: "mm", advanced: true, text: (v) => `${v} mm`, when: (p) => chips(p) && cavity(p), note: "A wide beam lights more lines of a grating, so it picks more sharply, and it is harder to line up." }),
    lines: range("Lines of the grating", [600, 2400, 100], DIODE.lines, { advanced: true, text: (v) => `${v} to the mm`, when: (p) => p.gain !== "dfb" && p.end === "grating" }),
    pass: range("Width of the filter", [0.05, 3, 0.01], 0.3, { ...typed, unit: "nm", advanced: true, text: (v) => `${digits(v)} nm`, when: (p) => p.gain !== "dfb" && p.filter === "on", note: "The full width at half its height. At its best it lets 90% through." }),
    track: range("Grating turns with the piezo", [0, 100, 1], 0, { advanced: true, text: (v) => `${v}%`, when: picking, note: "With the pivot in the right place, 100%, the grating keeps up with the mode, and the laser tunes much further without a jump." }),
    feed: range("Current goes with the piezo", [-50, 50, 0.5], 0, { ...typed, unit: "mA/µm", advanced: true, text: (v) => `${signed(v, 1)} mA/µm`, when: (p) => chips(p) && cavity(p), note: "It moves the chip's own modes along with those of the cavity. It works while the piezo is swept." }),
    alpha: range("Henry's factor", [0, 8, 0.1], 4, { advanced: true, text: String, when: chips, note: "How much the chip's index changes along with its gain. 2 to 5 is usual, and it widens the line by $1 + \\alpha^2$." }),
    facet: range("The back of the gain chip reflects", [1, 99, 1], 10, { advanced: true, text: (v) => `${v}%`, when: (p) => p.gain === "chip", note: "The useful beam leaves there." }),
    spot: range("Radius of the pumped spot", [10, 1000, 1], 200, { ...typed, log: true, unit: "µm", advanced: true, text: (v) => `${digits(v)} µm`, when: crystals }),
    depth: range("What the locker spares a pulse", [0.1, 10, 0.1], 2, { ...typed, unit: "%", advanced: true, text: (v) => `${v}%`, when: locks, note: "How much less the top of a pulse loses in a round trip than weak light does. A Kerr lens or a mirror that bleaches gives some per cent at best." }),
    lossy: range("Other losses in a round trip", [0, 20, 0.1], 1, { ...typed, unit: "%", advanced: true, text: (v) => `${v}%`, when: crystals }),
  },
  presets: {
    "Plain laser diode": made("diode", { lens: "on" }, { graph: "trace" }),
    "ECDL with a grating": made("diode", { lens: "on", end: "grating" }, { graph: "trace" }),
    "ECDL, swept until it jumps": made("diode", { lens: "on", end: "grating" }, { graph: "trace", scan: 0.6 }),
    "ECDL with a filter and a cat's eye": made("diode", { lens: "on", end: "eye", filter: "on" }, { length: 70, reflect: 30, graph: "trace" }),
    "Gain chip and grating, at 1083 nm": made("chip", { lens: "on", end: "grating" }, { graph: "trace" }),
    "The same with a fibre amplifier": made("chip", { lens: "on", end: "grating", amp: "fibre" }, { graph: "power" }),
    "DFB diode": made("dfb", {}, { graph: "trace" }),
    "Nd:YAG between two mirrors": made("ndyag", { mirror: "flat", end: "coupler" }, { graph: "start" }),
    "Yb:YAG between two mirrors": made("ybyag", { mirror: "flat", end: "coupler" }, { graph: "power" }),
    "Ti:sapphire, tuned by a filter": made("tisa", { mirror: "curved", end: "coupler", filter: "on" }, { tune: 850, pass: 1, through: 2, graph: "power" }),
    "Q-switched Nd:YAG": made("ndyag", { mirror: "flat", end: "coupler", pulse: "gate" }, { rate: 10, through: 20, graph: "pulse" }),
    "Yb:YAG with its modes in step": made("ybyag", { mirror: "flat", end: "coupler", pulse: "locker" }, { length: 500, curve2: 510, gdd: -4000, graph: "pulse" }),
    "Ti:sapphire frequency comb": made("tisa", { mirror: "curved", end: "coupler", pulse: "locker", amp: "octave" }, { length: 140, curve2: 129, gdd: -250, pump: 5, through: 10, graph: "comb" }),
    "Green light from Nd:YAG": made("ndyag", { mirror: "flat", end: "coupler", double: "ktp" }, { oven: 38.5, graph: "double" }),
    "Green pulses, half of the light": made("ndyag", { mirror: "flat", end: "coupler", pulse: "gate", double: "ktp" }, { rate: 10, through: 20, focus: 300, graph: "double" }),
  },
  clock: { unit: "s", pace: () => 1, step: 0.5, rest: null },
  still: 12,
  shape: "desk",
  backends: ["js"],
  simulate: (p, { random }) => new Bench(p, { random }),
  readings: (f) => ({
    works: f.works ? 1 : 0, wavelength: f.lambda, frequency: f.nu, power: f.power, output: f.out, doubled: f.green?.power ?? 0, threshold: Number.isFinite(f.threshold) ? f.threshold : null, feedback: f.feedback, slowed: f.slowed, spacing: f.spacing,
    quantumLinewidth: f.works ? f.quantum : null, linewidth: f.works ? f.seen : null, sideModes: f.second, currentTuning: f.moves.current, temperatureTuning: f.moves.temp, lengthTuning: f.moves.length, temperature: f.temp,
  }),
  pictures: {
    stage: canvas(draw, {
      glow: true,
      hand,
      hint: "Drag a part from the tray into the beam.",
      label: "An optical bench seen from the side, with a chip or crystal that gives light, and what stands in its beam. Under it a tray of parts, then the gain against wavelength with what lasing takes, the modes next to the one that lases, and a strip of the frequency in time. The arrow keys move the piezo and turn the far mirror.",
    }),
    chart: canvas(chart, { label: "Output power against current or pump light" }),
  },
  words: [
    "Drag parts from the tray onto the bench, or tap them. Drag a part off the bench to take it away. Pull the far mirror along the rail to change the length, and its round knob to turn it. The boxes with numbers go up and down as you pull them.",
    STORY,
    "A laser needs two things: something that gives light more than it takes, and mirrors that send the light through it again and again. Everything else on this bench decides which colour, how pure and how much.",
  ],
  tell: (f, p) => {
    const chip = isChip(p.gain);
    const rows = [];
    if (f.works) {
      rows.push(["Wavelength, in vacuum", `${f.lambda.toFixed(4)} nm`], ["Frequency", `${(f.nu / 1e12).toFixed(4)} THz`]);
      rows.push(["Threshold", chip ? `${digits(1000 * f.threshold)} mA` : `${watts(f.threshold)} of pump light`]);
      rows.push(["Line, by quantum chance alone", hertz(f.quantum)], ["Line, with the noise of this bench", `about ${hertz(f.seen)}`]);
      if (chip) rows.push(["Strongest other mode", f.second > 0 ? `${digits(-10 * log10(f.second), 2)} dB below` : "none"]);
      if (chip && f.slowed > 1.05) rows.push(["Light that comes back into the chip", percentOf(f.feedback)], ["Modes of the cavity, apart by", hertz(f.spacing)]);
      if (chip) rows.push(["1 mA more moves it by", hertz(f.moves.current / 1000)], ["1 mK more moves it by", hertz(f.moves.temp / 1000)]);
      if (f.moves.length) rows.push(["1 nm longer moves it by", hertz(f.moves.length * 1e-9)]);
    }
    if (!chip && f.mode) rows.push(["Beam in the crystal, radius", metres(f.mode.here)], ["Beam on the far mirror, radius", metres(f.mode.second)], ["Modes, apart by", hertz(f.spacing)]);
    if (!chip && f.works && f.could > 1) rows.push(["Modes that have gain", f.could > 999 ? "over 1,000" : String(f.could)]);
    if (chip && picking(p) && p.end === "grating" && Number.isFinite(littrow(f.tune * 1e-9, p.lines * 1000))) rows.push(["Grating stands at", `${((180 / Math.PI) * littrow(f.tune * 1e-9, p.lines * 1000)).toFixed(3)}°`]);
    const it = f.pulse;
    if (it?.works) {
      rows.push([it.kind === "gate" ? "Pulse, in full at half its height" : "Pulse, in full at half its height", seconds(it.lasts)], ["Energy of a pulse", joules(it.energy)], ["Power at its top", watts(it.peak)]);
      if (it.kind === "gate") rows.push(["Pulses take of what was stored", percentOf(it.takes)], ["Power on average", watts(it.energy * it.rate)], ["On the far mirror, in its middle", `${digits((2 * it.energy / (p.through / 100)) / (Math.PI * f.mode.second ** 2) / 1e4)} J/cm²`]);
      else {
        rows.push(["Pulses a second", hertz(it.rate)], ["Spectrum, in full at half its height", `${digits((1e9 * it.wide * (f.lambda * 1e-9) ** 2) / C)} nm`], ["Modes in step", digits(it.wide / it.rate, 2)], ["Phase that the crystal adds", `${digits(it.turns, 2)} rad`]);
        rows.push(["The comb starts at", f.amp?.wide ? hertz(it.comb.offset) : "not seen without an octave"], ["Tooth in the middle, number", String(it.comb.tooth).replace(/\B(?=(\d{3})+$)/g, ",")]);
      }
    }
    if (f.swing?.omega && !it) rows.push(["It rings on switching on at", hertz(f.swing.omega / (2 * Math.PI))]);
    if (f.amp) {
      rows.push([f.amp.kind === "octave" ? "Before and after the octave fibre" : "Seed, then amplified", `${watts(f.mean)}, then ${watts(f.amp.power)}`]);
      if (f.amp.kind === "taper" && f.works && !f.amp.fits) rows.push(["Tapered chip", "has no gain at this wavelength"]);
      if (it?.works && f.amp.kind !== "octave") rows.push(["In the amplifier", "worked out for steady light, not for pulses"]);
      if (f.amp.kind === "fibre") {
        rows.push(["Light the fibre gives by itself", `${watts(f.amp.spill)} each way`], ["Pump light left over", watts(f.amp.spare)], ["Brillouin scattering starts at about", watts(f.amp.scatters)]);
        if (f.amp.best > 8) rows.push(["Highest gain in the fibre", `${digits(4.343 * f.amp.best, 2)} dB: it could lase by itself`]);
      }
    }
    const green = f.green && !f.green.why ? f.green : null;
    if (doubles(p)) {
      const wavelengths = f.green?.why === "wide" ? [] : [f.lambda, f.lambda / 2, p.made, p.made / 2].map((v) => v / 1000);
      rows.unshift(...crystalStatus(p.double, wavelengths, p.oven));
    }
    if (green) {
      rows.push(["Doubled light", `${watts(green.power)} at ${green.lambda.toFixed(3)} nm`], ["Share that is doubled", percentOf(green.power / (green.power + green.left))], ["Brightest place in the crystal", `${digits(green.inside / 1e6)} MW/cm²`]);
      rows.push(["Its stripes, up and down again", `${digits(green.period, 4)} µm`], ["Model peak temperature", green.best === null ? "none in reach" : `${green.best.toFixed(1)} °C`]);
      if (green.width) rows.push(["Half as much light within", `${digits(green.width, 2)} °C`]);
      rows.push(["The crystal's length, over twice the Rayleigh length", digits(green.sharp, 2)]);
      if (it?.works && it.kind === "lock") rows.push(["The doubled pulse lags by", seconds(green.delay)]);
    }
    return {
      story: advice(f, p),
      figure: green ? [watts(green.power), `at ${green.lambda.toFixed(3)} nm, out of ${watts(f.out)}`] : [f.works ? watts(f.out) : "Dark", f.works ? `at ${f.lambda.toFixed(3)} nm${f.amp ? ", after the amplifier" : ""}` : f.why === "open" ? "it needs mirrors" : "no laser light yet"],
      key: chip ? "Power against current. The dot is where it stands." : "Power against the pump light that the crystal takes up. The dot is where it stands.",
      rows,
    };
  },
  notes: [
    ["Stimulated emission", "The strip under the bench looks inside the gain, slowed down and with a few dozen atoms in place of a great many. The pump lifts atoms, which are drawn filled. A lifted atom falls after a while and gives a photon that goes anywhere. But if a photon passes by first, the atom may fall right then, and its photon goes the same way and swings in step: one has become two. The mirrors send them through again. Below threshold such an avalanche dies out, because the front mirror lets out more than is added. Above it the light grows until it empties the atoms as fast as the pump fills them. Count the lifted ones: past threshold there are hardly more, and all the rest of the pump goes into light."],
    ["Which wavelength wins", "Light in a cavity has to be in step with itself after a round trip, which leaves only a comb of frequencies, its modes. Each needs some gain to make good its losses. The first graph has both curves: the gain there is, and the gain it takes. They touch where the laser runs. A grating or a filter makes a dip in what it takes, and turning it moves the dip."],
    ["The chip and the space outside", "In an ECDL light goes round in the chip and also out to the grating and back. The front of the chip and the grating act together as one mirror whose reflectivity goes up and down with the frequency. That is why it jumps: at some point another mode needs less gain. A chip with a coated front jumps less."],
    ["Temperature and current", "A warmer chip is longer for the light, so each mode slides to the red, by 30 GHz a kelvin at 780 nm. The top of the gain moves four times as fast, so now and then the next mode takes over. More current warms the chip too, and that moves a bare diode by 3 GHz a milliampere. With a grating it moves only a twentieth of that."],
    ["Lining up", "A mirror that is turned by an angle sends the light back at twice that angle. For a beam 1 mm in radius a tenth of a milliradian is much. In a cat's eye the light is focused onto the mirror and the spot is 10 µm small, so the mirror may be turned a hundred times as far. Between two mirrors the light runs through both centres of curvature, and turning a mirror moves that line off the pumped spot."],
    ["How narrow is the line?", "Now and then an atom adds a photon with a phase of its own. That sets a floor, found by Schawlow and Townes, and on a chip $1 + \\alpha^2$ times as high, after Henry. Light that spends most of its time outside the chip has a floor hundreds of times lower. What people measure is mostly something else: noise in the current, sound and vibration. Both are among the figures, and the second is only as good as the noise under Advanced."],
    ["Open cavities", "Two mirrors keep a beam only if $0 < (1 - L/R_1)(1 - L/R_2) < 1$. The beam drawn there is worked out, but much wider than it is. For Nd:YAG the lower level is empty, so any pump light helps. Yb:YAG takes some of its own light even at rest, so a good part of the pump goes into making it clear first."],
    ["Amplifiers", "The tapered chip follows a curve through published measurements at 780 nm. In the ytterbium fibre every photon is accounted for: pump and seed in, both out, and what the fibre gives by itself. Seed it too weakly and that last part takes over. Light of one pure frequency has another limit, sound waves in the glass that throw it back. The figure for that is a rule of thumb."],
    ["Where the numbers come from", "The 780 nm diode is the one of Saliba and others (Applied Optics 48, 6692), with the threshold and slope of common data sheets. The gain chip is the one of Shin and others (arXiv:1610.05877), who measured 50 mA, −67 MHz a milliampere and −5.4 GHz a kelvin. The lab gives 51, −68 and −5.5. The guide has the source of every number, and which ones are only usual values."],
    ["What is left out", "Two modes at once in a chip, and that a mode which runs already holds on a little: real ECDLs often tune twice as far before they jump. Heat makes a lens of a strongly pumped crystal, which is not here either. The amplified line keeps its width, and noise that an amplifier adds to it is left out."],
    ["Doubling", "In some crystals strong light shakes the electrons unevenly, and that makes light of twice the frequency: 1064 nm becomes 532 nm, which is green. Each slice of the crystal adds some. But the two colours run at different speeds, so what the slices make soon falls out of step. In a poled crystal the axis turns over just as often as that happens, and all slices add up. How fast light runs depends on the temperature, so the oven tunes it. The lab on photon pairs runs such a crystal backwards: one photon becomes two."],
    ["Pulses by holding back", "A Q-switch keeps the light from going round while the pump goes on. The crystal stores what it can, for about as long as its atoms live. Then the gate opens. The gain is far above what the cavity loses, the light grows as if from nothing in some nanoseconds, and takes nearly all there is in one go. Nd:YAG gives tens of kilowatts for a few nanoseconds, out of two watts."],
    ["Pulses by keeping step", "Many modes that swing in step add up to one short pulse that goes to and fro. A mode locker, which loses less where the light is strong, brings them to do so. How short the pulse gets is a question of how wide the gain is: some picoseconds for Nd:YAG, a fraction of one for Yb:YAG, and for Ti:sapphire a few hundredths of that. The crystal also turns the phase of strong light, and negative dispersion undoes that: such a pulse is a soliton. It is worked out after Haus, for changes that are small in one round trip, and the lab says where that ends."],
    ["The comb", "Pulses that come evenly are, looked at as colours, evenly spaced lines. A photodiode counts their spacing. But the comb as a whole need not start at zero, because in glass the waves run ahead of the pulse they make up. To see that offset takes light an octave wide: double a line at the red end and compare it with the blue one near twice its frequency. Then every line is known by counting. The octave fibre here only says that it makes such a spectrum. How it does so is not worked out."],
  ],
});
