// The orbital sculptor: eight states of hydrogen, each on a slider, added up into one glowing cloud that turns and, where its states
// have different energies, moves.

import { STORY, choice, define, range } from "./kit/define.js";
import { disc, pixels, polyline, signed } from "./kit/draw.js";
import { canvas, cloud } from "./kit/pictures.js";
import { paint } from "./kit/plain.js";
import { places } from "./kit/volume.js";
import { atomicUnits } from "./parts/sim.js";
import { qm } from "./kit/qm.js";

const units = atomicUnits();
const { abs, cos, hypot, max, min, round, sin, sqrt, PI } = Math;
/** What there is to mix, as [n, l, m]. */
export const CLAY = { s2: [2, 0, 0], p0: [2, 1, 0], pp: [2, 1, 1], pm: [2, 1, -1], d0: [3, 2, 0], d2: [3, 2, 2], f0: [4, 3, 0], f3: [4, 3, 3] };
export const NAMES = { s2: "2s", p0: "2p₀", pp: "2p₊₁", pm: "2p₋₁", d0: "3d₀", d2: "3d₊₂", f0: "4f₀", f3: "4f₊₃" };
/** What each looks like by itself. */
const SHAPES = {
  s2: "a ball in a shell", p0: "a lobe up and one down", pp: "a ring that turns left", pm: "a ring that turns right",
  d0: "two lobes and a belt", d2: "a wider ring, turning left", f0: "two lobes and two belts", f3: "a flat ring, turning left",
};
const KEYS = Object.keys(CLAY);
const REACH = { 2: 14, 3: 26, 4: 41 }; // what of the atom shows, in Bohr radii, by the highest level in use
export const N = 56; // values along each side of the block, unless the advanced settings say otherwise

const whole = (p) => KEYS.reduce((s, k) => s + p[k] * p[k], 0);
/** The amplitudes, all together worth 1. */
export const amplitudes = (p) => Object.fromEntries(KEYS.map((k) => [k, p[k] / (sqrt(whole(p)) || 1)]));

/** Hydrogen states sampled on the block's places, kept for as long as the block spans the same. */
class Samples {
  #kept = new Map();
  constructor(reach, side) {
    Object.assign(this, { reach, side });
    const at = places(side).map((v) => v * reach);
    const size = side ** 3;
    [this.x, this.y, this.z] = [0, 1, 2].map((axis) => Float64Array.from({ length: size }, (_, q) => at[Math.floor(q / side ** axis) % side]));
  }
  of(key) {
    if (!this.#kept.has(key)) this.#kept.set(key, qm.hydrogen().psi(CLAY[key], this.x, this.y, this.z));
    return this.#kept.get(key);
  }
}

/** The mixture with its clock, in femtoseconds. */
export class Sculpture {
  t = 0;
  constructor(params) {
    this.set(params);
  }
  set(params) {
    const c = (this.c = amplitudes(params));
    const used = (this.used = KEYS.filter((k) => c[k]));
    const h = qm.hydrogen();
    const levels = [...new Set(used.map((k) => CLAY[k][0]))].sort();
    const reach = REACH[levels.at(-1) ?? 2];
    const side = 2 * Math.round((params.detail ?? N) / 2);
    if (this.samples?.reach !== reach || this.samples.side !== side) this.samples = new Samples(reach, side);
    const size = side ** 3;
    this.levels = levels.map((n) => {
      const [re, im] = [new Float32Array(size), new Float32Array(size)];
      for (const k of used.filter((it) => CLAY[it][0] === n)) {
        const psi = this.samples.of(k);
        for (let q = 0; q < re.length; q++) {
          re[q] += c[k] * psi.re[q];
          im[q] += c[k] * psi.im[q];
        }
      }
      return { n, energy: h.energy(n), share: used.reduce((s, k) => s + (CLAY[k][0] === n ? c[k] ** 2 : 0), 0), re, im };
    });
    // Brightness is counted from the density where the electron is likeliest to be, as for a single state.
    const { x, y, z } = this.samples;
    let best = 0;
    for (let q = 0; q < size; q++) best = max(best, this.levels.reduce((s, { re, im }) => s + re[q] ** 2 + im[q] ** 2, 0) * (x[q] ** 2 + y[q] ** 2 + z[q] ** 2));
    this.scale = (sqrt(best) * 1.9) / (0.42 * reach) || 1;
    // The mean place: 2 Re Σ c₁c₂⟨1|r|2⟩ e^{i(E₁ − E₂)t} over pairs.
    this.pairs = used.flatMap((a, i) => used.slice(i + 1).map((b) => ({
      gap: (h.energy(CLAY[a][0]) - h.energy(CLAY[b][0])) / units.time, r: h.positionMatrix(CLAY[a], CLAY[b]).map((v) => ({ re: 2 * c[a] * c[b] * v.re, im: 2 * c[a] * c[b] * v.im })),
    })));
    const gaps = levels.slice(1).map((n, i) => (h.energy(n) - h.energy(levels[i])) / units.time);
    this.beat = gaps.length ? (2 * PI) / min(...gaps) : null; // the slowest beat between neighbouring levels, in fs
    return true;
  }
  seek(t) {
    this.t = t;
  }
  advance(by) {
    this.t += by;
  }
  mean(t) {
    return [0, 1, 2].map((axis) => this.pairs.reduce((s, { gap, r }) => s + r[axis].re * cos(gap * t) - r[axis].im * sin(gap * t), 0));
  }
  /** ψ now, over the phase of its lowest level, in units of `scale`. */
  block() {
    const out = new Float32Array(2 * this.samples.side ** 3);
    const { levels, scale, t } = this;
    for (const { energy, re, im } of levels) {
      const a = ((levels[0].energy - energy) * t) / units.time;
      const [c, s] = [cos(a) / scale, sin(a) / scale];
      for (let q = 0; q < re.length; q++) {
        out[2 * q] += re[q] * c - im[q] * s;
        out[2 * q + 1] += re[q] * s + im[q] * c;
      }
    }
    return out;
  }
  frame() {
    const { levels, beat, used, c, samples: { reach, side }, t } = this;
    const block = this.block();
    const steps = 120;
    return {
      block, n: side, reach, beat, used: used.length, parts: used.map((k) => [NAMES[k], c[k] ** 2]), mean: this.mean(t), turn: used.reduce((s, k) => s + c[k] ** 2 * CLAY[k][2], 0),
      levels: levels.map(({ n, energy, share }) => ({ n, share, energy: energy * units.energy })),
      swing: beat ? Array.from({ length: steps + 1 }, (_, i) => this.mean(t + ((i / steps) - 0.5) * 2 * beat)) : [], spare: [block],
    };
  }
}

/** The density below which nothing shows. */
const thin = (p) => (0.6 * p.cut) / 100;

/** Without WebGL 2: the plane y = 0, with x across and z up. */
function slice(c, { frame: { block, n }, params, look, keep }, [width, height]) {
  const size = 160;
  const side = min(width, height) * 0.96;
  const row = floorOf(n);
  const at = Array.from({ length: size }, (_, i) => {
    const v = (2 * i + 1) / size - 1;
    const u = (0.5 + 0.5 * Math.sign(v) * Math.cbrt(v * v)) * (n - 1);
    return [min(Math.floor(u), n - 2), u - Math.floor(u)];
  });
  const value = (i, k, part) => 0.5 * (block[2 * ((k * n + row) * n + i) + part] + block[2 * ((k * n + row + 1) * n + i) + part]);
  const plane = new Float32Array(2 * size * size);
  for (let j = 0, q = 0; j < size; j++) {
    const [k, b] = at[size - 1 - j];
    for (let i = 0; i < size; i++) {
      const [l, a] = at[i];
      for (let part = 0; part < 2; part++, q++) {
        plane[q] = (1 - b) * ((1 - a) * value(l, k, part) + a * value(l + 1, k, part)) + b * ((1 - a) * value(l, k + 1, part) + a * value(l + 1, k + 1, part));
      }
      const density = plane[q - 2] ** 2 + plane[q - 1] ** 2;
      const left = density ? sqrt(max(1 - thin(params) / density, 0)) : 0;
      plane[q - 2] *= left;
      plane[q - 1] *= left;
    }
  }
  pixels(c, { width: size, height: size, at: [(width - side) / 2, (height - side) / 2, side, side], keep, fill: (out) => paint(plane, out, { gain: 3.2, size: (v) => v, look }) });
  return [{ text: "z", at: [0.5, 0.035] }];
}
const floorOf = (n) => n / 2 - 1; // the two rows either side of y = 0

function chart(c, { frame: { swing, beat, mean }, theme, w, h }) {
  polyline(c, [[0, h / 2], [w, h / 2]], theme.rule, 1);
  if (!beat) return;
  const top = max(...swing.flat().map(abs), 1e-3) * 1.1;
  const y = (v) => h / 2 - (v / top) * (h / 2 - 3);
  const curve = (axis) => swing.map((r, i) => [(i / (swing.length - 1)) * w, y(r[axis])]);
  polyline(c, curve(0), theme.soft, 2, [5, 5]);
  polyline(c, curve(2), theme.strong, 2);
  polyline(c, [[w / 2, 0], [w / 2, h]], theme.veil(0.45), 1);
  disc(c, w / 2, y(mean[0]), 4.5, theme.soft);
  disc(c, w / 2, y(mean[2]), 4.5, theme.strong);
}

const much = (key) => range(`${NAMES[key]}, ${SHAPES[key]}`, [-100, 100, 5], { pp: 25, d2: 65, f3: 80 }[key] ?? 0, {
  text: (v) => (v ? `${abs(v)}${v < 0 ? ", turned over" : ""}` : "none"),
  ...(key === KEYS[0] && { note: "The number is the level: the higher, the further out. The letter says how much the electron turns round the nucleus: $s$ not at all, then $p$, $d$ and $f$ by one step more each. The small number is how much of that is round $z$, and its sign which way. Only the amounts against each other count: 50 of each of two is the same as 100 of each." }),
});
const mix = (some) => ({ ...Object.fromEntries(KEYS.map((k) => [k, 0])), ...some });
export default define({
  name: "sculptor",
  title: "Orbital sculptor",
  shape: "tall",
  kind: "games",
  line: "Mix eight states of hydrogen into one glowing cloud, and watch it move.",
  thumb: { from: 0, to: 8.8, seconds: 7 },
  params: {
    ...Object.fromEntries(KEYS.map((k) => [k, much(k)])),
    cut: range("Leave out what is thin", [0, 60, 2], 20, { text: (v) => (v ? `below ${v}%` : "nothing"), look: true }),
    detail: choice("Points along each side", [40, 56, 80].map((n) => [n, String(n)]), N, { advanced: true, whole: true, note: "More make the cloud smoother and every frame slower." }),
  },
  clock: { unit: "fs", step: 0.25, pace: (p, run) => (run.beat ? run.beat / 7 : 0) },
  still: 1,
  heavy: true,
  simulate: (params) => new Sculpture(params),
  readings: ({ beat, turn, mean, levels }) => ({ beat, turn, x: mean[0], y: mean[1], z: mean[2], energy: levels.reduce((s, l) => s + l.share * l.energy, 0) }),
  again: { label: "Straighten the view", straighten: true },
  presets: {
    Planet: mix({ pp: 25, d2: 65, f3: 80 }),
    Fountain: mix({ p0: 70, d0: 70, f0: 70 }),
    "Pointed drop": mix({ s2: 70, p0: 70 }),
    "Lying dumb-bell": mix({ pp: -70, pm: 70 }),
    Propeller: mix({ d2: 80, pm: 60 }),
    "Start from nothing": mix({}),
  },
  pictures: {
    stage: cloud(({ frame, params }) => ({
      block: frame.block, n: frame.n, cut: thin(params), gain: 20 + 1.2 * params.cut, pins: [{ text: "z", at: [0, 0, 0.78] }],
    }), slice, {
      block: true,
      home: () => ({ yaw: 0.45, pitch: 0.75 }),
      spin: 0.1,
      label: "The electron of a hydrogen atom as a glowing cloud, coloured by phase. Drag it, or use the arrow keys, to turn it.",
      flatLabel: "A slice through a hydrogen atom, with the electron's wavefunction coloured by phase.",
      flatNotice: "No WebGL 2 in this browser, so this is a slice through the nucleus, with x across and z up.",
    }),
    chart: canvas(chart, { label: "The electron's mean position along z and x, a slow beat before and after now" }),
  },
  words: [
    "Each slider adds one state of hydrogen to the cloud. To the left of the middle it adds the same state turned over, with the opposite sign. Where two states agree the cloud grows, and where they disagree it goes dark.",
    STORY,
    "Drag the cloud to turn it.",
  ],
  tell: ({ used, parts, levels, beat, turn, mean, reach }) => {
    const off = hypot(...mean);
    return {
      story: !used
        ? "There is nothing in the mixture. Move a slider."
        : !beat
          ? used === 1 ? "One state alone stands still. Only its phase turns, all of it together, and that is taken out here." : "All of these states have the same energy, so the shape you made stands still. This is how atoms bend their clouds to make bonds."
          : "States of different energy turn their phases at different rates. Where they agree keeps shifting, and so the cloud moves.",
      figure: beat ? [beat.toFixed(2), "femtoseconds for the slowest beat"] : ["still", used ? "one energy, so nothing beats" : "nothing here yet"],
      key: "The electron's mean position, with now in the middle. Line: along $z$. Dashed: along $x$.",
      rows: [
        ["Mean energy", used ? `−${abs(levels.reduce((s, l) => s + l.share * l.energy, 0)).toFixed(2)} eV` : "–"],
        ...(parts ? [["Share of each state", used ? parts.map(([name, share]) => `${name} ${round(100 * share)}%`).join(", ") : "–"]] : []), // in a headset each state has its share beside it
        ["Levels in the mixture", used ? levels.map((l) => `$n = ${l.n}$: ${round(100 * l.share)}%`).join(", ") : "–"],
        ["Turning about $z$", used ? `$${signed(abs(turn) < 5e-3 ? 0 : turn, 2)}\\,\\hbar$ on average` : "–"],
        ["Mean distance off centre", used ? `${off.toFixed(2)} a₀` : "–"],
        ["Width of the cloud shown", `${2 * reach} a₀, or ${(2 * reach * units.length).toFixed(1)} nm`],
      ],
    };
  },
  leavesOut: "The electron's spin, relativity, and the light that such a cloud gives off. Left alone, a real one falls out of all of these states but $2s$, as a rule within about a tenth of a microsecond.",
  notes: [
    ["The states", "Exact states of an electron round a fixed nucleus, without spin or relativity. The first number is the level, the letter the shape, and the small number $m$ the turns of phase round $z$. Together the shares always make 100%."],
    ["The picture", "Colour is the phase of ψ, and opposite colours have opposite sign. Brightness follows |ψ|², counted from its value where the electron is likeliest to be. The cloud is sampled on 56 × 56 × 56 points, unless the advanced settings say otherwise, that crowd towards the nucleus, so the finest detail right at the centre is smoothed."],
    ["Time", "The slowest beat between two neighbouring levels is slowed down to seven seconds. The phase of the lowest level is taken out, so what you see turn is only what turns against it."],
    ["The planet", "The states $2p_{+1}$, $3d_{+2}$ and $4f_{+3}$ are the ones closest to a circular orbit. Added up, they make a lump that goes round the nucleus, which is as near as quantum mechanics comes to Bohr's picture with so few states."],
  ],
});
