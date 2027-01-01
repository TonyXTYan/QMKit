// A quantum carpet: a particle in a box, with position along one axis and time along the other.

import { choice, define, range } from "./kit/define.js";
import { css, phaseColour } from "./kit/colour.js";
import { SERIF, percent, pixels, polyline } from "./kit/draw.js";
import { canvas } from "./kit/pictures.js";
import { paint } from "./kit/plain.js";
import { CARPET, CarpetRun } from "./parts/sim.js";
import { BOX } from "./parts/units.js";

const GAIN = 0.38;
const FINE = 512; // pixels across the box; ψ is worked out at half as many places and is smooth between them
const MARKS = { 1: ["0", "¼ T", "½ T", "¾ T", "T"], 0.5: ["0", "⅛ T", "¼ T", "⅜ T", "½ T"], 0.125: ["0", "T/16", "⅛ T"] };
const flat = (p) => p.start === "flat";

export default define({
  name: "carpet",
  title: "Quantum carpet",
  line: "A particle in a box spreads, splits into copies of itself and comes back whole.",
  thumb: { from: 0, to: 1, fade: 0 },
  shape: "weave",
  bare: true, // the picture fills its place to the edges, so its button goes with the figures
  params: {
    start: choice("Start as", [["packet", "A packet"], ["flat", "A flat wave"]], "packet"),
    window: choice("Show", [[1, "All of $T$"], [0.5, "Half"], [0.125, "An eighth"]], 1),
    colour: choice("Colour by", [["phase", "Phase"], ["density", "Density only"]], "phase", { look: true }),
    place: range("Starting place", [0.15, 0.85, 0.01], 0.3, { of: "length", text: (v) => v.toFixed(2), off: flat }),
    width: range("Packet width", [0.015, 0.1, 0.005], 0.025, { of: "length", as: "width", text: (v) => v.toFixed(3), off: flat }),
    push: range("Push", [0, 20, 1], 0, { of: "push", text: (v) => `$${Math.round(v)}\\,\\pi\\hbar/L$`, off: flat }),
    terms: range("Energy levels in the sum, at most", [1, 100, 1], 100, { advanced: true, whole: true, note: "Few levels make a coarse carpet: every thread in it is two levels beating." }),
    bend: range("Bend of the energies away from $n^2$", [0, 100, 0.5], 0, {
      advanced: true, text: (v) => (v ? `${v.toFixed(1)} millionths` : "none"), note: "Energies then go as $n^2$ × (1 − this × $n^2$), as they do in a crystal, or for a particle fast enough to feel relativity. The levels fall out of step, and the packet never comes back whole at $T$.",
    }),
  },
  units: BOX,
  clock: { unit: "T, the revival period", real: { unit: "$T$", of: "revival", per: () => 1 }, rest: 0, pace: (p) => p.window / 28 },
  still: (p) => p.window / 4,
  scrub: { step: 0.0005, text: (t, _, say) => say(t, "revival", `${t.toFixed(3)} $T$`) },
  simulate: (params) => new CarpetRun(params),
  readings: ({ back, levels }) => ({ back, levels }),
  pictures: { stage: canvas(draw, {
    label: "Space and time map of the wavefunction in a box, with the probability density at the chosen time beside it",
    touch: (x, y, state) => {
      const { map: [left, top, wide, tall], upright } = place(state);
      if (x < left || y < top || x > left + wide || y > top + tall) return null;
      return state.end * (upright ? (y - top) / tall : (x - left) / wide);
    },
  }) },
  words: [
    "A particle is released inside a box with hard walls. One axis is position and the other is time, so the whole history lies flat. The packet spreads, breaks into smaller copies of itself, and comes back whole.",
    "Energies in a box go as $n^2$, so every phase realigns after one revival period T. Halfway there, the packet stands mirrored on the other side.",
  ],
  tell: ({ back, levels }) => ({ figure: [percent(back), "overlap with the start"], rows: [["Energy levels in the sum", String(levels)]] }),
  leavesOut: "One particle without spin, in one dimension, between walls that nothing gets through. Real walls give way a little. The setting that bends the energies away from $n^2$ is the lab's only step towards a real box.",
  notes: [
    ["Units", "Lengths are shares of the box's width $L$, and times are shares of the revival period $T = 4mL^2/\\pi\\hbar$. The picture shows it for any particle in any box. In other units a push is the speed that it gives the particle."],
    ["Method", "A sum of exact energy states, up to 100 of them, with the average energy's phase taken out. A flat start would need infinitely many, so its sharpest edges are rounded."],
  ],
});

/** Time runs across, or down where the picture is taller than wide. The density stands along the same edge as position. */
function place({ w, h }) {
  const upright = h > w;
  const gutter = Math.min(Math.max(16, 0.04 * w), 48);
  const inner = w - 2 * gutter;
  if (upright) return { upright, strip: [gutter, 0, inner - 34, 96], map: [gutter, 96, inner - 34, h - 96] };
  const strip = Math.max(Math.min(90, inner / 4), 0.15 * inner);
  return { upright, strip: [gutter, 0, strip, h - 30], map: [gutter + strip, 0, inner - strip, h - 30] };
}

/** The map's values at every pixel, with time along the longer side of the picture. */
function weave(map, upright) {
  const { columns, rows } = CARPET;
  const out = new Float32Array(2 * FINE * rows);
  const weights = Array.from({ length: FINE }, (_, i) => {
    const x = ((i + 0.5) * columns) / FINE - 0.5;
    const t = x - Math.floor(x);
    return [Math.floor(x) - 1, ((-0.5 * t + 1) * t - 0.5) * t, (1.5 * t - 2.5) * t * t + 1, ((-1.5 * t + 2) * t + 0.5) * t, (0.5 * t - 0.5) * t * t];
  });
  for (let r = 0; r < rows; r++) {
    for (let i = 0; i < FINE; i++) {
      const [first, ...four] = weights[i];
      let re = 0;
      let im = 0;
      for (let k = 0; k < 4; k++) {
        const q = 2 * (r * columns + Math.min(Math.max(first + k, 0), columns - 1));
        re += four[k] * map[q];
        im += four[k] * map[q + 1];
      }
      const to = 2 * (upright ? r * FINE + i : (FINE - 1 - i) * rows + r);
      out[to] = re;
      out[to + 1] = im;
    }
  }
  return out;
}

const names = new WeakMap(); // so that a map can be told from the next by a short key
let named = 0;
const nameOf = (map) => names.get(map) ?? (names.set(map, ++named), named);

function draw(c, state) {
  const { frame: { map, now, window }, params, t, theme, keep } = state;
  const { upright, strip, map: at } = place(state);
  const phase = params.colour === "phase";
  const [width, height] = upright ? [FINE, CARPET.rows] : [CARPET.rows, FINE];
  pixels(c, {
    width, height, at, keep: (keep.map ??= {}), key: [nameOf(map), upright, phase, theme.name].join(),
    fill: (out) => paint(weave(map, upright), out, { gain: GAIN, size: (v) => v, phase, look: theme.look }),
  });

  // |Ψ|² at the chosen time, along the same edge of the carpet that position runs along.
  const n = CARPET.now;
  const [long, deep] = upright ? [strip[2] / n, strip[3]] : [strip[3] / n, strip[2]];
  for (let i = 0; i < n; i++) {
    const [re, im] = [now[2 * i], now[2 * i + 1]];
    const reach = deep * (1 - Math.exp(-0.16 * (re * re + im * im))) * 0.97;
    c.fillStyle = phase ? css(phaseColour(re, im)) : theme.ink;
    if (upright) c.fillRect(strip[0] + i * long, strip[1] + deep - reach, long + 0.6, reach);
    else c.fillRect(strip[0] + deep - reach, strip[3] - (i + 1) * long, reach, long + 0.6);
  }
  const [x, y, wide, tall] = at;
  const share = Math.min(t / window, 1);
  const line = upright ? [[x, y + share * tall], [x + wide, y + share * tall]] : [[x + share * wide, y], [x + share * wide, y + tall]];
  polyline(c, line, theme.paper, 4);
  polyline(c, line, theme.strong, 2);

  c.font = `15px ${SERIF}`;
  c.fillStyle = theme.soft;
  c.textBaseline = "middle";
  const marks = MARKS[window] ?? ["0", `${window.toFixed(2)} $T$`];
  marks.forEach((text, i) => {
    const s = i / (marks.length - 1);
    const end = i === 0 ? "left" : i === marks.length - 1 ? "right" : "center";
    c.textAlign = upright ? "left" : end;
    if (upright) c.fillText(text, x + wide + 8, y + s * tall + { left: 8, right: -8, center: 0 }[end]);
    else c.fillText(text, x + s * wide, y + tall + 17);
  });
}
