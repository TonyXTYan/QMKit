// A table to play on: paint hills and hollows, throw waves at them, and look for the particle.

import { STORY, choice, define, range } from "./kit/define.js";
import { disc, percent, polyline } from "./kit/draw.js";
import { inTurn } from "./kit/effects.js";
import { lay, table as drawTable } from "./kit/field.js";
import { canvas } from "./kit/pictures.js";
import { Table, count, soft, toSegment } from "./parts/table.js";
import { ANY } from "./parts/units.js";

export const SANDBOX = { n: [256, 128], length: [57.6, 32], edge: 3.6, dt: 0.02, fastest: 5, pull: 0.45, still: 0.6, look: 1.3, blur: 0.6, undo: 40 };
const HARD = 40; // walls nothing here gets over

const { cos, sin, hypot, abs } = Math;
/** What the table starts with: its ground, and the wave that is thrown at it. */
export const SCENES = {
  pinball: {
    words: "Pinball",
    ground: (x, y, over) => {
      let v = 0;
      for (let i = -2; i <= 2; i++) for (let j = -2; j <= 2; j++) v = Math.max(v, HARD * soft(hypot(x - 2 - 5.2 * i, y - 4.8 * (j + (i & 1) / 2)) - 1.1, over));
      return v;
    },
    packet: { x: -17, y: 0.6, kx: 3.2, ky: 0.35, sigma: 1.7 },
  },
  empty: { words: "Empty", ground: () => 0, packet: { x: -14, y: 0, kx: 2.5, ky: 0, sigma: 1.5 } },
  slits: {
    words: "Two slits",
    ground: (x, y, over) => HARD * soft(abs(x + 3) - 0.45, over) * (1 - soft(abs(abs(y) - 2.6) - 0.75, over)),
    packet: { x: -14, y: 0, kx: 3.8, ky: 0, sigma: 2.4 },
  },
  wall: {
    words: "Thin wall",
    ground: (x, y, over) => 7.5 * soft(abs(x) - 0.4, over),
    packet: { x: -13, y: 0, kx: 3.4, ky: 0, sigma: 2 },
  },
  ring: {
    words: "Ring",
    ground: (x, y, over) => HARD * soft(abs(hypot(x, y) - 10) - 0.6, over),
    packet: { x: -4.5, y: 0, kx: 0, ky: 2.4, sigma: 1.2 },
  },
  stadium: {
    words: "Stadium",
    ground: (x, y, over) => HARD * soft(abs(toSegment(x, y, [-8, 0], [8, 0]) - 9.5) - 0.6, over),
    packet: { x: -8, y: 2, kx: 3, ky: 1.6, sigma: 1.2 },
  },
  bowl: {
    words: "Round bowl", // V = ω²r²/2, in which this very width neither spreads nor shrinks
    omega: 0.35,
    ground: (x, y) => Math.min(0.5 * 0.35 ** 2 * (x * x + y * y), 22),
    packet: { x: -8, y: 0, kx: 0, ky: 1.6, sigma: Math.sqrt(1 / (2 * 0.35)) },
  },
};

const TOOLS = [["throw", "Throw"], ["wall", "Hill"], ["well", "Hollow"], ["erase", "Flatten"], ["look", "Look"]];
const paints = (tool) => tool === "wall" || tool === "well" || tool === "erase";

/** The table with its clock, what happened last on it, and what can be undone. */
export class SandboxRun {
  t = 0;
  constructor(params, { random }) {
    this.random = random;
    this.params = params;
    this.table = new Table({ ...SANDBOX, edge: params.edge ?? SANDBOX.edge, slope: params.slope ?? 0 });
    this.steps = 0;
    this.past = [];
    const { ground, packet } = SCENES[params.scene];
    const over = 0.35 * this.table.grid.dx;
    this.table.shape((x, y) => ground(x, y, over));
    this.told = 0; // goes up with everything that happens
    this.put(packet, "scene");
  }
  set(params, changed) {
    this.params = params;
    if (changed.includes("slope")) {
      this.table.slope = params.slope;
      this.table.changed();
    }
    return !changed.includes("scene") && !changed.includes("edge");
  }
  advance(by) {
    this.t += by;
    const to = count(this.t, this.table.dt);
    this.table.advance(to - this.steps);
    this.steps = to;
  }
  put(packet, by = "hand") {
    const add = by === "hand" && this.params.join === "add";
    this.table.throwIn(packet, { add });
    const { kx, ky, sigma } = packet;
    this.thrown = { energy: (kx * kx + ky * ky) / 2 + 1 / (4 * sigma * sigma) };
    this.told++;
    this.event = { kind: by === "scene" ? "start" : this.table.waves > 1 ? "joined" : "thrown", waves: this.table.waves };
  }
  // --- what a hand can do ---
  /** Before a stroke: from here on is one thing to undo. */
  mark() {
    this.past.push(Float32Array.from(this.table.V));
    if (this.past.length > SANDBOX.undo) this.past.shift();
  }
  paint(tool, from, to) {
    const { strength, brush } = this.params;
    this.table.stroke({ from, to, radius: brush / 2, height: { wall: strength, well: -strength, erase: 0 }[tool] });
  }
  undo() {
    if (!this.past.length) return;
    this.table.V.set(this.past.pop());
    this.table.changed();
  }
  lookAt(x, y) {
    if (!this.table.waves) return;
    const { yes, chance } = this.table.lookAt(x, y, SANDBOX.look, this.random);
    this.told++;
    this.event = { kind: yes ? "here" : "not", x, y, chance, at: this.t };
  }
  find() {
    if (!this.table.waves) return;
    const { lost } = this.table;
    const at = this.table.find(SANDBOX.blur, this.random);
    this.told++;
    this.event = at ? { kind: "found", ...at, chance: 1 - lost, at: this.t } : { kind: "gone", chance: lost };
  }
  clear() {
    this.table.empty();
    this.event = { kind: "cleared" };
  }
  frame() {
    const { table } = this;
    const { grid: { x, y, nx, ny, dx, dy }, crop, extent, version, lost, waves, V } = table;
    const data = table.texture();
    let peak = 0;
    for (let q = 0; q < data.length; q += 2) peak = Math.max(peak, data[q] * data[q] + data[q + 1] * data[q + 1]);
    return {
      grid: { x, y, nx, ny, dx, dy }, crop, extent, data, V: Float32Array.from(V), version,
      peak: Math.sqrt(peak), on: waves ? 1 - lost : 0, waves, event: this.event, told: this.told, energy: this.thrown.energy, undo: this.past.length, spare: [data],
    };
  }
}

// --- hands ---------------------------------------------------------------------------------------------------------------------------
const layout = (frame, state) => lay(frame.extent, state);
export const clampTo = ({ x0, x1, y0, y1 }, [x, y]) => [Math.min(Math.max(x, x0), x1), Math.min(Math.max(y, y0), y1)];
/** The packet that a pull from `from` to `to` throws: a short one leaves it standing still. */
export function pulled({ from, to }, width) {
  const [dx, dy] = [to[0] - from[0], to[1] - from[1]];
  const long = hypot(dx, dy);
  const k = long < SANDBOX.still ? 0 : Math.min(SANDBOX.pull * long, SANDBOX.fastest);
  return { x: from[0], y: from[1], kx: (k * dx) / (long || 1), ky: (k * dy) / (long || 1), sigma: width };
}
const hand = {
  down(p, state, view) {
    const { frame, params: { tool }, keep } = state;
    const on = layout(frame, state);
    if (!on.inside(p.x, p.y)) return false;
    const at = on.find(p.x, p.y);
    if (tool === "look") {
      keep.cursor = p.touch ? null : at;
      view.act("lookAt", ...at);
    } else if (paints(tool)) {
      view.act("mark");
      view.act("paint", tool, at, at);
      keep.draft = { tool, last: at };
      keep.cursor = at;
    } else keep.draft = { tool, from: at, to: at };
    return true;
  },
  move(p, state, view) {
    const { frame, keep } = state;
    const at = clampTo(frame.extent, layout(frame, state).find(p.x, p.y));
    const { draft } = keep;
    if (!draft) return true;
    if (draft.tool === "throw") draft.to = at;
    else {
      view.act("paint", draft.tool, draft.last, at);
      draft.last = keep.cursor = at;
    }
    return true;
  },
  up(p, { params, keep }, view) {
    const { draft } = keep;
    keep.draft = null;
    if (p?.touch) keep.cursor = null;
    if (draft?.tool === "throw") view.act("put", pulled(draft, params.width));
    return true;
  },
  cancel(p, { keep }) {
    keep.draft = null;
    keep.cursor = null;
    return true;
  },
  over(p, state) {
    const on = layout(state.frame, state);
    state.keep.cursor = on.inside(p.x, p.y) ? on.find(p.x, p.y) : null;
    return true;
  },
  leave(p, { keep }) {
    keep.cursor = null;
    keep.draft = null;
    return true;
  },
  keys: { " ": "Put the pen down, or lift it" },
  /** The arrow keys move the pointer, and Enter or the space bar puts it down and lifts it. */
  key(key, state, view) {
    const { frame, keep } = state;
    const on = layout(frame, state);
    const step = { ArrowLeft: [-1, 0], ArrowRight: [1, 0], ArrowUp: [0, 1], ArrowDown: [0, -1] }[key];
    const spot = (at) => ({ x: on.put(...at)[0], y: on.put(...at)[1], touch: false });
    keep.cursor ??= [0, 0];
    if (step) {
      const [a, b] = on.turned ? [step[1], -step[0]] : step;
      const { from, to } = keep.draft ?? {};
      const at = clampTo(frame.extent, [(to ?? keep.cursor)[0] + 0.8 * a, (to ?? keep.cursor)[1] + 0.8 * b]);
      if (!from) keep.cursor = at;
      if (keep.draft) this.move(spot(at), state, view);
      return true;
    }
    if (key === "Escape" && keep.draft) {
      keep.draft = null;
      return true;
    }
    if (key !== "Enter" && key !== " ") return false;
    if (keep.draft) return this.up(null, state, view);
    return this.down(spot(keep.cursor), state, view);
  },
};

// --- the picture ----------------------------------------------------------------------------------------------------------------------
function draw(c, state) {
  const { frame, params, theme, keep, t } = state;
  const on = layout(frame, state);
  // A wave that has spread out all over the table is faint, so the picture opens up a little, as an eye does.
  const gain = 9 * Math.min(Math.max(0.16 / Math.max(frame.peak, 1e-3), 0.6), 2.4);
  drawTable(c, { ...frame, on, theme, keep, gain, tallest: 22 });
  c.strokeStyle = theme.line;
  c.lineWidth = 1;
  c.strokeRect(...on.at);

  const { event } = frame;
  if (event.at !== undefined && t - event.at < 1.6) {
    const [x, y] = on.put(event.x, event.y);
    const r = (event.kind === "found" ? 1 + 2 * (t - event.at) : SANDBOX.look) * on.k;
    const line = theme.veil(Math.max(0.95 - 0.6 * (t - event.at), 0));
    c.setLineDash(event.kind === "not" ? [5, 5] : []);
    disc(c, x, y, r, null, line, 2);
    c.setLineDash([]);
    const words = { here: "Here", not: "Not here", found: "Found" }[event.kind];
    label(c, on, theme, words, x, y - r - 8);
  }
  const { draft, cursor } = keep;
  if (draft?.tool === "throw") aim(c, on, theme, draft, params.width);
  else if (cursor) {
    const [x, y] = on.put(...cursor);
    const r = { throw: params.width, look: SANDBOX.look }[params.tool] ?? params.brush / 2;
    c.setLineDash(paints(params.tool) ? [] : [4, 4]);
    disc(c, x, y, r * on.k, null, theme.veil(0.75), 1.25);
    c.setLineDash([]);
  }
}
/** Words centred on a place, kept inside the table. */
export function label(c, on, theme, words, x, y) {
  const [left, top, wide] = on.at;
  c.fillStyle = theme.ink;
  c.textAlign = "center";
  c.fillText(words, Math.min(Math.max(x, left + 34), left + wide - 34), Math.max(y, top + 15));
}
/** The wave that is about to be thrown: its width, its way and its energy. */
export function aim(c, on, theme, draft, width) {
  const packet = pulled(draft, width);
  const [x, y] = on.put(packet.x, packet.y);
  disc(c, x, y, width * on.k, theme.veil(0.12), theme.veil(0.9), 1.5);
  const k = hypot(packet.kx, packet.ky);
  if (!k) return;
  const reach = k / SANDBOX.pull;
  const [u, v] = on.put(packet.x + (packet.kx / k) * reach, packet.y + (packet.ky / k) * reach);
  polyline(c, [[x, y], [u, v]], theme.strong, 2);
  const a = Math.atan2(v - y, u - x);
  polyline(c, [2.6, -2.6].map((s) => [u + 11 * cos(a + s), v + 11 * sin(a + s)]).toSpliced(1, 0, [u, v]), theme.strong, 2);
  label(c, on, theme, `energy ${(k * k / 2 + 1 / (4 * width * width)).toFixed(1)}`, u, v - 12);
}

const one = (v) => v.toFixed(1);
export default define({
  name: "sandbox",
  title: "Wavefunction sandbox",
  tab: "Sandbox",
  shape: "full",
  kind: "games",
  line: "Paint hills and hollows, throw waves at them, and look for the particle.",
  thumb: { from: 0, to: 14, seconds: 6, width: 520 },
  modes: "tool",
  params: {
    tool: choice("What a press on the table does", TOOLS, "throw", { look: true }),
    scene: choice("Start from", Object.entries(SCENES).map(([name, { words }]) => [name, words]), "pinball"),
    strength: range("Height of a hill, depth of a hollow", [1, 40, 0.5], 12, { of: "energy", text: one }),
    brush: range("Brush", [0.6, 5, 0.1], 1.4, { of: "length", text: one }),
    width: range("Width of a thrown wave", [0.7, 3, 0.1], 1.5, { of: "length", as: "width", text: one }),
    join: choice("Another throw", [["add", "Joins the wave"], ["replace", "Starts over"]], "add"),
    edge: range("Absorbing edge", [0, 8, 0.4], SANDBOX.edge, { of: "length", advanced: true, text: (v) => (v ? one(v) : "none"), note: "With none, what leaves at one side comes back in at the other. A change starts the table again." }),
    slope: range("Slope of the table", [-1, 1, 0.05], 0, { of: "force", advanced: true, text: (v) => (v ? `${Math.abs(v).toFixed(2)} down to the ${v > 0 ? "right" : "left"}` : "level"), note: "A steady push along the table, as gravity gives on a tilted one. A wave thrown up the slope comes back down. Above zero it goes down to the right. It doesn't show in the picture." }),
  },
  units: ANY,
  clock: { unit: "$\\hbar/E$", real: { unit: "$\\hbar/E$", of: "time", per: () => 1 }, step: 0.25, most: 0.12, pace: () => 2.6 },
  still: 5,
  heavy: true,
  simulate: (params, { random }) => new SandboxRun(params, { random }),
  readings: ({ on, waves, energy }) => ({ on, waves, energy }),
  again: { label: "Clear the wave", act: "clear", play: false },
  buttons: [
    { label: "Find it", act: "find", main: true, off: ({ on }) => on === 0 },
    { label: "Undo", act: "undo", off: ({ undo }) => undo === 0 },
  ],
  pictures: {
    stage: canvas(draw, {
      hand,
      hint: "Drag on the table: that throws a wave, or paints.",
      label: "A table seen from above, with a wave on it. Hills and hollows are shaded in grey. Drag to throw a wave or to paint. With the keyboard, the arrow keys move the pointer and Enter puts it down and lifts it.",
    }),
  },
  sound: {
    says: "A plucked note for each throw, higher the more energy it has. A look answers with two rising notes for yes and a low knock for no. Finding the particle rings on the side where it turned up, and a falling note says that it had left the table.",
    hear: ({ frame: { told, event, energy, extent } }, was) => {
      if (told === was.frame.told) return [];
      const side = event.x === undefined ? 0 : Math.max(-0.8, Math.min((1.6 * (event.x - extent.x0)) / (extent.x1 - extent.x0) - 0.8, 0.8));
      return {
        thrown: [{ pitch: 262 * 2 ** Math.min(energy / 9, 2), seconds: 0.35, loud: 0.2 }],
        joined: [{ pitch: 262 * 2 ** Math.min(energy / 9, 2), seconds: 0.35, loud: 0.2 }],
        here: inTurn([523, 784], { side, loud: 0.2 }),
        not: [{ body: "knock", pitch: 165, seconds: 0.3, side, loud: 0.32 }],
        found: inTurn([784, 1047], { side, gap: 0.07, seconds: 0.8, loud: 0.2 }),
        gone: [{ pitch: 330, to: 110, seconds: 0.6, loud: 0.2 }],
      }[event.kind] ?? [];
    },
  },
  words: [
    "Drag on the table to throw a wave: press where it starts, pull the way it should go, and let go. The longer the pull, the faster. Pick Hill or Hollow to paint what stands in its way, even while it moves.",
    STORY,
  ],
  tell: ({ on, waves, event, energy }, { strength, tool }, say) => ({
    story: {
      start: "There is one particle on this table, and the wave is all the places where it might be.",
      thrown: "One particle, thrown once. It goes round both sides of whatever you put in its way.",
      joined: `Still one particle, now thrown in ${waves === 2 ? "two" : waves} ways at once. Where the waves meet, they interfere.`,
      here: `It was there. The chance of that was ${percent(event.chance ?? 0)}, and now the whole wave is where you looked. Pinned down that tightly, it spreads out fast.`,
      not: `Not there. The chance of finding it was ${percent(event.chance ?? 0)}. Even so the look left a hole in the wave, although nothing was touched.`,
      found: "Found. Of all the places on the table it turned up at one, picked by chance with weight |ψ|², and the rest of the wave is gone.",
      gone: `It had already left the table. The chance of that was ${percent(event.chance ?? 0)}.`,
      cleared: "The table is clear. Throw something in.",
    }[event.kind],
    figure: [waves ? percent(on) : "–", "chance that it is still on the table"],
    bar: { value: on, mark: null },
    rows: [
      ["Energy of the last throw", say(energy, "energy")],
      ["Hills you paint", tool === "erase" ? "flattened" : `${say(strength, "energy")}, ${energy < strength ? "higher than it can climb" : "low enough to climb"}`],
      ["Left over the edges", waves ? percent(1 - on) : "–"],
    ],
  }),
  leavesOut: "One particle without spin, slow against light, in two dimensions. The hills take no energy from it, and nothing disturbs it but your looks.",
  notes: [
    ["What is computed", "The time-dependent Schrödinger equation in two dimensions, by split-step Fourier evolution on 32,768 points, with ħ and the mass set to 1. Hills and hollows are its potential, and painting changes that at once. The edges absorb, as if the table went on for ever."],
    ["Look and Find it", "Look asks one question: is the particle in this soft spot? Yes keeps the part of the wave inside it, and no keeps the rest. Find it asks where the particle is, to within 0.6 units, and takes the answer from |ψ|². Both change the wave exactly as the rules of measurement say."],
    ["Several throws", "A second throw does not add a second particle. It adds another way for the same particle to have been thrown, and all chances are scaled to add up to 1 again. In a real laboratory that would take a beam splitter before the table."],
    ["Colour and shade", "Colour is the phase of ψ. Brightness follows |ψ|, and opens up a little as the wave thins out. Grey is the ground, lit from the upper left, on a scale that flattens the highest hills."],
  ],
});
