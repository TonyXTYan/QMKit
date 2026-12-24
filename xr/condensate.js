// A condensate to put one's hands into: stir it with a rod of light, pull it into two, and let the halves fly through each other.

import * as qm from "../js/qmkit.js";
import { HELIUM } from "../demos/condensate.js";
import { range } from "../demos/kit/define.js";
import { ROOM } from "../demos/kit/style.js";
import { Baker } from "./kit/fog.js";
import { sign } from "./kit/board.js";
import { after, back, clamp, cross, ease, fromTo, length, mixed, place, sub, times, turnAbout, turned, unit } from "./kit/math.js";
import { allowed, usual } from "./settings.js";
import { GAS, Gas, Lookout, BEAM, REST, WALL, stepFor, stiff, wall } from "./gas.js";

const METRES = 0.85 / GAS.reach; // to a unit of the equation
const SPEED = { held: 1.5, flying: 0.4 }; // units of its time for each second of watching
const MOST = 5; // steps in one picture
const SOFT = ROOM.soft;
const GREY = [0.7, 0.69, 0.76];
const LIGHT = [0.62, 0.86, 0.68];
const LAMP = unit([-0.6, 0.65, 0.45]);
export const FAR = 3.6; // as far as the halves can be pulled from the middle
const FLIGHT = 1.9; // units of time until the picture is taken
export const PARK = [-5.2, -2.2]; // where the rod waits, clear of the gas and of its halves
const MOVED = Math.hypot(...PARK); // and it can be drawn no further out than that
// What "Stir it" does with the rod: [time, x, z], in straight lines between them. Twice through the gas, at two thirds of the speed of sound.
const ROUND = { radius: 1.8, speed: 1.4, turns: 1.8 };
// Where the rod goes by itself: in from the side, round once and a bit, and out again. As [when, x, z].
const STIR = (() => {
  const { radius, speed, turns } = ROUND;
  const at = (angle, r) => [-r * Math.cos(angle), r * Math.sin(angle)];
  const way = [PARK, [-4.4, -1.4], ...Array.from({ length: 25 }, (_, i) => at((2 * Math.PI * turns * i) / 24, radius)), at(2 * Math.PI * turns + 0.3, 5), PARK];
  let when = 0;
  return way.map((p, i) => [(when += i ? Math.hypot(p[0] - way[i - 1][0], p[1] - way[i - 1][1]) / (i === 1 || i === way.length - 1 ? 3 : speed) : 0), ...p]);
})();
const thin = 0.06;

// In a trap of 50 Hz across the upright axis, for helium-4 atoms in their metastable state.
const { hbar } = qm.units.SI;
const omega = 2 * Math.PI * 50;
export const UNIT = { length: Math.sqrt(hbar / (HELIUM.m * omega)), time: 1 / omega };
const trapOf = (atoms) => qm.condensate.trap({ atoms, axial: GAS.lift * omega, radial: omega, a: HELIUM.a, m: HELIUM.m, hbar });
/**
 * How many atoms have this chemical potential. The library's trap is for very many of them, whose waves cost nothing to bend, and says that
 * it grows as their number to the power 2/5. For as few as here that is too many by a tenth: xr.test.mjs counts them.
 */
export const BENT = 0.906;
export const ATOMS = BENT * 1e4 * ((GAS.mu * hbar * omega) / trapOf(1e4).chemical(1)) ** 2.5;
const trap = trapOf(ATOMS);
const ms = (units) => `${(units * UNIT.time * 1e3).toFixed(1)} ms`;
const SETTINGS = {
  push: range("Strength of the rod of light", [2, 30, 1], BEAM.push, { advanced: true, text: (v) => `${(v / GAS.mu).toFixed(1)} times the gas`, note: "Its height against the energy with which the atoms push each other in the middle. Under 1 the gas is not parted by it." }),
  flight: range("The picture is taken after", [0.6, FLIGHT, 0.1], FLIGHT, { advanced: true, text: ms, note: "From when the trap goes off. The longer it flies, the wider the stripes." }),
};
const micro = (units) => `${(units * UNIT.length * 1e6).toFixed(1)} µm`;

const PSI = `
uniform sampler3D gas;
uniform float glow;    // over the density that counts as full
const int side = ${GAS.n};
vec2 texel(ivec3 p) { return texelFetch(gas, clamp(p, ivec3(0), ivec3(side - 1)), 0).rg; }
vec2 psi(vec3 p) {
  vec3 c = (0.5 + 0.5 * p) * float(side) - 0.5;
  ivec3 i = ivec3(floor(c));
  vec3 f = c - floor(c);
  vec2 low = mix(mix(texel(i), texel(i + ivec3(1, 0, 0)), f.x), mix(texel(i + ivec3(0, 1, 0)), texel(i + ivec3(1, 1, 0)), f.x), f.y);
  vec2 high = mix(mix(texel(i + ivec3(0, 0, 1)), texel(i + ivec3(1, 0, 1)), f.x), mix(texel(i + ivec3(0, 1, 1)), texel(i + ivec3(1, 1, 1)), f.x), f.y);
  return mix(low, high, f.z) * glow;
}`;

export class Condensate {
  size = [0.72, 0.6];
  lift = -0.02;
  board = [0, -0.62, 0.34];
  #quat = turnAbout([1, 0, 0], 0.85);
  scale = 1;
  back = 1; // how far the page's view has stepped back
  touched = false;
  given = usual(SETTINGS);
  constructor() {
    this.reset();
  }
  /** Back to a gas at rest in one trap. */
  reset() {
    Object.assign(this, { t: 0, owed: 0, flight: null, apart: 0, wanted: 0, quarters: 0, beam: [...PARK], goal: [...PARK], stirring: null, stirred: false });
    if (!this.gas) return;
    Object.assign(this.gas.tools, { ...REST });
    this.gas.start();
    this.lookout.reset();
  }
  tune(values) {
    this.given = allowed(SETTINGS, this.given, values);
    if (this.gas) this.gas.dt = this.beat;
  }
  /** The time of a step: a rod that pushes harder than usual takes shorter ones. */
  get beat() {
    return stepFor(GAS, 50 + Math.max(this.given.push - BEAM.push, 0));
  }
  load(gl) {
    this.gl = gl;
    this.gas = Object.assign(new Gas(gl), { dt: this.beat });
    this.lookout = new Lookout(this.gas);
    this.baker = new Baker(gl, PSI);
    this.block = this.baker.room(GAS.n);
    this.reset();
  }
  get done() {
    return this.flight !== null && this.flight >= this.given.flight;
  }
  step(by, { head, vr, dt }) {
    this.head = head;
    // On a page the gas would grow out of the picture as it flies. In a headset it may: that is the point of standing there.
    this.back = ease(this.back, vr ? 1 : this.flight !== null ? 0.55 : 1, dt ?? by, 0.7);
    if (!by || this.done) return;
    // The gas goes in whole steps, and no more of them for a picture than a slow graphics card can bear. Everything else keeps to its time.
    const flying = this.flight !== null;
    const { tools, dt: one } = this.gas ?? { tools: {}, dt: this.beat };
    this.owed = Math.min(this.owed + (by * (flying ? SPEED.flying : SPEED.held)) / one, MOST);
    const whole = Math.floor(this.owed + 1e-9);
    this.owed -= whole;
    const time = whole * one;
    if (!whole) return;
    // Hands are quicker than anything a gas as cold as this can follow, so the tools come after them at a speed that it can.
    const go = (now, to, most) => {
      const d = to.map((v, i) => v - now[i]);
      const s = Math.min(1, (most * time) / (Math.hypot(...d) || 1));
      return now.map((v, i) => v + d[i] * s);
    };
    if (this.stirring !== null) {
      this.stirring += time;
      const next = STIR.findIndex(([when]) => when > this.stirring);
      if (next < 0) {
        this.stirring = null;
        this.goal = [...PARK];
      } else {
        const [from, to] = [STIR[Math.max(next - 1, 0)], STIR[next]];
        this.goal = mixed(from.slice(1), to.slice(1), (this.stirring - from[0]) / (to[0] - from[0] || 1));
      }
    }
    this.beam = go(this.beam, this.goal, 3.4);
    if (!flying) [this.apart] = go([this.apart], [this.wanted], 1.1); // what is let go stays as far apart as it was
    // In the gas, or in the nearer half of it, which is as narrow as it is held.
    if (!flying && Math.hypot((Math.abs(this.beam[0]) - this.apart) * Math.sqrt(stiff(this.apart)), this.beam[1]) < 3.3) this.stirred = true;
    if (flying) this.flight += time;
    this.t += time;
    Object.assign(tools, { apart: this.apart, trap: flying ? 0 : 1, beam: this.beam, push: flying ? 0 : this.given.push });
    this.gas?.step(whole);
  }
  /** The density that counts as full: it falls as the gas flies apart, and the picture's brightness goes with it. */
  get full() {
    if (!this.flight) return GAS.mu;
    const [p, q] = trap.scales(this.flight * UNIT.time);
    return GAS.mu / (p * q * q) / (this.halves ? 1.6 : 1);
  }
  get halves() {
    return this.apart > 1.6;
  }
  /** The vortices, as [from, to] in the gas's own places. */
  get vortices() {
    return this.lookout?.found ?? { pieces: [], many: 0 };
  }
  bake() {
    const { gl, gas } = this;
    if (this.stirred) this.lookout.look(0.12 * this.full);
    const lamp = times(turned(back(this.#quat), LAMP), 0.07);
    this.baker.bake(this.block, { lamp, cut: thin }, (at) => {
      gl.activeTexture(gl.TEXTURE0);
      gl.bindTexture(gl.TEXTURE_3D, gas.block);
      gl.uniform1i(at("gas"), 0);
      gl.uniform1f(at("glow"), 1 / Math.sqrt(this.full));
    });
  }
  spin(yaw, pitch) {
    this.#quat = after(turnAbout([0, 1, 0], yaw), after(turnAbout([1, 0, 0], pitch), this.#quat));
  }
  zoom(by) {
    this.scale = clamp(this.scale * by, 0.5, 2.4);
  }
  /** From the gas's own places to the scene's, and a movement the other way. */
  #out(p) {
    return times(turned(this.#quat, p), METRES * this.shown);
  }
  #into(v) {
    return times(turned(back(this.#quat), v), 1 / (METRES * this.shown));
  }
  get shown() {
    return this.scale * this.back;
  }
  get ends() {
    return 4.1 + this.apart / 2;
  }
  grips() {
    const head = this.head ?? [0, 0, 1.7];
    const held = this.flight === null;
    const rod = {
      radius: 0.055, first: 1,
      move: ({ by }) => {
        this.touched = true;
        this.stirring = null;
        const [x, , z] = this.#into(by);
        const to = [this.goal[0] + x, this.goal[1] + z];
        const far = Math.hypot(...to);
        this.goal = far > MOVED ? to.map((v) => (MOVED * v) / far) : to;
      },
    };
    const [x, z] = this.beam;
    return [
      ...(held ? [
        ...[0, 3.3].map((y, i) => ({ ...rod, id: `rod ${i}`, at: this.#out([x, y, z]) })),
        ...[-1, 1].map((side) => ({
          id: `half ${side}`, at: this.#out([side * this.ends, 0, 0]), radius: 0.05, first: 1,
          move: ({ by }) => {
            this.touched = true;
            this.wanted = clamp(this.wanted + 2 * side * this.#into(by)[0], 0, FAR);
          },
        })),
      ] : []),
      {
        id: "cloud", at: [0, 0, 0], radius: Math.min(0.42 * this.scale, length(head) * 0.98),
        move: ({ at, by, others: [other] }) => {
          if (other) {
            const [was, now] = [sub(sub(at, by), other), sub(at, other)];
            this.zoom(clamp(length(now) / (length(was) || 1), 0.8, 1.25));
            this.#quat = after(fromTo(was, now), this.#quat);
            return;
          }
          const axis = cross(unit(head), by);
          if (length(axis) > 1e-9) this.#quat = after(turnAbout(unit(axis), length(axis) / (0.42 * this.scale)), this.#quat);
        },
      },
    ];
  }
  things({ head, hot }) {
    const { shown: scale, ends } = this;
    const held = this.flight === null;
    const fogs = [{ room: this.block, model: place([0, 0, 0], this.#quat, GAS.reach * METRES * scale), gain: 6, cut: thin, steps: 72 }];
    const point = (p) => this.#out(p.map((v) => ((v + 0.5) / GAS.n) * 2 * GAS.reach - GAS.reach));
    const lines = this.vortices.pieces.map(([a, b]) => ({ a: point(a), b: point(b), width: 0.007 * scale, tint: [1, 1, 1, 1], inside: true }));
    const balls = [];
    const boards = [];
    if (held) {
      const [x, z] = this.beam;
      const lit = ["rod 0", "rod 1"].some((id) => hot.has(id));
      // The rod in pieces, so that the part in front of the gas is drawn before it and the rest behind.
      for (let i = 0; i < 6; i++) lines.push({ a: this.#out([x, -3.3 + 1.1 * i, z]), b: this.#out([x, -2.2 + 1.1 * i, z]), width: 0.011 * scale, tint: [...LIGHT, lit ? 0.7 : 0.4] });
      balls.push({ at: this.#out([x, 3.3, z]), radius: lit ? 0.022 : 0.018, tint: [...LIGHT, 1] });
      for (const side of [-1, 1]) {
        const on = hot.has(`half ${side}`);
        balls.push({ at: this.#out([side * ends, 0, 0]), radius: on ? 0.022 : 0.018, tint: [0.95, 0.94, 0.97, 1] });
        lines.push({ a: this.#out([side * (ends + 0.2), 0, 0]), b: this.#out([side * (ends + 0.9), 0, 0]), width: 0.002, tint: [...GREY, on ? 0.9 : 0.4] });
      }
      if (!this.touched) {
        boards.push(sign({ id: "stir", at: this.#out([x, 4, z]), head, wide: 0.24, lines: [{ text: "stir", size: 0.024, serif: true, colour: SOFT }] }));
        boards.push(sign({ id: "pull", at: this.#out([ends + 0.5, 0.55, 0]), head, wide: 0.24, lines: [{ text: "pull apart", size: 0.024, serif: true, colour: SOFT }] }));
      }
      if (wall(this.apart) > 0.3) {
        const s = Math.min(1, wall(this.apart) / WALL.push);
        for (const y of [-2.6, 2.6]) lines.push({ a: this.#out([0, y, -2.6]), b: this.#out([0, y, 2.6]), width: 0.003, tint: [...LIGHT, 0.45 * s] });
        for (const w of [-2.6, 2.6]) lines.push({ a: this.#out([0, -2.6, w]), b: this.#out([0, 2.6, w]), width: 0.003, tint: [...LIGHT, 0.45 * s] });
      }
    }
    // Ten micrometres, below it all.
    const ten = 1e-5 / UNIT.length;
    const half = 0.5 * ten * METRES * scale;
    const y = -0.45;
    for (const [a, b] of [[[-half, y], [half, y]], [[-half, y - 0.006], [-half, y + 0.006]], [[half, y - 0.006], [half, y + 0.006]]]) lines.push({ a: [...a, 0.2], b: [...b, 0.2], width: 0.0018, tint: [0.75, 0.74, 0.8, 0.8] });
    boards.push(sign({ id: "ruler", at: [0, y - 0.022, 0.2], head, wide: 0.3, lines: [{ text: "10 µm", size: 0.017, colour: SOFT }] }));
    return { fogs, lines, balls, boards };
  }
  buttons() {
    if (this.flight !== null) return [{ label: "Start again", act: () => this.reset() }];
    return [
      { label: "Stir it", act: () => (this.stirring = this.stirring === null ? 0 : null, this.touched = true), on: this.stirring !== null },
      { label: this.wanted > 0.5 ? "Join them" : "Pull it apart", act: () => (this.wanted = this.wanted > 0.5 ? 0 : 3.5, this.touched = true) },
      ...(this.halves ? [{ label: "Turn one half", act: () => (this.gas?.phase(Math.PI / 2), this.quarters++) }] : []),
      { label: "Let it fly", act: () => Object.assign(this, { flight: 0, owed: 0, stirring: null, touched: true }) },
      { label: "Start again", act: () => this.reset() },
    ];
  }
  /** How far apart the bright sheets are where two waves from the halves cross, if nothing else pushed them. */
  get fringe() {
    return (Math.PI * this.flight) / this.apart;
  }
  tell({ vr } = {}) {
    const flying = this.flight !== null;
    const speed = Math.sqrt(GAS.mu) * (UNIT.length / UNIT.time) * 1e3;
    const story = flying
      ? this.halves
        ? this.done
          ? `Two clouds of atoms went through each other, and in the middle they are striped. Each atom came from both halves at once${this.quarters % 4 ? ", and turning one half's phase has moved the stripes across" : ""}.`
          : "The trap is off. The halves grow into each other, and where they overlap their waves add up in some places and cancel in others."
        : this.stirred
          ? "The trap is off, and the gas grows. Its vortices grow with it, which is how they are photographed in the laboratory."
          : "The trap is off. The atoms push each other outwards, fastest along the axis that held them tightest."
      : this.apart > 0.3
        ? this.halves ? "A sheet of light stands between two halves. Let them fly, and see what they make of each other. Turn the phase of one half first, and it comes out different." : "Pull the ends apart, and a sheet of light rises in the middle and cuts the gas in two."
        : this.stirred
          ? "The rod leaves vortices behind, drawn as white threads. There are no atoms on a thread, and round it the phase runs through all its colours exactly once. A gas that is one wave can turn in no other way."
          : "All these atoms share one wave, so all of them have the same colour. Stir it with the rod of light, or take the two white ends and pull it apart.";
    return {
      story, hint: vr && !this.touched ? "Look at the green rod, pinch, and draw it through the gas. Or pull the white ends apart." : "",
      figure: flying ? [ms(this.flight), "since the trap went off"] : [`${(Math.round(ATOMS / 100) * 100).toLocaleString("en-AU")}`, "helium atoms in one wave"],
      rows: [
        ["Time that has passed", ms(this.t)],
        ["Speed of sound in the middle", `${speed.toFixed(1)} mm/s`],
        ["Smallest thing it can shape", micro(1 / Math.sqrt(2 * GAS.mu))],
        ["Vortices", this.stirred ? String(this.vortices.many) : "none"],
        ["The halves are", this.apart > 0.05 ? `${micro(2 * this.apart)} apart` : "together"],
        ["Stripes to expect", flying && this.halves && this.flight > 0.1 ? `every ${micro(this.fringe)}` : "–"],
      ],
    };
  }
}

const film = {
  seconds: 9,
  still: 0.9,
  start(scene) {
    scene.touched = true;
    scene.wanted = 3.5;
    scene.scale = 1.2;
  },
  step(scene, share) {
    if (share > 0.335 && scene.flight === null) scene.flight = 0;
  },
};

export default {
  name: "condensate",
  title: "Condensate",
  line: "Stir a gas of atoms that is one wave, split it, and let the halves meet again.",
  make: () => new Condensate(),
  settings: SETTINGS,
  film,
  words: [
    "This is a gas so cold that all its atoms share one wave. Colour is the phase of that wave, so a gas at rest has a single colour, and a gas that flows has bands of many.",
  ],
  headset: "Look at the green rod, pinch, and draw it through the gas to stir it. Take a white end and pull to split the gas in two. Pinch the gas itself to turn it, or with both hands to change its size.",
  flat: "Drag the green rod to stir, and a white end to pull the gas apart. Drag anywhere else to turn it. Arrow keys turn it too, and + and − change its size.",
  notes: [
    ["What is computed", "The Gross–Pitaevskii equation in three dimensions, live on your graphics card, on 80 × 80 × 80 points and 250 times for each second that you watch. Vortices and stripes are not put in: they come out of it. The atoms are helium-4 in the metastable state, in a trap of 50 Hz, and a second here is about 5 milliseconds there, and 1 once the trap is off."],
    ["What is left out", "Atoms that are not in the condensate are there only as a little damping, 1%, which lets the gas settle. In a real one they also blur the stripes. The rod follows your hand no faster than 1.3 times the speed of sound. What reaches the edge of the box, 114 µm across, is taken away."],
    ["What is only drawn", "Brightness follows the density, and the thinnest part is left out. While the gas flies apart it is made brighter to match, or it would fade from view. The shading comes from a lamp that is not there, the vortices are marked with white threads, and the rod and the sheet of light would be invisible from the side."],
  ],
};
