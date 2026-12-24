// The orbital sculptor to stand before: eight states of hydrogen hang in a ring, and each one pulled inwards joins the cloud in the middle.

import * as qm from "../js/qmkit.js";
import sculptor from "../demos/sculptor.js";
import { range } from "../demos/kit/define.js";
import { ROOM } from "../demos/kit/style.js";
import { Baker, table } from "./kit/fog.js";
import { sign } from "./kit/board.js";
import { after, clamp, cross, dot, fromTo, length, place, sub, times, turnAbout, turned, unit } from "./kit/math.js";
import { BEAT, KEYS, Mixture, REACH, STATES, units } from "./mixture.js";
import { allowed, usual } from "./settings.js";

const N = 96; // values along each side of the cloud's block
const SMALL = 40; // and of the small ones
const METRES = 0.7 / REACH[4]; // to a Bohr radius
const RING = { out: 0.54, in: 0.36, front: 0.1, ball: 0.092 };
const NAMES = KEYS.map((k) => sculptor.params[k].label);
const SPOTS = KEYS.map((_, i) => {
  const a = ((207 - (234 * i) / (KEYS.length - 1)) * Math.PI) / 180;
  return [Math.cos(a), Math.sin(a), 0];
});
const SOFT = ROOM.soft;
const thin = 0.12; // the density below which nothing shows, and how solid the rest is: as in the demo
const GAIN = 44;
const SETTINGS = {
  cut: range("Thinnest cloud that shows", [0.02, 0.6, 0.01], thin, { advanced: true, log: true, text: (v) => `${Math.round(100 * v)}%`, note: "Of the density that counts as full. High up, only the hearts of the lobes are left." }),
  gain: range("How solid it looks", [5, 150, 1], GAIN, { advanced: true, log: true, text: (v) => `${(v / GAIN).toFixed(1)}×` }),
  beat: range("Seconds that the slowest beat takes", [2, 40, 1], BEAT, { advanced: true, note: "Between two neighbouring levels. The others keep their pace against it." }),
};
const LAMP = unit([-0.75, 0.55, 0.45]);

// ψ from two tables, along r and along cos θ, a row for each state. Up in the room is the atom's z.
const PSI = `
uniform sampler2D radial, polar;
uniform float bound, far;      // Bohr radii at the edge of the block, and at the end of the table
uniform vec2 parts[8];         // each state's amplitude, over the largest value of its row
const int turns[8] = int[8](${STATES.map(([, , m]) => m).join(", ")});
vec2 times_(vec2 a, vec2 b) { return vec2(a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x); }
vec2 psi(vec3 p) {
  p = vec3(p.x, -p.z, p.y) * bound;
  float r = length(p);
  vec2 e = p.xy / max(length(p.xy), 1e-6);
  float u = 0.5 + 0.5 * p.z / max(r, 1e-6);
  vec2 sum = vec2(0.0);
  for (int i = 0; i < 8; i++) {
    if (dot(parts[i], parts[i]) == 0.0) continue;
    float row = (float(i) + 0.5) / 8.0;
    float size = textureLod(radial, vec2((r / far * 1023.0 + 0.5) / 1024.0, row), 0.0).r * textureLod(polar, vec2((u * 511.0 + 0.5) / 512.0, row), 0.0).r;
    vec2 z = vec2(1.0, 0.0);
    vec2 way = turns[i] < 0 ? vec2(e.x, -e.y) : e;
    for (int k = 0; k < abs(turns[i]); k++) z = times_(z, way);
    sum += size * times_(parts[i], z);
  }
  return sum;
}`;

export class Sculptor {
  size = [0.74, 0.69];
  lift = 0.02;
  board = [0, -0.6, 0.34];
  #quat = turnAbout([1, 0, 0], 0.3);
  #used = false;
  given = usual(SETTINGS);
  constructor() {
    this.mix = new Mixture();
    this.preset("Planet");
    this.mix = new Mixture(this.wanted.sizes, this.wanted.quarters);
    this.scale = 1;
    // Tables for the graphics card, and what each row is worth.
    const h = qm.hydrogen();
    this.far = REACH[4] * 1.1;
    const r = Float64Array.from({ length: 1024 }, (_, i) => (this.far * i) / 1023);
    const u = Float64Array.from({ length: 512 }, (_, i) => (2 * i) / 511 - 1);
    const rows = (f) => STATES.map((s) => Float32Array.from(f(s)));
    this.radial = rows(([n, l]) => h.radial(n, l, r));
    this.tops = this.radial.map((row) => row.reduce((m, v) => Math.max(m, Math.abs(v)), 0));
    this.radial.forEach((row, i) => row.forEach((v, q) => (row[q] = v / this.tops[i])));
    this.polar = rows(([, l, m]) => h.polar(l, m, u));
  }
  tune(values) {
    this.given = allowed(SETTINGS, this.given, values);
    this.mix.takes = this.given.beat;
  }
  preset(name) {
    const values = sculptor.presets[name];
    this.wanted = {
      sizes: Object.fromEntries(KEYS.map((k) => [k, Math.abs(values[k] ?? 0) / 100])),
      quarters: Object.fromEntries(KEYS.map((k) => [k, values[k] < 0 ? 2 : 0])),
    };
    this.mix.set(this.wanted.sizes, this.wanted.quarters);
  }

  load(gl) {
    const flat = (rows) => {
      const out = new Float32Array(rows.length * rows[0].length);
      rows.forEach((row, i) => out.set(row, i * row.length));
      return out;
    };
    this.tables = [table(gl, 1024, 8, flat(this.radial)), table(gl, 512, 8, flat(this.polar))];
    this.gl = gl;
    this.baker = new Baker(gl, PSI);
    this.block = this.baker.room(N);
    this.small = this.baker.room(SMALL, KEYS.length);
    KEYS.forEach((k, i) => {
      const one = new Mixture({ [k]: 1 });
      this.#bake(one, this.small, i, turnAbout([1, 0, 0], 0.3));
    });
  }
  #bake(mix, room, which, turn, cut = thin) {
    const { gl, tables } = this;
    const lamp = times(turned([-turn[0], -turn[1], -turn[2], turn[3]], LAMP), (0.07 * mix.natural) / mix.bound);
    this.baker.bake(room, { which, lamp, cut }, (at) => {
      tables.forEach((t, i) => {
        gl.activeTexture(gl.TEXTURE0 + i);
        gl.bindTexture(gl.TEXTURE_2D, t);
      });
      gl.uniform1i(at("radial"), 0);
      gl.uniform1i(at("polar"), 1);
      gl.uniform1f(at("bound"), mix.bound);
      gl.uniform1f(at("far"), this.far);
      gl.uniform2fv(at("parts"), mix.amplitudes.flatMap((c, i) => c.map((v) => (v * this.tops[i]) / mix.scale)));
    });
  }
  bake() {
    this.#bake(this.mix, this.block, 0, this.#quat, this.given.cut);
  }
  step(by, { head, dt }) {
    this.head = head;
    this.mix.advance(by, dt);
  }
  spin(yaw, pitch) {
    this.#quat = after(turnAbout([0, 1, 0], yaw), after(turnAbout([1, 0, 0], pitch), this.#quat));
  }
  zoom(by) {
    this.scale = clamp(this.scale * by, 0.5, 3.2);
  }
  #at(i) {
    const s = this.mix.sizes[i];
    const [x, y] = times(SPOTS[i], RING.out + (RING.in - RING.out) * s);
    return [x, y, RING.front];
  }
  grips() {
    const head = this.head ?? [0, 0, 1.7];
    return [
      ...KEYS.map((_, i) => ({
        id: `state ${i}`, at: this.#at(i), radius: 0.05, first: 1,
        move: ({ by }) => {
          this.#used = true;
          this.mix.size(i, clamp(this.mix.sizes[i] - dot(by, SPOTS[i]) / (RING.out - RING.in), 0, 1));
        },
        let: () => {
          if (this.mix.sizes[i] < 0.06) this.mix.goal.sizes[i] = 0;
        },
        tap: () => this.mix.turn(i),
      })),
      {
        id: "cloud", at: [0, 0, 0], radius: Math.min(0.32 * this.scale, length(head) * 0.98),
        move: ({ at, by, others: [other] }) => {
          if (other) { // two hands: apart for larger, round each other to turn it
            const [was, now] = [sub(sub(at, by), other), sub(at, other)];
            this.zoom(clamp(length(now) / (length(was) || 1), 0.8, 1.25));
            this.#quat = after(fromTo(was, now), this.#quat);
            return;
          }
          const axis = cross(unit(head), by);
          if (length(axis) > 1e-9) this.#quat = after(turnAbout(unit(axis), length(axis) / (0.36 * this.scale)), this.#quat);
        },
      },
    ];
  }
  things({ head, hot }) {
    const { mix, scale } = this;
    const { shares, mean } = mix.frame();
    const metre = METRES * scale; // to a Bohr radius
    const q = this.#quat;
    const nothing = mix.total <= 0.02;
    const small = turnAbout([1, 0, 0], 0.3);
    const fogs = KEYS.map((_, i) => ({
      room: this.small, which: i, model: place(this.#at(i), small, RING.ball), gain: GAIN, cut: thin, steps: 26, shown: 0.45 + 0.55 * Math.min(1, 4 * mix.sizes[i]),
      turn: [Math.cos(mix.phase(i)), Math.sin(mix.phase(i))],
    }));
    if (!nothing) fogs.push({ room: this.block, model: place([0, 0, 0], q, mix.bound * metre), gain: (this.given.gain * mix.bound) / mix.natural, cut: this.given.cut, steps: 64 });
    const top = turned(q, [0, 1.02 * mix.bound * metre, 0]);
    // The atom's z axis, and the way in for each state.
    const lines = [1, -1].map((side) => ({ a: [0, 0, 0], b: times(top, side), width: 0.0015, tint: [0.7, 0.69, 0.76, 0.35] }));
    KEYS.forEach((_, i) => {
      const [out, into] = [RING.out, RING.in - 0.04].map((r) => [...times(SPOTS[i], r).slice(0, 2), RING.front]);
      const bright = hot.has(`state ${i}`) ? 0.9 : 0.3;
      const at = this.#at(i);
      const near = times(SPOTS[i], 0.6 * RING.ball);
      const [from, to] = [[at[0] + near[0], at[1] + near[1], at[2]], [at[0] - near[0], at[1] - near[1], at[2]]];
      if (dot(sub(out, from), SPOTS[i]) > 0) lines.push({ a: out, b: from, width: 0.0015, tint: [0.7, 0.69, 0.76, bright] });
      if (dot(sub(to, into), SPOTS[i]) > 0) lines.push({ a: to, b: into, width: 0.0015, tint: [0.7, 0.69, 0.76, bright] });
    });
    // A ruler, so that the size of the thing is not forgotten. It keeps to whole steps.
    const long = scale > 1.6 ? 5 : 10;
    const half = (long * metre) / 2;
    const ruler = [0, -0.4, 0.1];
    if (!nothing) for (const [a, b] of [[[-half, 0], [half, 0]], [[-half, -0.006], [-half, 0.006]], [[half, -0.006], [half, 0.006]]]) {
      lines.push({ a: [a[0], ruler[1] + a[1], ruler[2]], b: [b[0], ruler[1] + b[1], ruler[2]], width: 0.0018, tint: [0.75, 0.74, 0.8, 0.8] });
    }
    const boards = KEYS.map((_, i) => {
      const [x, y] = times(SPOTS[i], RING.out + 0.115);
      const quarters = ((mix.goal.quarters[i] % 4) + 4) % 4;
      return sign({
        id: `name ${i}`, at: [x, y, RING.front], head, wide: 0.17,
        lines: [{ text: NAMES[i], size: 0.03, serif: true }, { text: `${Math.round(100 * shares[i])}%${quarters ? ` · ${90 * quarters}°` : ""}`, size: 0.019, colour: SOFT }],
      });
    });
    boards.push(sign({ id: "z", at: times(top, 1.06), head, wide: 0.05, lines: [{ text: "z", size: 0.026, serif: true, colour: SOFT }] }));
    if (!nothing) boards.push(sign({ id: "ruler", at: [0, ruler[1] - 0.022, ruler[2]], head, wide: 0.3, lines: [{ text: `${long} a₀ = ${(long * units.length).toFixed(2)} nm`, size: 0.017, colour: SOFT }] }));
    const [x, y, z] = times(mean, metre);
    return { fogs, lines, boards, balls: nothing ? [] : [{ at: turned(q, [x, z, -y]), radius: 0.0055, tint: [1, 1, 1, 0.95], glow: 1, inside: true }] };
  }
  buttons() {
    const short = { "Pointed drop": "Drop", "Lying dumb-bell": "Dumb-bell", "Start from nothing": "Empty" };
    return Object.keys(sculptor.presets).map((name) => ({ label: short[name] ?? name, act: () => this.preset(name) }));
  }
  tell({ vr } = {}) {
    const { story, figure, rows } = sculptor.tell(this.mix.frame());
    return {
      story, figure, rows: rows.filter(([name]) => !name.startsWith("Width")),
      hint: vr && !this.#used ? "Look at a small cloud, pinch, and pull it towards the middle to add it." : "",
    };
  }
}

/** For its card: two levels only, so that everything is back where it was after one beat. */
const film = {
  seconds: 7,
  start(scene) {
    scene.mix = new Mixture({ pp: 0.75, d2: 0.75 });
    scene.scale = 2.3;
  },
  step(scene, share) {
    const pull = (1 - Math.cos(2 * Math.PI * share)) / 2;
    scene.mix.size(KEYS.indexOf("p0"), 0.75 * pull);
    scene.spin((0.45 * 2 * Math.PI * Math.cos(2 * Math.PI * share)) / (60 * 7), 0);
  },
};

export default {
  name: "sculptor",
  title: "Orbital sculptor",
  line: "Stand before an atom and pull its states together with your hands.",
  make: () => new Sculptor(),
  settings: SETTINGS,
  film,
  words: [
    "Eight states of hydrogen hang in a ring. Pull one towards the middle and it joins the cloud there, more of it the further in it goes. Tap one to give its phase a quarter turn. Where the states agree the cloud grows, and where they disagree it goes dark.",
    "The white dot is where the electron is on average. When states of different energy are mixed, it moves, and that is what makes an atom shine.",
  ],
  headset: "Look at a small cloud, pinch your fingers, and pull. Pinch the big cloud to turn it, or with both hands to make it larger or smaller. You can also walk round it, or into it.",
  flat: "Drag the small clouds, or drag anywhere else to turn the big one. Arrow keys turn it too, and + and − change its size.",
  notes: [
    ["What is computed", "The exact states of an electron round a fixed nucleus, without spin or relativity, added up with their sizes and phases on 96 × 96 × 96 points for every picture. The shares always make 100%. The white dot is the exact mean position, in the same scale."],
    ["What is only drawn", "An atom does not look like this, because it cannot be seen at all. Brightness follows |ψ|², counted from its value where the electron is likeliest to be, and the thinnest part is left out. Colour is the phase of ψ, and the shading that gives the cloud a body comes from a lamp that is not there."],
    ["Size and time", "The atom is about 320 million times larger than life, and all states keep to the same scale, so a state of n = 2 really is that much smaller than one of n = 4. The slowest beat between two neighbouring levels is slowed down to seven seconds. The phase of the lowest level is taken out."],
  ],
};
