// A Bose gas in three dimensions, in the simplest description that has waves, vortices and interference in it: the Gross–Pitaevskii
// equation, i ∂ψ/∂t = (−½∇² + V + |ψ|² − μ)ψ, with ħ = m = ω = 1 for the trap's pull across the upright axis. So a length is √(ħ/mω), and
// |ψ|² is the energy with which atoms push each other. A touch of damping, −i becoming −(i + γ), lets it settle, as the warm atoms round a real one do, for as long as it is trapped.
//
// `Gas` keeps ψ on the graphics card and steps it there. `Twin` does the same sums in plain JavaScript, for tests: it is far too slow to watch.

import { program } from "../demos/kit/surface.js";
import { Threads } from "./threads.js";

/** The gas and its trap. `mu` sets how many atoms there are; `lift` is the trap's pull along the upright axis, against across it. */
export const GAS = { n: 80, reach: 8, mu: 7, lift: 1.4, damping: 0.01 };
/** The time of one step. Longer than 2 over the highest energy on the grid and it would run away. */
export const stepFor = ({ n, reach }, most = 50) => {
  const h = (2 * reach) / n;
  return 1.5 / (8 / (h * h) + most);
};
/** The tools: `apart` pulls two halves of the trap this far from the middle, `beam` is an upright rod of light at [x, z],
 *  which pushes atoms away as hard as `push`. */
export const REST = { apart: 0, trap: 1, beam: [99, 99], push: 0 };
export const BEAM = { width: 0.45, push: 11 };
export const WALL = { width: 0.55, push: 14 };
/** How high the sheet of light between two halves stands when they are this far apart. */
export const wall = (apart) => WALL.push * (1 - Math.exp(-((apart / 1.1) ** 2)));
/** And how much harder each half is then held along the line between them than one whole gas was. Narrow halves overlap more evenly later. */
export const stiff = (apart) => 1 + 5 * Math.min(apart / 2, 1);

export function potential(x, y, z, { apart, trap, beam, push }, { lift }) {
  const along = Math.sqrt(x * x + 0.04) - apart; // smooth where the two halves join
  const low = Math.max(0.2 - apart, 0) ** 2; // so that the bottom of the trap is 0
  const pull = 0.5 * trap * (stiff(apart) * (along * along - low) + z * z + lift * lift * y * y);
  const light = push * Math.exp(-((x - beam[0]) ** 2 + (z - beam[1]) ** 2) / (2 * BEAM.width ** 2));
  return Math.min(pull, 30) + light + trap * wall(apart) * Math.exp(-(x * x) / (2 * WALL.width ** 2));
}
/** How fast the gas is taken away at the edge of the box, so that what flies out does not come back. */
export const drain = (r, reach) => 6 * Math.min(Math.max(r / reach - 0.86, 0) / 0.14, 1) ** 2;

// The same sums twice, one component of ψ at a time. −½∇² takes four neighbours along each axis.
const LAPLACE = [-5 / 2, 4 / 3, -1 / 12];

export class Twin {
  constructor(gas = GAS) {
    Object.assign(this, gas, { gas, h: (2 * gas.reach) / gas.n, tools: { ...REST } });
    const n = gas.n;
    this.re = new Float64Array(n ** 3);
    this.im = new Float64Array(n ** 3);
    this.dt = gas.dt ?? stepFor(gas);
  }
  at(i) {
    return (i + 0.5) * this.h - this.reach;
  }
  fill(f) {
    this.#each((q, x, y, z) => ([this.re[q], this.im[q]] = f(x, y, z)));
    return this;
  }
  #each(f) {
    const { n } = this;
    for (let k = 0, q = 0; k < n; k++) for (let j = 0; j < n; j++) for (let i = 0; i < n; i++, q++) f(q, this.at(i), this.at(j), this.at(k));
  }
  #energy(which, density) {
    const { n, h, mu, tools, gas } = this;
    const f = this[which];
    const out = new Float64Array(f.length);
    const from = (i, j, k) => (i < 0 || j < 0 || k < 0 || i >= n || j >= n || k >= n ? 0 : f[(k * n + j) * n + i]);
    this.V ??= new Float64Array(f.length);
    if (this.made !== JSON.stringify(tools)) {
      this.made = JSON.stringify(tools);
      this.#each((q, x, y, z) => (this.V[q] = potential(x, y, z, tools, gas)));
    }
    for (let k = 0, q = 0; k < n; k++) for (let j = 0; j < n; j++) for (let i = 0; i < n; i++, q++) {
      let sum = 3 * LAPLACE[0] * f[q];
      for (const s of [1, 2]) {
        sum += LAPLACE[s] * (from(i - s, j, k) + from(i + s, j, k) + from(i, j - s, k) + from(i, j + s, k) + from(i, j, k - s) + from(i, j, k + s));
      }
      out[q] = (-0.5 * sum) / (h * h) + (this.V[q] + density[q] * (gas.push ?? 1) - mu) * f[q];
    }
    return out;
  }
  /** One step: ψ's real part by its imaginary part, then the other way round. */
  step(count = 1, still = false) {
    const { re, im, dt, damping, reach, tools } = this;
    for (let s = 0; s < count; s++) {
      for (const [mine, sign, other] of [["re", 1, "im"], ["im", -1, "re"]]) {
        const density = re.map((v, q) => v * v + im[q] * im[q]);
        const own = this.#energy(mine, density);
        const its = still ? null : this.#energy(other, density);
        this.#each((q, x, y, z) => {
          this[mine][q] += dt * ((still ? 0 : sign * its[q]) - (still ? 1 : damping * tools.trap) * own[q]) - (still ? 0 : dt * drain(Math.hypot(x, y, z), reach) * this[mine][q]);
        });
      }
    }
    return this;
  }
  /** The mean of f(x, y, z) over the atoms, and how many there are in all, in the equation's own measure. */
  mean(f) {
    let [sum, all] = [0, 0];
    this.#each((q, x, y, z) => {
      const d = this.re[q] ** 2 + this.im[q] ** 2;
      sum += d * f(x, y, z);
      all += d;
    });
    return { mean: sum / all, all: all * this.h ** 3 };
  }
}

const PLANE = `#version 300 es
in vec2 corner;
void main() { gl_Position = vec4(corner, 0.0, 1.0); }`;
const AT_ONCE = 4; // layers in one go: eight of 32-bit pairs are more than some chips hold
const SLAB = 8; // layers brought back in one go
const SLABS = 2; // and so many of them for each picture

const f = (v) => (Number.isInteger(v) ? `${v}.0` : String(v));
/** One half of a step, or the start, for the layers from `layer` on. */
const SUMS = (gas, body) => `#version 300 es
precision highp float;
precision highp sampler3D;
uniform sampler3D now;
uniform int layer;
uniform float dt, still, part;   // still: 1 to settle into the lowest state; part: 0 for the real half of a step, 1 for the other
uniform vec4 tools;              // how far apart, how much trap, and where the beam is
uniform float push, wall, tight;
uniform vec2 turn;               // a phase to give the half where x > 0
${Array.from({ length: AT_ONCE }, (_, i) => `layout(location = ${i}) out vec2 out${i};`).join("\n")}
const int n = ${gas.n};
const float reach = ${f(gas.reach)}, h = ${f((2 * gas.reach) / gas.n)}, mu = ${f(gas.mu)};
vec2 psi(ivec3 p) {
  if (any(lessThan(p, ivec3(0))) || any(greaterThanEqual(p, ivec3(n)))) return vec2(0.0);
  return texelFetch(now, p, 0).rg;
}
float potential(vec3 r) {
  float along = sqrt(r.x * r.x + 0.04) - tools.x;
  float low = max(0.2 - tools.x, 0.0);
  float pull = 0.5 * tools.y * (tight * (along * along - low * low) + r.z * r.z + ${f(gas.lift ** 2)} * r.y * r.y);
  vec2 off = r.xz - tools.zw;
  float light = push * exp(-dot(off, off) / ${f(2 * BEAM.width ** 2)});
  return min(pull, 30.0) + light + tools.y * wall * exp(-r.x * r.x / ${f(2 * WALL.width ** 2)});
}
vec2 value(int k) {
  ivec3 p = ivec3(ivec2(gl_FragCoord.xy), k);
  vec3 r = (vec3(p) + 0.5) * h - reach;
${body}
}
void main() {
${Array.from({ length: AT_ONCE }, (_, i) => `  out${i} = value(layer + ${i});`).join("\n")}
}`;
const STEP = `
  vec2 z = psi(p);
  vec2 sum = -7.5 * z;
  for (int s = 1; s <= 2; s++) {
    float w = s == 1 ? 4.0 / 3.0 : -1.0 / 12.0;
    sum += w * (psi(p + ivec3(s, 0, 0)) + psi(p - ivec3(s, 0, 0)) + psi(p + ivec3(0, s, 0)) + psi(p - ivec3(0, s, 0)) + psi(p + ivec3(0, 0, s)) + psi(p - ivec3(0, 0, s)));
  }
  vec2 e = -0.5 * sum / (h * h) + (potential(r) + dot(z, z) - mu) * z;
  float own = mix(DAMPING * tools.y, 1.0, still);
  float edge = clamp((length(r) / reach - 0.86) / 0.14, 0.0, 1.0);
  float lost = (1.0 - still) * 6.0 * edge * edge;
  vec2 by = dt * ((1.0 - still) * vec2(e.y, -e.x) - own * e - lost * z);
  return z + (part < 0.5 ? vec2(by.x, 0.0) : vec2(0.0, by.y));`;
const START = `
  // The shape it would have if it cost nothing to bend a wave. Settling does the rest.
  return vec2(sqrt(max(mu - potential(r), 0.0)), 0.0);`;
const PHASE = `
  vec2 z = psi(p);
  return r.x > 0.0 ? vec2(z.x * turn.x - z.y * turn.y, z.x * turn.y + z.y * turn.x) : z;`;

const COPY = "  return psi(p);";

export class Gas {
  constructor(gl, gas = GAS) {
    if (!gl.getExtension("EXT_color_buffer_float")) throw new Error("This one needs pictures of full floating-point numbers, which this browser does not offer.");
    Object.assign(this, { gl, gas, dt: stepFor(gas), tools: { ...REST } });
    const of = (body) => program(gl, PLANE, SUMS(gas, body.replace("DAMPING", f(gas.damping))), "corner");
    this.programs = { step: of(STEP), start: of(START), phase: of(PHASE), copy: of(COPY) };
    this.plane = gl.createVertexArray();
    gl.bindVertexArray(this.plane);
    gl.bindBuffer(gl.ARRAY_BUFFER, gl.createBuffer());
    gl.bufferData(gl.ARRAY_BUFFER, new Float32Array([-1, -1, 1, -1, -1, 1, 1, 1]), gl.STATIC_DRAW);
    gl.enableVertexAttribArray(0);
    gl.vertexAttribPointer(0, 2, gl.FLOAT, false, 0, 0);
    gl.bindVertexArray(null);
    this.rooms = [0, 1].map(() => this.#room(gas.n));
    this.saved = this.#room(gas.n);
    this.moment = 0; // goes up whenever ψ changes
  }
  #room(n) {
    const { gl } = this;
    const block = gl.createTexture();
    gl.bindTexture(gl.TEXTURE_3D, block);
    for (const p of [gl.TEXTURE_MIN_FILTER, gl.TEXTURE_MAG_FILTER]) gl.texParameteri(gl.TEXTURE_3D, p, gl.NEAREST);
    for (const p of [gl.TEXTURE_WRAP_S, gl.TEXTURE_WRAP_T, gl.TEXTURE_WRAP_R]) gl.texParameteri(gl.TEXTURE_3D, p, gl.CLAMP_TO_EDGE);
    gl.texStorage3D(gl.TEXTURE_3D, 1, gl.RG32F, n, n, n);
    const frames = [];
    for (let k = 0; k < n; k += AT_ONCE) {
      const frame = gl.createFramebuffer();
      gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
      for (let i = 0; i < AT_ONCE; i++) gl.framebufferTextureLayer(gl.FRAMEBUFFER, gl.COLOR_ATTACHMENT0 + i, block, 0, k + i);
      gl.drawBuffers(Array.from({ length: AT_ONCE }, (_, i) => gl.COLOR_ATTACHMENT0 + i));
      frames.push(frame);
    }
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    return { block, frames };
  }
  /** ψ now: re and im, where the axes are x, y up and z. */
  get block() {
    return this.rooms[0].block;
  }
  #pass(name, more = () => {}, into = this.rooms[1]) {
    const { gl, gas, tools, rooms } = this;
    const { p, at } = this.programs[name];
    gl.useProgram(p);
    gl.disable(gl.BLEND);
    gl.disable(gl.DEPTH_TEST);
    gl.disable(gl.CULL_FACE);
    gl.viewport(0, 0, gas.n, gas.n);
    gl.activeTexture(gl.TEXTURE0);
    gl.bindTexture(gl.TEXTURE_3D, rooms[0].block);
    gl.uniform1i(at("now"), 0);
    gl.uniform4f(at("tools"), tools.apart, tools.trap, ...tools.beam);
    gl.uniform1f(at("push"), tools.push);
    gl.uniform1f(at("wall"), wall(tools.apart));
    gl.uniform1f(at("tight"), stiff(tools.apart));
    more(at);
    gl.bindVertexArray(this.plane);
    into.frames.forEach((frame, i) => {
      gl.bindFramebuffer(gl.FRAMEBUFFER, frame);
      gl.uniform1i(at("layer"), i * AT_ONCE);
      gl.drawArrays(gl.TRIANGLE_STRIP, 0, 4);
    });
    gl.bindVertexArray(null);
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    if (into !== rooms[1]) return;
    rooms.reverse();
    this.moment++;
  }
  /** The gas at rest in the trap as it is now. */
  start(settle = 280) {
    this.#pass("start");
    this.step(settle, true);
  }
  step(count = 1, still = false) {
    for (let s = 0; s < count; s++) for (const part of [0, 1]) {
      this.#pass("step", (at) => {
        this.gl.uniform1f(at("dt"), this.dt);
        this.gl.uniform1f(at("still"), still ? 1 : 0);
        this.gl.uniform1f(at("part"), part);
      });
    }
  }
  /** Keeps ψ as it is now in `saved`, for as long as it takes to read. */
  save() {
    this.#pass("copy", () => {}, this.saved);
  }
  /** Shines on the half where x > 0 until its phase has moved on by `angle`. */
  phase(angle) {
    this.#pass("phase", (at) => this.gl.uniform2f(at("turn"), Math.cos(angle), Math.sin(angle)));
  }
}

/**
 * Keeps a list of the vortices in the gas. ψ comes back from the graphics card a few layers at a time, without making it wait. All of them
 * are of one moment, which is saved for that, and the list is renewed only when the last of them is here.
 */
export class Lookout {
  constructor(gas) {
    this.gas = gas;
    this.spare = Array.from({ length: 2 * SLABS }, () => gas.gl.createBuffer());
    this.asked = []; // on their way, the oldest first
    this.reset();
  }
  reset() {
    this.rounds = 0; // how often the whole block has come
    this.next = 0;
    this.moment = null; // the one that is being read, or was last
    this.threads = new Threads(this.gas.gas.n);
    for (const { sync, buffer } of this.asked.splice(0)) {
      this.gas.gl.deleteSync(sync);
      this.spare.push(buffer);
    }
    this.found = { pieces: [], many: 0 };
  }
  /** Once for each picture. `dense` is the |ψ|² below which there is no gas to speak of. */
  look(dense) {
    this.#take();
    for (let i = 0; i < SLABS; i++) this.#ask(dense);
  }
  #take() {
    const { gas: { gl, gas: { n } }, threads, asked } = this;
    while (asked.length) {
      const { sync, from, parts, buffer, dense } = asked[0];
      const state = gl.clientWaitSync(sync, 0, 0);
      if (state !== gl.ALREADY_SIGNALED && state !== gl.CONDITION_SATISFIED) break;
      asked.shift();
      gl.deleteSync(sync);
      const got = (this.got ??= new Float32Array(parts * n * n * SLAB));
      gl.bindBuffer(gl.PIXEL_PACK_BUFFER, buffer);
      gl.getBufferSubData(gl.PIXEL_PACK_BUFFER, 0, got);
      gl.bindBuffer(gl.PIXEL_PACK_BUFFER, null);
      this.spare.push(buffer);
      const start = 2 * from * n * n;
      if (parts === 2) threads.data.set(got, start);
      else for (let q = 0; q < n * n * SLAB; q++) {
        threads.data[start + 2 * q] = got[4 * q];
        threads.data[start + 2 * q + 1] = got[4 * q + 1];
      }
      const all = threads.gather(from, SLAB, dense);
      if (!all) continue;
      this.found = all;
      this.rounds++;
      this.next = 0;
    }
  }
  #ask(dense) {
    const { gas, spare } = this;
    const { gl, gas: { n } } = gas;
    if (this.next >= n || !spare.length) return; // everything of this moment is on its way
    if (!this.next) {
      if (this.moment === gas.moment) return; // nothing has moved since
      this.moment = gas.moment;
      gas.save();
      this.dense = dense;
    }
    const buffer = spare.pop();
    const from = this.next;
    this.next += SLAB;
    gl.bindBuffer(gl.PIXEL_PACK_BUFFER, buffer);
    let parts;
    for (let i = 0; i < SLAB; i++) {
      if (i % AT_ONCE === 0) gl.bindFramebuffer(gl.FRAMEBUFFER, gas.saved.frames[(from + i) / AT_ONCE]);
      gl.readBuffer(gl.COLOR_ATTACHMENT0 + (i % AT_ONCE));
      if (!i) {
        // Some hand over pairs, and all hand over fours.
        this.parts ??= gl.getParameter(gl.IMPLEMENTATION_COLOR_READ_FORMAT) === gl.RG && gl.getParameter(gl.IMPLEMENTATION_COLOR_READ_TYPE) === gl.FLOAT ? 2 : 4;
        parts = this.parts;
        gl.bufferData(gl.PIXEL_PACK_BUFFER, 4 * parts * n * n * SLAB, gl.STREAM_READ);
      }
      gl.readPixels(0, 0, n, n, parts === 2 ? gl.RG : gl.RGBA, gl.FLOAT, 4 * parts * n * n * i);
    }
    gl.bindBuffer(gl.PIXEL_PACK_BUFFER, null);
    gl.bindFramebuffer(gl.FRAMEBUFFER, null);
    this.asked.push({ sync: gl.fenceSync(gl.SYNC_GPU_COMMANDS_COMPLETE, 0), from, parts, buffer, dense: this.dense });
    gl.flush();
  }
}
