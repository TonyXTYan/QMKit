// evolve2d.splitStep on the graphics card, through WebGPU, for grids that JavaScript is too slow for. The physics is js/qmkit.js's: this
// takes the phases from its stepper and applies them on the GPU. Where there is no WebGPU it hands the steps back to JavaScript.
//
//     import * as webgpu from "./qmkit-webgpu.js";
//     const stepper = await webgpu.splitStep({ grid, V, dt, mask });
//     psi = await stepper.step(psi, 100);
//
// The GPU works in single precision, because its shader language, WGSL, has no 64-bit floats.
//
// How it works. A step is one pass along x and one along y, or x, y, x with a vector potential. A pass takes whole lines of the grid into
// workgroup memory, transforms, turns the phases and transforms back there. The forward transform leaves the frequencies in digit-reversed
// order and the inverse starts from that, so nothing is ever reordered: the table of phases is stored that way round instead. The
// potential, the mask and any change of gauge go in at the end of a pass.
//
// Every phase is handed over in two parts, a coarse one of 12 bits and the rest. As one float, |e^{iφ}| misses 1 by the same few parts in
// 10⁸ at every step, and the norm drifts in proportion to time. In two parts the rest is far above the round-off of the product it is added
// to, so it counts, and what error is left has no preferred sign. Written as plain products, a·coarse + a·rest is something a shader
// compiler may turn into a·(coarse + rest), one float again; so they are fma calls. Whether a GPU fuses those or not, the result is good.
//
// Where atoms push on each other, V + g|ψ|², or V changes on the way, the shader works that phase u out itself, and hands it over in two parts
// again, 1 and e^{iu} − 1. A loop of js/qmkit.js's `fluid` runs on the card too, so ψ has to come back only to be looked at:
//
//     const stepper = await webgpu.splitStep({ grid, V, dt, g });
//     stepper.load(psi);
//     stepper.follow(gas.loop({ rate, time: 2 * dt }), 2);      // a look every two steps
//     stepper.setPotential(stirred);                            // another V from here on
//     stepper.run(100);

import * as qm from "./qmkit.js";

/** The radices of a transform of n points: fours, and a last two if log2(n) is odd. */
function radices(n) {
  const out = [];
  for (; n >= 4; n /= 4) out.push(4);
  if (n === 2) out.push(2);
  return out;
}

/** Which frequency the forward transform leaves at each place. */
export function digitOrder(n) {
  const order = new Uint32Array(n);
  for (let p = 0; p < n; p++) {
    let span = n;
    let weight = 1;
    let rest = p;
    for (const r of radices(n)) {
      span /= r;
      order[p] += weight * Math.floor(rest / span);
      rest %= span;
      weight *= r;
    }
  }
  return order;
}

/** Complex phases as the shaders take them, each as its coarse part, a whole number of 4096ths of `unit`, and the rest. */
export function twoParts(n, at, unit = 1) {
  const out = new Float32Array(4 * n);
  for (let q = 0; q < n; q++) {
    const z = at(q);
    for (let i = 0; i < 2; i++) {
      out[4 * q + i] = (Math.round((z[i] / unit) * 4096) / 4096) * unit;
      out[4 * q + i + 2] = z[i] - out[4 * q + i];
    }
  }
  return out;
}
/** twoParts(f.c.length, times(f, g)) without a pair of its own for every point, of which a fine grid has a million. */
function turns({ c, s }, g) {
  const n = c.length;
  const out = new Float32Array(4 * n);
  for (let q = 0; q < n; q++) {
    const re = g ? c[q] * g.c[q] - s[q] * g.s[q] : c[q];
    const im = g ? c[q] * g.s[q] + s[q] * g.c[q] : s[q];
    out[4 * q] = Math.round(re * 4096) / 4096;
    out[4 * q + 1] = Math.round(im * 4096) / 4096;
    out[4 * q + 2] = re - out[4 * q];
    out[4 * q + 3] = im - out[4 * q + 1];
  }
  return out;
}
export const times = (f, g) => (g ? (q) => [f.c[q] * g.c[q] - f.s[q] * g.s[q], f.c[q] * g.s[q] + f.s[q] * g.c[q]] : (q) => [f.c[q], f.s[q]]);

const MUL = /* wgsl */ `
fn mul(a: vec2f, w: vec4f) -> vec2f {
  let rest = fma(a.xx, w.zw, a.yy * vec2f(-w.w, w.z));
  return fma(a.xx, w.xy, fma(a.yy, vec2f(-w.y, w.x), rest));
}
fn back(a: vec2f, w: vec4f) -> vec2f { return mul(a, vec4f(w.x, -w.y, w.z, -w.w)); }
`;

/** The transform of the n points in workgroup memory `a`, there and back, as WGSL. `tw` holds the twiddles and `l` is the invocation. */
function transform(n) {
  const lanes = Math.min(256, n / 4);
  const loop = (count, body) => `for (var b = l; b < ${count}u; b += ${lanes}u) {${body}}\n  workgroupBarrier();`;
  const stages = [];
  let span = n;
  for (const r of radices(n)) {
    stages.push({ r, span });
    span /= r;
  }
  const corner = ({ span: s }) => `
    let j = b & ${s / 4 - 1}u;
    let i0 = (b - j) * 4u + j;
    let i1 = i0 + ${s / 4}u; let i2 = i1 + ${s / 4}u; let i3 = i2 + ${s / 4}u;
    let t = j * ${n / s}u;`;
  const two = loop(n / 2, `
    let p = a[2u * b]; let q = a[2u * b + 1u];
    a[2u * b] = p + q; a[2u * b + 1u] = p - q;`);
  const forward = stages.map((s) => (s.r === 2 ? two : loop(n / 4, `${corner(s)}
    let p0 = a[i0] + a[i2]; let p1 = a[i1] + a[i3]; let p2 = a[i0] - a[i2];
    let d = a[i1] - a[i3]; let p3 = vec2f(d.y, -d.x);
    a[i0] = p0 + p1;
    a[i1] = mul(p2 + p3, tw[t]); a[i2] = mul(p0 - p1, tw[2u * t]); a[i3] = mul(p2 - p3, tw[3u * t]);`)));
  const inverse = stages.toReversed().map((s) => (s.r === 2 ? two : loop(n / 4, `${corner(s)}
    let c1 = back(a[i1], tw[t]); let c2 = back(a[i2], tw[2u * t]); let c3 = back(a[i3], tw[3u * t]);
    let p0 = a[i0] + c2; let p2 = a[i0] - c2; let p1 = c1 + c3;
    let d = c1 - c3; let p3 = vec2f(-d.y, d.x);
    a[i0] = p0 + p1; a[i1] = p2 + p3; a[i2] = p0 - p1; a[i3] = p2 - p3;`)));
  return { lanes, loop, forward: forward.join("\n  "), inverse: inverse.join("\n  "), room: `var<workgroup> a: array<vec2f, ${n}>;` };
}

/**
 * e^{−iu}ψ with u from |ψ|² and the two potentials that change, `shift`, which the page writes, and `answer`, a loop's. The series is good to
 * the last digit of a float up to an eighth of a turn, and the rest are whole quarters.
 */
const KICK = /* wgsl */ `
@group(0) @binding(6) var<uniform> pace: vec4f;
@group(0) @binding(7) var<storage, read> shift: array<f32>;
@group(0) @binding(8) var<storage, read> answer: array<f32>;
fn kick(z: vec2f, q: u32, loss: f32) -> vec2f {
  let u = -pace.x * dot(z, z) * (1. - pace.y * loss) - pace.z * (shift[q] + answer[q]);
  let k = round(u * 0.63661977);
  let v = fma(-k, 1.5707963, u);
  let w = v * v;
  let less = -0.5 * w * (1. - w / 12. * (1. - w / 30. * (1. - w / 56.)));
  let s = v * (1. - w / 6. * (1. - w / 20. * (1. - w / 42. * (1. - w / 72.))));
  let p = z + vec2f(z.x * less - z.y * s, z.x * s + z.y * less);
  switch (i32(k) & 3) {
    case 1: { return vec2f(-p.y, p.x); }
    case 2: { return -p; }
    case 3: { return vec2f(p.y, -p.x); }
    default: { return p; }
  }
}`;

/**
 * One axis: lines of n points, `at` the WGSL for the place of point p of line g.x. `each` line may have phases of its own, `turn` says
 * whether another phase follows at every point, `kick` whether one that the shader works out does too, and `take` whether the mask's
 * share of |ψ|² is written down before that.
 */
function axisShader({ n, at, each = false, turn = false, take = false, kick = false }) {
  const { lanes, loop, forward, inverse, room } = transform(n);
  const after = kick ? `kick(a[p], q, ${take ? "loss[q]" : "0."})` : "a[p]";
  return /* wgsl */ `
@group(0) @binding(0) var<storage, read_write> psi: array<vec2f>;
@group(0) @binding(1) var<storage, read> kin: array<vec4f>;
@group(0) @binding(2) var<storage, read> tw: array<vec4f>;
${turn ? "@group(0) @binding(3) var<storage, read> turn: array<vec4f>;" : ""}
${take ? `@group(0) @binding(4) var<storage, read> loss: array<f32>;
@group(0) @binding(5) var<storage, read_write> absorbed: array<f32>;` : ""}
${room}
${MUL}
${kick ? KICK : ""}
@compute @workgroup_size(${lanes})
fn main(@builtin(workgroup_id) g: vec3u, @builtin(local_invocation_index) l: u32) {
  ${loop(n, `let p = b; a[p] = psi[${at}];`)}
  ${forward}
  ${loop(n, `a[b] = mul(a[b], kin[${each ? `g.x * ${n}u + b` : "b"}]);`)}
  ${inverse}
  for (var p = l; p < ${n}u; p += ${lanes}u) {
    let q = ${at};
    ${take ? "absorbed[q] += loss[q] * dot(a[p], a[p]);" : ""}
    psi[q] = ${turn ? `mul(${after}, turn[q])` : after};
  }
}`;
}

/** The body of a shader that does something at every point q. */
const everywhere = (body) => /* wgsl */ `
@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) g: vec3u, @builtin(num_workgroups) w: vec3u) {
  let q = g.y * w.x * 64u + g.x;
  if (q < arrayLength(&psi)) { ${body} }
}`;
const turnShader = (kick) => /* wgsl */ `
@group(0) @binding(0) var<storage, read_write> psi: array<vec2f>;
@group(0) @binding(3) var<storage, read> turn: array<vec4f>;
${MUL}
${kick ? KICK : ""}
${everywhere(`psi[q] = mul(${kick ? "kick(psi[q], q, 0.)" : "psi[q]"}, turn[q]);`)}`;

// A loop on the card. A look writes the change of the density since the last one, over the time between, into `work`; there it goes to
// waves along x, then along y and back with the gain of each wave in between, and back along x, where its real part, cut off at `most`,
// is the potential. For light that only switches it is `most` or nothing.
const lookShader = /* wgsl */ `
@group(0) @binding(0) var<storage, read> psi: array<vec2f>;
@group(0) @binding(1) var<storage, read_write> before: array<f32>;
@group(0) @binding(2) var<storage, read_write> work: array<vec2f>;
@group(0) @binding(3) var<uniform> often: vec4f;
${everywhere("let n = dot(psi[q], psi[q]); work[q] = vec2f((n - before[q]) * often.x, 0.); before[q] = n;")}`;
function wavesShader({ n, at, part }) {
  const { lanes, loop, forward, inverse, room } = transform(n);
  const [there, back] = [part !== "back", part !== "there"];
  return /* wgsl */ `
@group(0) @binding(0) var<storage, read_write> work: array<vec2f>;
@group(0) @binding(1) var<storage, read> tw: array<vec4f>;
${there && back ? "@group(0) @binding(2) var<storage, read> gain: array<f32>;" : ""}
${there ? "" : `@group(0) @binding(2) var<storage, read_write> push: array<f32>;
@group(0) @binding(3) var<uniform> most: vec4f;`}
${room}
${MUL}
@compute @workgroup_size(${lanes})
fn main(@builtin(workgroup_id) g: vec3u, @builtin(local_invocation_index) l: u32) {
  ${loop(n, `let p = b; a[p] = work[${at}];`)}
  ${there ? forward : ""}
  ${there && back ? loop(n, `let p = b; a[p] *= gain[${at}];`) : ""}
  ${back ? inverse : ""}
  for (var p = l; p < ${n}u; p += ${lanes}u) {
    ${there ? `work[${at}] = a[p];` : `let v = a[p].x;
    push[${at}] = select(clamp(v, -most.x, most.x), select(0., sign(v) * most.x, abs(v) > most.x / 10.), most.y > 0.);`}
  }
}`;
}

const SMALLEST = 16;
/** Why this device cannot take the grid, or null if it can. */
function unfit(device, { nx, ny, size }) {
  const { maxComputeWorkgroupStorageSize: line, maxStorageBufferBindingSize: whole, maxBufferSize } = device.limits;
  if (Math.min(nx, ny) < SMALLEST) return `an axis has fewer than ${SMALLEST} points`;
  if (8 * Math.max(nx, ny) > line) return `an axis has more than ${line / 8} points`;
  if (16 * size > Math.min(whole, maxBufferSize)) return "the grid needs more memory in one piece than this GPU gives";
  return null;
}

/** ψ from a run on the GPU: `wave` is the buffer that holds it, an array<vec2f> laid out like the grid, so a page can draw from it. */
class GpuSplitStep2D {
  on = "gpu";
  why = null;
  #buffers = [];
  #spare = new Map(); // buffers to read back through, by size
  #tw; // the twiddles, the lines and the count of workgroups for a pass over all points, which a loop needs too
  #from; // where js/qmkit.js keeps the wave that the forward transform leaves at each place, along x and along y
  #lines;
  #all;
  #at = null; // the potential in the tables
  #nothing = null; // zeros, for a stepper that follows no loop
  #kicks; // the bind groups with a buffer for a loop's answer
  #now;
  #rest; // the pass along y without the potential that goes with it otherwise
  #loop = null;
  #passes = null; // the pipelines of a loop
  constructor(device, cpu, V, moving) {
    const { grid, dt, _gauge: gauge, _loss: loss } = cpu;
    const { nx, ny, size } = grid;
    Object.assign(this, { device, grid, dt, moving });
    const constant = (data, usage = GPUBufferUsage.STORAGE) => this.#constant(data, usage);
    const kept = GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC;
    this.wave = this.#buffer(8 * size, kept);
    this.taken = this.#buffer(4 * size, kept); // what the mask has absorbed, an array<f32>
    this.masked = loss !== null;

    // js/qmkit.js keeps its kinetic phases in bit-reversed order, with the axis first and then the line.
    const places = ({ rev }, n) => {
      const place = new Uint32Array(n);
      rev.forEach((f, b) => (place[f] = b));
      return digitOrder(n).map((f) => place[f]);
    };
    this.#from = [places(cpu._px, nx), places(cpu._py, ny)];
    const kinetic = (n, from, phases, lines) => constant(twoParts(n * lines, (q) => {
      const at = from[q % n] * lines + Math.floor(q / n);
      return [phases.c[at], phases.s[at]];
    }, 1 / n));
    const twiddles = (n) => constant(twoParts(n, (j) => [Math.cos((2 * Math.PI * j) / n), -Math.sin((2 * Math.PI * j) / n)]));
    const turning = (f, g) => constant(turns(f, g));

    const pipeline = (code) => this.#pipeline(code);
    const bind = (p, count, entries) => this.#bind(p, count, entries);
    const alongX = { n: nx, at: `p * ${ny}u + g.x`, each: gauge !== null };
    const alongY = { n: ny, at: `g.x * ${ny}u + p`, each: gauge !== null };
    const take = this.masked;
    const books = take ? { 4: constant(Float32Array.from(loss)), 5: this.taken } : {};
    this.#tw = [twiddles(nx), twiddles(ny)];
    const x = { 0: this.wave, 1: kinetic(nx, this.#from[0], gauge?.x ?? cpu._kx, gauge ? ny : 1), 2: this.#tw[0] };
    const y = { 0: this.wave, 1: kinetic(ny, this.#from[1], gauge?.y ?? cpu._ky, gauge ? nx : 1), 2: this.#tw[1] };
    this.#lines = [{ n: nx, at: alongX.at, count: [ny] }, { n: ny, at: alongY.at, count: [nx] }];
    this.#all = [Math.min(Math.ceil(size / 64), 32768), Math.ceil(size / 64 / 32768)];

    // What the shader's own phase is made of: how much of |ψ|², how much less of it the mask leaves for the second half, and of the potentials.
    const own = (push, less, pace) => (moving ? { 6: constant(Float32Array.of(push, less, pace, 0), GPUBufferUsage.UNIFORM), 7: this.shift } : {});
    if (moving) {
      this.#at = Float64Array.from(V);
      this.shift = this.#buffer(4 * size, kept); // V now less V at the start
      this.#nothing = this.#buffer(4 * size, kept);
    }

    // The passes of a step but its last, and the last, which ends in the potential. The two gauge changes at the ends go with that too. With
    // the mask, |ψ|² is less in the second of the two half steps of the push that `between` makes one of.
    const [push, pace] = [cpu._push, cpu._pace];
    const start = pipeline(turnShader(moving));
    const [close, lines, held] = gauge ? [alongX, ny, x] : [alongY, nx, y];
    const last = pipeline(axisShader({ ...close, turn: true, take, kick: moving }));
    const [first, full, closing] = [turning(cpu._half, gauge?.on), turning(cpu._full), turning(cpu._last, gauge?.off)];
    const [one, whole, two] = [own(push / 2, 0, pace / 2), own(push, take ? 0.5 : 0, pace), own(push / 2, 0, pace / 2)];
    this.#rest = moving && !gauge && !take ? bind(pipeline(axisShader(alongY)), [nx], y) : null;
    this.#kicks = (answer) => {
      const own = moving ? { 8: answer } : {};
      return {
        start: bind(start, this.#all, { 0: this.wave, 3: first, ...one, ...own }),
        between: bind(last, [lines], { ...held, ...books, 3: full, ...whole, ...own }),
        end: bind(last, [lines], { ...held, ...books, 3: closing, ...two, ...own }),
        // The same two by themselves, for a look that comes before them.
        ...(this.#rest && { turn: bind(start, this.#all, { 0: this.wave, 3: full, ...whole, ...own }), rest: bind(start, this.#all, { 0: this.wave, 3: closing, ...two, ...own }) }),
      };
    };
    this.#now = this.#kicks(this.#nothing);
    this.passes = gauge
      ? [
          bind(pipeline(axisShader({ ...alongX, turn: true })), [ny], { ...x, 3: turning(gauge.toY) }),
          bind(pipeline(axisShader({ ...alongY, turn: true })), [nx], { ...y, 3: turning(gauge.toX) }),
        ]
      : [bind(pipeline(axisShader(alongX)), [ny], x)];
  }
  #pipeline(code) {
    const { device } = this;
    return device.createComputePipeline({ layout: "auto", compute: { module: device.createShaderModule({ code }) } });
  }
  #bind(pipeline, count, entries) {
    return {
      pipeline,
      count,
      group: this.device.createBindGroup({
        layout: pipeline.getBindGroupLayout(0),
        entries: Object.entries(entries).map(([binding, buffer]) => ({ binding: Number(binding), resource: { buffer } })),
      }),
    };
  }
  #constant(data, usage) {
    const b = this.#buffer(data.byteLength, usage | GPUBufferUsage.COPY_DST);
    this.device.queue.writeBuffer(b, 0, data);
    return b;
  }
  #buffer(size, usage) {
    const b = this.device.createBuffer({ size, usage });
    this.#buffers.push(b);
    return b;
  }
  load(psi) {
    const data = pack(psi, this.grid.size);
    this.device.queue.writeBuffer(this.wave, 0, data);
    this.device.queue.writeBuffer(this.taken, 0, new Float32Array(this.grid.size));
    if (this.#loop) this.#forget();
  }
  /** Another potential from here on. */
  setPotential(V) {
    asMoving(this, V);
    this.device.queue.writeBuffer(this.shift, 0, Float32Array.from(V, (v, q) => v - this.#at[q]));
  }
  /**
   * From here on the card looks at the density every so many steps itself and answers as `loop`, one of js/qmkit.js's fluid, would. Null ends it.
   * For js/fluid.js, a loop can go on from `before`: the density at the last look or null, `since` steps ago, the potential that is `held` since, and the answers that are
   * still `waiting`, the oldest first.
   */
  follow(loop, every = 1, before = null) {
    this.#loop?.buffers.forEach((b) => {
      b.destroy();
      this.#buffers.splice(this.#buffers.indexOf(b), 1);
    });
    this.#loop = null;
    this.#now = this.#kicks(this.#nothing);
    if (!loop) return;
    asLoop(this, loop, every);
    const { grid: { size, nx, ny } } = this;
    const held = this.#buffers.length;
    const kept = GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC;
    const [last, work] = [this.#buffer(4 * size, kept), this.#buffer(8 * size, kept)];
    // One for each look on its way: a late loop writes one and answers with an older one.
    const answers = Array.from({ length: loop.delay + 1 }, () => this.#buffer(4 * size, kept));
    const uniform = (v, w = 0) => this.#constant(Float32Array.of(v, w, 0, 0), GPUBufferUsage.UNIFORM);
    // The gain of each wave stands where the forward transforms leave that wave, with the 1/n of the way back. The loop's own table goes line by
    // line of y.
    const [fx, fy] = this.#from;
    const gain = this.#constant(Float32Array.from({ length: size }, (_, q) => loop._gain[fy[q % ny] * nx + fx[Math.floor(q / ny)]] / size), GPUBufferUsage.STORAGE);
    const [x, y] = this.#lines;
    const [look, there, both, back] = (this.#passes ??= [lookShader, wavesShader({ ...x, part: "there" }), wavesShader({ ...y, part: "both" }), wavesShader({ ...x, part: "back" })].map((code) => this.#pipeline(code)));
    // A loop that is told to look more often finds its last look longer ago than that.
    const [often, first] = [every, Math.max(every, (before?.since ?? 0) + 1)].map((steps) => (
      this.#bind(look, this.#all, { 0: this.wave, 1: last, 2: work, 3: uniform(every / steps / loop.time) })
    ));
    const waves = [
      this.#bind(there, x.count, { 0: work, 1: this.#tw[0] }),
      this.#bind(both, y.count, { 0: work, 1: this.#tw[1], 2: gain }),
    ];
    const most = uniform(Math.min(loop.most, 3e38), loop.switched ? 1 : 0);
    this.#loop = {
      every, last, answers, often, first, waves,
      writes: answers.map((push) => this.#bind(back, x.count, { 0: work, 1: this.#tw[0], 2: push, 3: most })),
      kicks: answers.map((answer) => this.#kicks(answer)),
      buffers: this.#buffers.slice(held),
    };
    this.#forget(before);
  }
  /** Has the loop start with nothing seen, or go on as `follow` says. */
  #forget(before = null) {
    const { answers, kicks, last } = this.#loop;
    Object.assign(this.#loop, { written: 0, since: before?.since ?? 0, look: before?.last ? "first" : null });
    const put = (b, data) => this.device.queue.writeBuffer(b, 0, Float32Array.from(data));
    if (before?.last) put(last, before.last);
    // The first stands for what is held now, and the others come after it in turn: what is waiting last, and until then what is held.
    const { held = new Float32Array(this.grid.size), waiting = [] } = before ?? {};
    answers.forEach((b, i) => put(b, waiting[i - answers.length + waiting.length] ?? held));
    this.#now = kicks[0];
  }
  /**
   * Goes on by so many steps. The two options are for js/fluid.js, whose potential moves with the time: `each` is called in the middle of every step
   * and gives the potential from there on, and with `soon` an answer of the loop counts from the middle of the step that ends in the look.
   */
  run(steps = 1, { each = null, soon = false } = {}) {
    whole(steps);
    if (soon && !this.#rest) throw new RangeError("an answer can count from the middle of a step only without a mask and a vector potential");
    // Few steps to a submission on a large grid, so that a browser's watchdog never sees one long job.
    const most = Math.min(64, Math.max(1, Math.floor(2 ** 24 / this.grid.size)));
    const loop = this.#loop;
    let encoder = null;
    let pass;
    const go = ({ pipeline, group, count }) => {
      if (!encoder) pass = (encoder = this.device.createCommandEncoder()).beginComputePass();
      pass.setPipeline(pipeline);
      pass.setBindGroup(0, group);
      pass.dispatchWorkgroups(...count);
    };
    const submit = () => {
      if (!encoder) return;
      pass.end();
      this.device.queue.submit([encoder.finish()]);
      encoder = null;
    };
    const see = () => {
      const { length } = loop.answers;
      const { look } = loop;
      go(loop[look ?? "often"]);
      Object.assign(loop, { look: "often", since: 0 });
      if (!look) return; // there is no change before there are two looks
      loop.waves.forEach(go);
      go(loop.writes[loop.written % length]);
      this.#now = loop.kicks[++loop.written % length]; // the oldest, which is this one where there is no delay
    };
    for (let done = 0, open = false; done < steps;) {
      if (!open) go(this.#now.start);
      done++;
      this.passes.forEach(go);
      if (each) {
        submit(); // or the new potential would be there for what has been asked for already
        this.setPotential(each());
      }
      const look = loop && ++loop.since >= loop.every;
      if (look && soon) { // the kick to come turns phases only, so the density is that of the whole step
        go(this.#rest);
        see();
        open = done < steps;
        go(open ? this.#now.turn : this.#now.rest);
      } else {
        open = done < steps && !look;
        go(open ? this.#now.between : this.#now.end);
        if (look) see();
      }
      if (done % most === 0) submit();
    }
    submit();
  }
  async #read(buffer) {
    const { size } = buffer;
    if (!this.#spare.has(size)) this.#spare.set(size, []);
    const copy = this.#spare.get(size).pop() ?? this.#buffer(size, GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ);
    const encoder = this.device.createCommandEncoder();
    encoder.copyBufferToBuffer(buffer, 0, copy, 0, size);
    this.device.queue.submit([encoder.finish()]);
    await copy.mapAsync(GPUMapMode.READ);
    const data = new Float32Array(copy.getMappedRange().slice(0));
    copy.unmap();
    this.#spare.get(size).push(copy);
    return data;
  }
  interleaved() {
    return this.#read(this.wave);
  }
  absorbed() {
    return this.#read(this.taken);
  }
  /** The potential that a loop gives now. */
  answer() {
    return this.#loop ? this.#read(this.#loop.answers[this.#loop.written % this.#loop.answers.length]) : Promise.resolve(new Float32Array(this.grid.size));
  }
  /** What the loop goes by: the density at its last look or null, how many steps ago that was, and the answers on their way, the oldest first. */
  async looks() {
    const { answers, written, last, look, since } = this.#loop;
    const [density, ...waiting] = await Promise.all([look && this.#read(last), ...answers.slice(1).map((_, i) => this.#read(answers[(written + 1 + i) % answers.length]))]);
    return { last: density, since, waiting };
  }
  done() {
    return this.device.queue.onSubmittedWorkDone();
  }
  async step(psi, steps = 1, absorbed = null) {
    fits(absorbed, this.grid.size);
    whole(steps);
    this.load(psi);
    this.run(steps);
    // Both copies are queued before anything is awaited, so another call to step cannot come between.
    const [data, taken] = await Promise.all([this.interleaved(), absorbed && this.masked ? this.absorbed() : null]);
    if (taken) for (let q = 0; q < taken.length; q++) absorbed[q] += taken[q];
    const re = new Float64Array(this.grid.size);
    const im = new Float64Array(this.grid.size);
    for (let q = 0; q < re.length; q++) {
      re[q] = data[2 * q];
      im[q] = data[2 * q + 1];
    }
    return { re, im };
  }
  destroy() {
    for (const b of this.#buffers) b.destroy();
  }
}

/** The same members on js/qmkit.js, in double precision. */
class CpuSplitStep2D {
  on = "cpu";
  #V;
  #loop = null;
  #answer = null;
  constructor(cpu, why, V, moving) {
    Object.assign(this, { why, grid: cpu.grid, dt: cpu.dt, stepper: cpu, masked: cpu._loss !== null, moving });
    this.#V = V;
    this.load(new Float64Array(this.grid.size));
  }
  load(psi) {
    const { size } = this.grid;
    const { re, im } = parts(psi, size);
    this.psi = { re: Float64Array.from(re), im: im ? Float64Array.from(im) : new Float64Array(size) };
    this.taken = new Float64Array(size);
    if (this.#loop) this.follow(this.#loop.loop, this.#loop.every);
  }
  #put() {
    this.stepper = this.stepper.potential(this.#answer ? this.#V.map((v, q) => v + this.#answer[q]) : this.#V);
  }
  setPotential(V) {
    asMoving(this, V);
    this.#V = Float64Array.from(V);
    this.#put();
  }
  follow(loop, every = 1) {
    if (loop) asLoop(this, loop, every);
    this.#loop = loop ? { loop, every, steps: 0, fresh: loop.again() } : null;
    this.#answer = null;
    if (this.moving) this.#put();
  }
  run(steps = 1) {
    whole(steps);
    const loop = this.#loop;
    for (let left = steps; left > 0;) {
      const now = loop ? Math.min(left, loop.every - (loop.steps % loop.every)) : left;
      this.psi = this.stepper.step(this.psi, now, this.taken);
      left -= now;
      if (!loop || (loop.steps += now) % loop.every) continue;
      const { re, im } = this.psi;
      this.#answer = loop.fresh.look(re.map((a, q) => a * a + im[q] * im[q]));
      this.#put();
    }
  }
  async answer() {
    return Float32Array.from(this.#answer ?? new Float32Array(this.grid.size));
  }
  async interleaved() {
    return pack(this.psi, this.grid.size);
  }
  async absorbed() {
    return Float32Array.from(this.taken);
  }
  async done() {}
  async step(psi, steps = 1, absorbed = null) {
    if (!this.#loop) return this.stepper.step(psi, steps, absorbed);
    fits(absorbed, this.grid.size);
    this.load(psi);
    this.run(steps);
    absorbed?.forEach((v, q) => (absorbed[q] = v + this.taken[q]));
    return this.psi;
  }
  destroy() {}
}

function whole(steps) {
  if (!Number.isInteger(steps) || steps < 1) throw new RangeError(`steps must be a positive integer, got ${steps}`);
}
function asMoving({ moving, grid: { size } }, V) {
  if (!moving) throw new RangeError("ask splitStep for a stepper with moving: true to change its potential");
  if (V && V.length !== size) throw new RangeError(`V must have one value per grid point (${size})`);
}
function asLoop(stepper, loop, every) {
  asMoving(stepper);
  whole(every);
  if (loop._gain?.length !== stepper.grid.size) throw new RangeError("the loop is for another grid");
  if (Math.abs(every * stepper.dt - loop.time) > 1e-9 * loop.time) throw new RangeError(`${every} steps take ${every * stepper.dt} and the loop looks every ${loop.time}`);
}
function fits(absorbed, size) {
  if (absorbed && absorbed.length !== size) throw new RangeError(`absorbed must have ${size} values`);
}
function parts(psi, size) {
  const { re, im } = psi.re === undefined ? { re: psi } : psi;
  if (re.length !== size) throw new RangeError(`expected ${size} values, got ${re.length}`);
  return { re, im };
}
function pack(psi, size) {
  const { re, im } = parts(psi, size);
  const out = new Float32Array(2 * size);
  for (let q = 0; q < size; q++) {
    out[2 * q] = re[q];
    if (im) out[2 * q + 1] = im[q];
  }
  return out;
}

/** A GPUDevice with all that its adapter gives of the limits the stepper needs, or null where there is no WebGPU. */
export async function gpuDevice(gpu = globalThis.navigator?.gpu) {
  const adapter = await gpu?.requestAdapter({ powerPreference: "high-performance" });
  if (!adapter) return null;
  const { maxComputeWorkgroupStorageSize, maxStorageBufferBindingSize, maxBufferSize } = adapter.limits;
  return adapter.requestDevice({ requiredLimits: { maxComputeWorkgroupStorageSize, maxStorageBufferBindingSize, maxBufferSize } });
}
let shared = null;
/** One device for every stepper of a page that brings none of its own, and a new one if that is lost. */
function sharedDevice() {
  shared ??= gpuDevice().then((device) => {
    device?.lost.then(() => (shared = null));
    return device;
  }).catch(() => null);
  return shared;
}

/**
 * A stepper for the arguments of qm.evolve2d.splitStep, on the GPU if that can be. `device` is the GPUDevice to use, by default one that
 * all steppers share, and null keeps to JavaScript. The stepper's `on` says "gpu" or "cpu", and `why` the reason for the latter. With
 * `moving` it has `setPotential` and `follow`, as it has with a `g` anyway.
 */
export async function splitStep(options, { device, moving = false } = {}) {
  moving ||= Boolean(options.g); // the tables of phases have no room for g|ψ|²
  const cpu = qm.evolve2d.splitStep(options); // checks the arguments and works out the phases
  const { V } = options;
  const asked = device !== undefined;
  if (!asked) device = await sharedDevice();
  if (!device) return new CpuSplitStep2D(cpu, asked ? "asked to" : "there is no WebGPU here", V, moving);
  const why = unfit(device, cpu.grid);
  if (why) return new CpuSplitStep2D(cpu, why, V, moving);
  for (const kind of ["validation", "out-of-memory", "internal"]) device.pushErrorScope(kind);
  const stepper = new GpuSplitStep2D(device, cpu, V, moving);
  const wrong = (await Promise.all([1, 2, 3].map(() => device.popErrorScope()))).find((e) => e);
  if (!wrong) return stepper;
  stepper.destroy();
  return new CpuSplitStep2D(cpu, `the GPU refused: ${wrong.message}`, V, moving);
}
