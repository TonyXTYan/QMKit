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

/**
 * One axis: lines of n points, `at` the WGSL for the place of point p of line g.x. `each` line may have phases of its own, `turn` says
 * whether another phase follows at every point, and `take` whether the mask's share of |ψ|² is written down before that.
 */
function axisShader({ n, at, each = false, turn = false, take = false }) {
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
  return /* wgsl */ `
@group(0) @binding(0) var<storage, read_write> psi: array<vec2f>;
@group(0) @binding(1) var<storage, read> kin: array<vec4f>;
@group(0) @binding(2) var<storage, read> tw: array<vec4f>;
${turn ? "@group(0) @binding(3) var<storage, read> turn: array<vec4f>;" : ""}
${take ? `@group(0) @binding(4) var<storage, read> loss: array<f32>;
@group(0) @binding(5) var<storage, read_write> absorbed: array<f32>;` : ""}
var<workgroup> a: array<vec2f, ${n}>;
${MUL}
@compute @workgroup_size(${lanes})
fn main(@builtin(workgroup_id) g: vec3u, @builtin(local_invocation_index) l: u32) {
  ${loop(n, `let p = b; a[p] = psi[${at}];`)}
  ${forward.join("\n  ")}
  ${loop(n, `a[b] = mul(a[b], kin[${each ? `g.x * ${n}u + b` : "b"}]);`)}
  ${inverse.join("\n  ")}
  for (var p = l; p < ${n}u; p += ${lanes}u) {
    let q = ${at};
    ${take ? "absorbed[q] += loss[q] * dot(a[p], a[p]);" : ""}
    psi[q] = ${turn ? "mul(a[p], turn[q])" : "a[p]"};
  }
}`;
}

const turnShader = /* wgsl */ `
@group(0) @binding(0) var<storage, read_write> psi: array<vec2f>;
@group(0) @binding(3) var<storage, read> turn: array<vec4f>;
${MUL}
@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) g: vec3u, @builtin(num_workgroups) w: vec3u) {
  let q = g.y * w.x * 64u + g.x;
  if (q < arrayLength(&psi)) { psi[q] = mul(psi[q], turn[q]); }
}`;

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
  constructor(device, cpu) {
    const { grid, dt, _gauge: gauge, _loss: loss } = cpu;
    const { nx, ny, size } = grid;
    Object.assign(this, { device, grid, dt });
    const constant = (data) => {
      const b = this.#buffer(data.byteLength, GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST);
      device.queue.writeBuffer(b, 0, data);
      return b;
    };
    const kept = GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC;
    this.wave = this.#buffer(8 * size, kept);
    this.taken = this.#buffer(4 * size, kept); // what the mask has absorbed, an array<f32>
    this.masked = loss !== null;

    // js/qmkit.js keeps its kinetic phases in bit-reversed order, with the axis first and then the line.
    const kinetic = (n, plan, phases, lines) => {
      const place = new Uint32Array(n);
      plan.rev.forEach((f, b) => (place[f] = b));
      const from = digitOrder(n).map((f) => place[f]);
      return constant(twoParts(n * lines, (q) => {
        const at = from[q % n] * lines + Math.floor(q / n);
        return [phases.c[at], phases.s[at]];
      }, 1 / n));
    };
    const twiddles = (n) => constant(twoParts(n, (j) => [Math.cos((2 * Math.PI * j) / n), -Math.sin((2 * Math.PI * j) / n)]));
    const turning = (f, g) => constant(turns(f, g));

    const pipeline = (code) => device.createComputePipeline({ layout: "auto", compute: { module: device.createShaderModule({ code }) } });
    const bind = (p, count, entries) => ({
      pipeline: p,
      count,
      group: device.createBindGroup({
        layout: p.getBindGroupLayout(0),
        entries: Object.entries(entries).map(([binding, buffer]) => ({ binding: Number(binding), resource: { buffer } })),
      }),
    });
    const alongX = { n: nx, at: `p * ${ny}u + g.x`, each: gauge !== null };
    const alongY = { n: ny, at: `g.x * ${ny}u + p`, each: gauge !== null };
    const take = this.masked;
    const books = take ? { 4: constant(Float32Array.from(loss)), 5: this.taken } : {};
    const x = { 0: this.wave, 1: kinetic(nx, cpu._px, gauge?.x ?? cpu._kx, gauge ? ny : 1), 2: twiddles(nx) };
    const y = { 0: this.wave, 1: kinetic(ny, cpu._py, gauge?.y ?? cpu._ky, gauge ? nx : 1), 2: twiddles(ny) };

    // The passes of a step but its last, and the last, which ends in the potential. The two gauge changes at the ends go with that too.
    const start = pipeline(turnShader);
    this.start = bind(start, [Math.min(Math.ceil(size / 64), 32768), Math.ceil(size / 64 / 32768)], { 0: this.wave, 3: turning(cpu._half, gauge?.on) });
    const [close, lines, held] = gauge ? [alongX, ny, x] : [alongY, nx, y];
    const last = pipeline(axisShader({ ...close, turn: true, take }));
    this.between = bind(last, [lines], { ...held, ...books, 3: turning(cpu._full) });
    this.end = bind(last, [lines], { ...held, ...books, 3: turning(cpu._last, gauge?.off) });
    this.passes = gauge
      ? [
          bind(pipeline(axisShader({ ...alongX, turn: true })), [ny], { ...x, 3: turning(gauge.toY) }),
          bind(pipeline(axisShader({ ...alongY, turn: true })), [nx], { ...y, 3: turning(gauge.toX) }),
        ]
      : [bind(pipeline(axisShader(alongX)), [ny], x)];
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
  }
  run(steps = 1) {
    whole(steps);
    // Few steps to a submission on a large grid, so that a browser's watchdog never sees one long job.
    const most = Math.min(64, Math.max(1, Math.floor(2 ** 24 / this.grid.size)));
    for (let done = 0; done < steps;) {
      const encoder = this.device.createCommandEncoder();
      const pass = encoder.beginComputePass();
      const go = ({ pipeline, group, count }) => {
        pass.setPipeline(pipeline);
        pass.setBindGroup(0, group);
        pass.dispatchWorkgroups(...count);
      };
      if (done === 0) go(this.start);
      for (const to = Math.min(steps, done + most); done < to;) {
        done++;
        this.passes.forEach(go);
        go(done < steps ? this.between : this.end);
      }
      pass.end();
      this.device.queue.submit([encoder.finish()]);
    }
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
  constructor(cpu, why) {
    Object.assign(this, { why, grid: cpu.grid, dt: cpu.dt, stepper: cpu, masked: cpu._loss !== null });
    this.load(new Float64Array(this.grid.size));
  }
  load(psi) {
    const { size } = this.grid;
    const { re, im } = parts(psi, size);
    this.psi = { re: Float64Array.from(re), im: im ? Float64Array.from(im) : new Float64Array(size) };
    this.taken = new Float64Array(size);
  }
  run(steps = 1) {
    whole(steps);
    this.psi = this.stepper.step(this.psi, steps, this.taken);
  }
  async interleaved() {
    return pack(this.psi, this.grid.size);
  }
  async absorbed() {
    return Float32Array.from(this.taken);
  }
  async done() {}
  async step(psi, steps = 1, absorbed = null) {
    return this.stepper.step(psi, steps, absorbed);
  }
  destroy() {}
}

function whole(steps) {
  if (!Number.isInteger(steps) || steps < 1) throw new RangeError(`steps must be a positive integer, got ${steps}`);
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
 * all steppers share, and null keeps to JavaScript. The stepper's `on` says "gpu" or "cpu", and `why` the reason for the latter.
 */
export async function splitStep(options, { device } = {}) {
  const cpu = qm.evolve2d.splitStep(options); // checks the arguments and works out the phases
  const asked = device !== undefined;
  if (!asked) device = await sharedDevice();
  if (!device) return new CpuSplitStep2D(cpu, asked ? "asked to" : "there is no WebGPU here");
  const why = unfit(device, cpu.grid);
  if (why) return new CpuSplitStep2D(cpu, why);
  for (const kind of ["validation", "out-of-memory", "internal"]) device.pushErrorScope(kind);
  const stepper = new GpuSplitStep2D(device, cpu);
  const wrong = (await Promise.all([1, 2, 3].map(() => device.popErrorScope()))).find((e) => e);
  if (!wrong) return stepper;
  stepper.destroy();
  return new CpuSplitStep2D(cpu, `the GPU refused: ${wrong.message}`);
}
