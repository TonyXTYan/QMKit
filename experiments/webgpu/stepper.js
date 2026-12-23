// QMKit's 2D split-step (evolve2d.splitStep) on WebGPU. A trial: nothing in js/, demos/ or the site uses it.
//
// Same physics, layout and arguments as SplitStep2D in js/qmkit.js, in single precision, because WGSL has no 64-bit floats:
// x is the first axis, ψ(x_i, y_j) sits in element i·ny + j, and a step is V/2, kinetic, V/2, then the mask. Not here yet: the
// vector potential A.
//
// Without A the kinetic phase splits into one factor for each axis, so a step is two dispatches. Each takes whole lines of the grid
// into workgroup memory, transforms, turns the phase and transforms back there. The forward transform runs from natural to
// digit-reversed order and the inverse back again, so nothing is ever reordered; the phase table is stored digit-reversed instead.
// The potential goes in at the end of the second dispatch.
//
// Every phase is worked out in double precision here and handed over in two parts, a coarse one of 12 bits and the rest. As one float,
// |e^{iφ}| misses 1 by the same few parts in 10⁸ at every step, and the norm drifts in proportion to time. In two parts the rest is
// far above the round-off of the product it is added to, so it counts, and what error is left has no preferred sign. Written as
// plain products, a·coarse + a·rest is something Metal may turn into a·(coarse + rest), one float again; so they are fma calls. Whether
// a GPU fuses those or not, the result is good.

const TAU = 2 * Math.PI;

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

/**
 * cos and sin of f(q) times size(q), each as a coarse value and the rest. `unit` is a power of two at least as large as any of them,
 * and the coarse value is a whole number of 4096ths of it. `refined = false` gives the nearest float and no rest.
 */
function phaseTable(n, f, { size = () => 1, unit = 1, refined = true }) {
  const out = new Float32Array(4 * n);
  const coarse = (v) => (refined ? (Math.round((v / unit) * 4096) / 4096) * unit : Math.fround(v));
  for (let q = 0; q < n; q++) {
    const w = size(q);
    const c = w * Math.cos(f(q));
    const s = w * Math.sin(f(q));
    out[4 * q] = coarse(c);
    out[4 * q + 1] = coarse(s);
    if (refined) {
      out[4 * q + 2] = c - out[4 * q];
      out[4 * q + 3] = s - out[4 * q + 1];
    }
  }
  return out;
}

const MUL = /* wgsl */ `
fn mul(a: vec2f, w: vec4f) -> vec2f {
  let rest = fma(a.xx, w.zw, a.yy * vec2f(-w.w, w.z));
  return fma(a.xx, w.xy, fma(a.yy, vec2f(-w.y, w.x), rest));
}
fn back(a: vec2f, w: vec4f) -> vec2f { return mul(a, vec4f(w.x, -w.y, w.z, -w.w)); }
`;

/** One axis: lines of n points, `at` the WGSL for the place of point p of line g.x, and what to do with each point on the way out. */
function axisShader({ n, at, last }) {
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
${last ? `@group(0) @binding(3) var<storage, read> turn: array<vec4f>;
@group(0) @binding(4) var<storage, read> loss: array<f32>;
@group(0) @binding(5) var<storage, read_write> absorbed: array<f32>;` : ""}
var<workgroup> a: array<vec2f, ${n}>;
${MUL}
@compute @workgroup_size(${lanes})
fn main(@builtin(workgroup_id) g: vec3u, @builtin(local_invocation_index) l: u32) {
  ${loop(n, `let p = b; a[p] = psi[${at}];`)}
  ${forward.join("\n  ")}
  ${loop(n, "a[b] = mul(a[b], kin[b]);")}
  ${inverse.join("\n  ")}
  for (var p = l; p < ${n}u; p += ${lanes}u) {
    let q = ${at};
    ${last ? "absorbed[q] += loss[q] * dot(a[p], a[p]);\n    psi[q] = mul(a[p], turn[q]);" : "psi[q] = a[p];"}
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

/** The device a page needs, or null where there is no WebGPU. Asks for as much as the adapter gives of the three limits that matter. */
export async function gpuDevice(gpu = globalThis.navigator?.gpu) {
  const adapter = await gpu?.requestAdapter({ powerPreference: "high-performance" });
  if (!adapter) return null;
  const { maxComputeWorkgroupStorageSize, maxStorageBufferBindingSize, maxBufferSize } = adapter.limits;
  const device = await adapter.requestDevice({ requiredLimits: { maxComputeWorkgroupStorageSize, maxStorageBufferBindingSize, maxBufferSize } });
  return { adapter, device };
}

export class GpuSplitStep2D {
  /** The arguments of qm.evolve2d.splitStep, and a GPUDevice. Await `ready` for shader errors. */
  constructor(device, { grid, V, dt, m = 1, hbar = 1, mask = null, A = null, refined = true }) {
    const { nx, ny, size, gx, gy } = grid;
    if (A) throw new RangeError("the WebGPU trial has no vector potential");
    const most = device.limits.maxComputeWorkgroupStorageSize / 8;
    for (const n of [nx, ny]) {
      if (n < 16 || n > most || (n & (n - 1)) !== 0) throw new RangeError(`the WebGPU trial needs a power of two from 16 to ${most} along each axis, got ${n}`);
    }
    if (V.length !== size) throw new RangeError(`V must have one value per grid point (${size})`);
    if (mask && mask.length !== size) throw new RangeError(`mask must have one value per grid point (${size})`);
    Object.assign(this, { device, grid, dt, mask, bytes: 8 * size });
    this.buffers = [];
    const constant = (data) => {
      const b = this.#buffer(data.byteLength, GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST);
      device.queue.writeBuffer(b, 0, data);
      return b;
    };
    const rw = GPUBufferUsage.STORAGE | GPUBufferUsage.COPY_DST | GPUBufferUsage.COPY_SRC;
    this.psi = this.#buffer(8 * size, rw);
    this.taken = this.#buffer(4 * size, rw);

    const kinetic = ({ n, dk }) => {
      const order = digitOrder(n);
      const k = (p) => (order[p] < n / 2 ? order[p] : order[p] - n) * dk;
      return constant(phaseTable(n, (p) => (-hbar * k(p) ** 2 * dt) / (2 * m), { size: () => 1 / n, unit: 1 / n, refined }));
    };
    const twiddles = (n) => constant(phaseTable(n, (j) => (-TAU * j) / n, { refined }));
    const potential = (share, w) => constant(phaseTable(size, (q) => (-share * V[q] * dt) / hbar, { size: w, refined }));
    const masked = mask ? (q) => mask[q] : undefined;
    const [half, last, full] = [potential(0.5), potential(0.5, masked), potential(1, masked)];
    const loss = constant(Float32Array.from({ length: size }, (_, q) => (mask ? 1 - mask[q] ** 2 : 0)));

    const pipeline = (code) => device.createComputePipeline({ layout: "auto", compute: { module: device.createShaderModule({ code }) } });
    const group = (p, entries) => device.createBindGroup({
      layout: p.getBindGroupLayout(0),
      entries: Object.entries(entries).map(([binding, buffer]) => ({ binding: Number(binding), resource: { buffer } })),
    });
    device.pushErrorScope("validation");
    const alongX = pipeline(axisShader({ n: nx, at: `p * ${ny}u + g.x`, last: false }));
    const alongY = pipeline(axisShader({ n: ny, at: `g.x * ${ny}u + p`, last: true }));
    const turn = pipeline(turnShader);
    const y = { 0: this.psi, 1: kinetic(gy), 2: twiddles(ny), 4: loss, 5: this.taken };
    this.start = { pipeline: turn, group: group(turn, { 0: this.psi, 3: half }) };
    this.x = { pipeline: alongX, group: group(alongX, { 0: this.psi, 1: kinetic(gx), 2: twiddles(nx) }) };
    this.between = { pipeline: alongY, group: group(alongY, { ...y, 3: full }) };
    this.end = { pipeline: alongY, group: group(alongY, { ...y, 3: last }) };
    this.ready = device.popErrorScope().then((e) => {
      if (e) throw new Error(e.message);
      return this;
    });
  }
  #buffer(size, usage) {
    const b = this.device.createBuffer({ size, usage });
    this.buffers.push(b);
    return b;
  }
  /** Puts ψ on the GPU and empties what has been absorbed. */
  load(psi) {
    const { size } = this.grid;
    const re = psi.re ?? psi;
    if (re.length !== size) throw new RangeError(`expected ${size} values, got ${re.length}`);
    const data = new Float32Array(2 * size);
    for (let q = 0; q < size; q++) {
      data[2 * q] = re[q];
      data[2 * q + 1] = psi.im ? psi.im[q] : 0;
    }
    this.device.queue.writeBuffer(this.psi, 0, data);
    this.device.queue.writeBuffer(this.taken, 0, new Float32Array(size));
  }
  /** Queues steps on the ψ that is there, and returns at once. `await device.queue.onSubmittedWorkDone()` waits for them. */
  run(steps = 1) {
    if (!Number.isInteger(steps) || steps < 1) throw new RangeError(`steps must be a positive integer, got ${steps}`);
    const { nx, ny, size } = this.grid;
    // Few steps to a submission on a large grid, so that a browser's watchdog never sees one long job.
    const most = Math.min(64, Math.max(1, Math.floor(2 ** 24 / size)));
    for (let done = 0; done < steps;) {
      const encoder = this.device.createCommandEncoder();
      const pass = encoder.beginComputePass();
      const go = ({ pipeline, group }, ...count) => {
        pass.setPipeline(pipeline);
        pass.setBindGroup(0, group);
        pass.dispatchWorkgroups(...count);
      };
      if (done === 0) go(this.start, Math.min(size / 64, 32768), Math.ceil(size / 64 / 32768));
      for (const to = Math.min(steps, done + most); done < to;) {
        done++;
        go(this.x, ny);
        go(done < steps ? this.between : this.end, nx);
      }
      pass.end();
      this.device.queue.submit([encoder.finish()]);
    }
  }
  async #read(buffer) {
    const copy = this.device.createBuffer({ size: buffer.size, usage: GPUBufferUsage.COPY_DST | GPUBufferUsage.MAP_READ });
    const encoder = this.device.createCommandEncoder();
    encoder.copyBufferToBuffer(buffer, 0, copy, 0, buffer.size);
    this.device.queue.submit([encoder.finish()]);
    await copy.mapAsync(GPUMapMode.READ);
    const data = new Float32Array(copy.getMappedRange().slice(0));
    copy.destroy();
    return data;
  }
  /** ψ as the GPU has it: single precision, real and imaginary parts interleaved, which is what the demos' textures take. */
  interleaved() {
    return this.#read(this.psi);
  }
  absorbed() {
    return this.#read(this.taken);
  }
  /** The contract of evolve2d's `step`, except that it has to be awaited: the evolved ψ, and `absorbed` gains what the mask took. */
  async step(psi, steps = 1, absorbed = null) {
    this.load(psi);
    this.run(steps);
    const [data, taken] = await Promise.all([this.interleaved(), absorbed && this.mask ? this.absorbed() : null]);
    const re = new Float64Array(this.grid.size);
    const im = new Float64Array(this.grid.size);
    for (let q = 0; q < re.length; q++) {
      re[q] = data[2 * q];
      im[q] = data[2 * q + 1];
    }
    if (taken) for (let q = 0; q < taken.length; q++) absorbed[q] += taken[q];
    return { re, im };
  }
  destroy() {
    for (const b of this.buffers) b.destroy();
  }
}
