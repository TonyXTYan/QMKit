// A wave on a 2D grid that stays on the graphics card between frames, on js/qmkit-webgpu.js. What a picture needs is read back, and what
// happens between two pictures is noted down on the card: how much each row of a screen has taken so far, and how much is in a spot.

import { webgpu } from "./where.js";

const tally = (size, ny, first, spot) => /* wgsl */ `
@group(0) @binding(0) var<storage, read> psi: array<vec2f>;
@group(0) @binding(1) var<storage, read> taken: array<f32>;
@group(0) @binding(2) var<uniform> at: vec4u;
@group(0) @binding(3) var<storage, read_write> notes: array<f32>;
@group(0) @binding(4) var<storage, read> spot: array<u32>;
@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) g: vec3u) {
  if (g.x > ${ny}u) { return; }
  var s = 0.;
  if (g.x < ${ny}u) {
    for (var q = ${first * ny}u + g.x; q < ${size}u; q += ${ny}u) { s += taken[q]; }
  } else {
    for (var i = 0u; i < ${spot}u; i++) { let z = psi[spot[i]]; s += dot(z, z); }
  }
  notes[at.x * ${ny + 1}u + g.x] = s;
}`;
const ROOM = 64; // notes that are taken before they are read back

export class CardWave {
  #tail; // each call waits for the one before
  #buffers = [];
  /** `first` is the column where the screen starts, and `spot` lists the cells whose probability is watched. */
  constructor(device, options, { first = null, spot = [] } = {}) {
    Object.assign(this, { device, first, grid: options.grid });
    this.#tail = this.#open(options, spot);
  }
  async #open(options, spot) {
    const { device, grid: { size, ny }, first } = this;
    const { splitStep } = await webgpu(); // here already, because `device` came from it
    this.stepper = await splitStep(options, { device });
    if (this.stepper.on !== "gpu") throw new Error(this.stepper.why);
    if (first === null) return;
    const buffer = (bytes, usage, data) => {
      const b = device.createBuffer({ size: bytes, usage });
      if (data) device.queue.writeBuffer(b, 0, data);
      this.#buffers.push(b);
      return b;
    };
    const { STORAGE, UNIFORM, COPY_DST, COPY_SRC, MAP_READ } = GPUBufferUsage;
    const module = device.createShaderModule({ code: tally(size, ny, first, spot.length) });
    const pipeline = device.createComputePipeline({ layout: "auto", compute: { module, entryPoint: "main" } });
    this.at = buffer(16, UNIFORM | COPY_DST);
    this.notes = buffer(4 * ROOM * (ny + 1), STORAGE | COPY_SRC);
    this.copy = buffer(4 * ROOM * (ny + 1), COPY_DST | MAP_READ);
    const cells = buffer(4 * Math.max(spot.length, 1), STORAGE | COPY_DST, Uint32Array.from(spot.length ? spot : [0]));
    const group = device.createBindGroup({ layout: pipeline.getBindGroupLayout(0), entries: [this.stepper.wave, this.stepper.taken, this.at, this.notes, cells].map((b, binding) => ({ binding, resource: { buffer: b } })) });
    this.pass = { pipeline, group, count: Math.ceil((ny + 1) / 64) };
  }
  #next(f) {
    return (this.#tail = this.#tail.then(f));
  }
  /** Kept once everything asked for so far is done. */
  get ready() {
    return this.#tail;
  }
  load(psi) {
    return this.#next(() => this.stepper.load(psi));
  }
  run(steps) {
    return this.#next(() => this.stepper.run(steps));
  }
  /** Goes on `count` times by `steps`, and gives for each time what the rows of the screen have taken so far, and the most there was in the spot. */
  watch(count, steps) {
    return this.#next(async () => {
      const { device, stepper, grid: { ny, dA } } = this;
      const rows = [];
      let most = 0;
      for (let done = 0; done < count;) {
        const now = Math.min(count - done, ROOM);
        for (let i = 0; i < now; i++) {
          stepper.run(steps);
          device.queue.writeBuffer(this.at, 0, new Uint32Array([i, 0, 0, 0]));
          const encoder = device.createCommandEncoder();
          const pass = encoder.beginComputePass();
          pass.setPipeline(this.pass.pipeline);
          pass.setBindGroup(0, this.pass.group);
          pass.dispatchWorkgroups(this.pass.count);
          pass.end();
          device.queue.submit([encoder.finish()]);
        }
        const bytes = 4 * now * (ny + 1);
        const encoder = device.createCommandEncoder();
        encoder.copyBufferToBuffer(this.notes, 0, this.copy, 0, bytes);
        device.queue.submit([encoder.finish()]);
        await this.copy.mapAsync(GPUMapMode.READ, 0, bytes);
        const data = new Float32Array(this.copy.getMappedRange(0, bytes));
        for (let i = 0; i < now; i++) {
          rows.push(Float64Array.from(data.subarray(i * (ny + 1), i * (ny + 1) + ny), (v) => v * dA));
          most = Math.max(most, data[i * (ny + 1) + ny] * dA);
        }
        this.copy.unmap();
        done += now;
      }
      return { rows, most };
    });
  }
  /** The wave as pairs of numbers, and with `taken` also what the edges have absorbed in each cell. */
  read({ taken = false } = {}) {
    return this.#next(() => Promise.all([this.stepper.interleaved(), taken ? this.stepper.absorbed() : null]));
  }
  destroy() {
    const gone = () => {
      this.stepper?.destroy();
      for (const b of this.#buffers) b.destroy();
    };
    this.#tail = this.#tail.then(gone, gone);
  }
}
