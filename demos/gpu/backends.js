// Every way this page knows of taking the steps of a 2D wave in a browser, behind one set of members:
//
//     load(psi); run(steps); await done();     a wave, on it goes, and it is there
//     await interleaved()                      ψ in the page as pairs of 32-bit floats, which is what the demos draw from
//     await absorbed()                         what the mask has taken since load
//     await draw(peak)                         a picture that stays on the graphics card, for those that are on it
//     follow(loop, every)                      from here on a loop looks at |ψ|² every so many steps, `{ density, rate, time, most }`
//     destroy()
//
// No DOM here, so it also runs in Node.

import * as qm from "../../js/qmkit.js";
import { gpuDevice, splitStep } from "../../js/qmkit-webgpu.js";
import { load } from "../../rust/qmkit-wasm/js/qmkit_wasm.js";
import { WebGlSplitStep2D, context } from "./webgl.js";

const PAINT = 512; // points along a side of the picture that draw() makes

function pack({ re, im }) {
  const out = new Float32Array(2 * re.length);
  for (let q = 0; q < re.length; q++) {
    out[2 * q] = re[q];
    out[2 * q + 1] = im[q];
  }
  return out;
}

/** One that hands the whole wave over at every call, as js/qmkit.js and the library's WebAssembly do. */
class Handing {
  constructor(library, options) {
    Object.assign(this, { library, options, stepper: library.evolve2d.splitStep(options), loop: null });
  }
  load(psi) {
    this.psi = psi;
    this.taken = new Float64Array(psi.re.length);
  }
  follow(loop, every) {
    const { density } = loop;
    this.loop = { it: this.library.fluid.gas({ ...this.options, density }).loop(loop), every, steps: 0 };
  }
  run(steps) {
    const { loop, options } = this;
    for (let left = steps; left > 0;) {
      const now = loop ? Math.min(left, loop.every - (loop.steps % loop.every)) : left;
      this.psi = this.stepper.step(this.psi, now, this.taken);
      left -= now;
      if (!loop || (loop.steps += now) % loop.every) continue;
      const { re, im } = this.psi;
      const answer = loop.it.look(re.map((a, q) => a * a + im[q] * im[q]));
      this.stepper = this.stepper.potential(options.V.map((v, q) => v + answer[q]));
    }
  }
  async done() {}
  async interleaved() {
    return pack(this.psi);
  }
  async absorbed() {
    return this.taken;
  }
  destroy() {}
}

/** rust/qmkit-stepper: the wave stays in WebAssembly's memory. */
class Keeping {
  constructor(instance, { grid, V, dt, m = 1, hbar = 1, g = 0, mask = null, A = null }) {
    this.x = instance.exports;
    this.grid = grid;
    this.size = grid.size;
    const fields = [V, ...(mask ? [mask] : []), ...(A ?? [])];
    const at = this.x.input(fields.length * grid.size);
    fields.forEach((f, k) => new Float64Array(this.x.memory.buffer, at + 8 * k * grid.size, grid.size).set(f));
    if (this.x.open(grid.nx, grid.ny, grid.nx * grid.dx, grid.ny * grid.dy, dt, m, hbar, g, Number(Boolean(mask)), Number(Boolean(A)))) {
      throw new Error("the stepper refused this grid");
    }
    this.masked = Boolean(mask);
  }
  // The memory can move when it grows, so a view of it is made each time.
  #view(at, kind, length) {
    return new kind(this.x.memory.buffer, at, length);
  }
  load(psi) {
    const wave = this.#view(this.x.wave(), Float64Array, 2 * this.size);
    for (let q = 0; q < this.size; q++) {
      wave[2 * q] = psi.re[q];
      wave[2 * q + 1] = psi.im[q];
    }
    if (this.masked) this.#view(this.x.absorbed(), Float64Array, this.size).fill(0);
  }
  follow({ density, rate, time, most = Infinity, delay = 0 }, every) {
    const { size, grid: { nx, ny, gx, gy } } = this;
    const wave = (j, n, dk) => (j < n / 2 ? j : j - n) * dk;
    const rates = this.#view(this.x.input(size - 1), Float64Array, size - 1);
    for (let q = 1; q < size; q++) rates[q - 1] = rate(Math.hypot(wave(Math.floor(q / ny), nx, gx.dk), wave(q % ny, ny, gy.dk)));
    if (this.x.follow(density, time, most, delay, every)) throw new Error("the stepper refused this loop");
  }
  run(steps) {
    this.x.run(steps);
  }
  async done() {}
  async interleaved() {
    return this.#view(this.x.picture(), Float32Array, 2 * this.size).slice();
  }
  async absorbed() {
    return this.masked ? this.#view(this.x.absorbed(), Float64Array, this.size).slice() : new Float64Array(this.size);
  }
  destroy() {
    this.x = null; // the memory goes with the instance
  }
}

const paintShader = (nx, ny) => /* wgsl */ `
@group(0) @binding(0) var<storage, read> psi: array<vec2f>;
@group(0) @binding(1) var<uniform> peak: vec4f;
@vertex fn corner(@builtin(vertex_index) i: u32) -> @builtin(position) vec4f {
  return vec4f(select(-1., 3., i == 1u), select(-1., 3., i == 2u), 0., 1.);
}
@fragment fn colour(@builtin(position) at: vec4f) -> @location(0) vec4f {
  let i = u32(at.x * ${nx / PAINT}); let j = u32(at.y * ${ny / PAINT});
  let z = psi[i * ${ny}u + j];
  let h = atan2(z.y, z.x);
  return vec4f((0.5 + 0.5 * cos(h + vec3f(0., 2.1, 4.2))) * min(length(z) / peak.x, 1.), 1.);
}`;

/** js/qmkit-webgpu.js, with a picture drawn from its buffer. */
async function onWebGpu(options, device) {
  const s = await splitStep(options, { device });
  if (s.on !== "gpu") throw new Error(s.why);
  const { nx, ny } = options.grid;
  const target = device.createTexture({ size: [PAINT, PAINT], format: "rgba8unorm", usage: GPUTextureUsage.RENDER_ATTACHMENT });
  const top = device.createBuffer({ size: 16, usage: GPUBufferUsage.UNIFORM | GPUBufferUsage.COPY_DST });
  const module = device.createShaderModule({ code: paintShader(nx, ny) });
  const pipeline = device.createRenderPipeline({ layout: "auto", vertex: { module, entryPoint: "corner" }, fragment: { module, entryPoint: "colour", targets: [{ format: "rgba8unorm" }] } });
  const group = device.createBindGroup({ layout: pipeline.getBindGroupLayout(0), entries: [{ binding: 0, resource: { buffer: s.wave } }, { binding: 1, resource: { buffer: top } }] });
  s.draw = async (peak) => {
    device.queue.writeBuffer(top, 0, new Float32Array([peak, 0, 0, 0]));
    const encoder = device.createCommandEncoder();
    const pass = encoder.beginRenderPass({ colorAttachments: [{ view: target.createView(), loadOp: "clear", storeOp: "store" }] });
    pass.setPipeline(pipeline);
    pass.setBindGroup(0, group);
    pass.draw(3);
    pass.end();
    device.queue.submit([encoder.finish()]);
    await s.done();
  };
  const { destroy, follow } = Object.getPrototypeOf(s);
  s.follow = (loop, every) => follow.call(s, qm.fluid.gas({ ...options, density: loop.density }).loop(loop), every);
  s.destroy = () => {
    destroy.call(s);
    target.destroy();
    top.destroy();
  };
  return s;
}

// With the mark that tools/fresh.mjs gave this file, so that no older one comes out of the browser's store.
const over = (path) => async () => {
  const answer = await fetch(new URL(path + new URL(import.meta.url).search, import.meta.url));
  if (!answer.ok) throw new Error("it is not on this copy of the site");
  return answer.arrayBuffer();
};
/** Where the WebAssembly is, made by tools/build_wasm.sh. The tests bring their own way to it. */
const FILES = { library: over("./wasm/qmkit.wasm"), plain: over("./wasm/stepper.wasm"), simd: over("./wasm/stepper-simd.wasm") };

/**
 * All the backends: `{ id, name, on: "CPU" or "GPU", digits: "double" or "single", why, open(options) }`. `why` says what
 * is missing here, and is null for one that can be used. `rust` is the whole library in WebAssembly, or null. `webgpu` and `webgl` are the names of the cards. `gpu` and `canvas` are what
 * to ask for them.
 */
export async function backends({ gpu = globalThis.navigator?.gpu, canvas = globalThis.OffscreenCanvas && new OffscreenCanvas(1, 1), files = FILES } = {}) {
  const has = async (make) => {
    try {
      return { open: await make(), why: null };
    } catch (e) {
      return { open: null, why: e.message };
    }
  };
  const compiled = (file) => async () => {
    if (!globalThis.WebAssembly) throw new Error("there is no WebAssembly here");
    let module;
    const bytes = await file();
    try {
      module = await WebAssembly.compile(bytes);
    } catch {
      throw new Error(file === files.simd ? "this browser's WebAssembly has no SIMD" : "it does not compile here");
    }
    return async (options) => new Keeping(await WebAssembly.instantiate(module, {}), options);
  };
  let rust = null;
  const library = async () => {
    if (!globalThis.WebAssembly) throw new Error("there is no WebAssembly here");
    const wasm = load(await files.library());
    rust = wasm;
    // Its grids are its own. Where their middle is makes no difference to a step.
    return async (options) => {
      const { nx, ny, dx, dy } = options.grid;
      return new Handing(wasm, { ...options, grid: wasm.Grid2D.periodic({ n: [nx, ny], length: [nx * dx, ny * dy] }) });
    };
  };
  let device = null;
  const webgpu = async () => {
    if (!gpu) throw new Error("not in this browser, or no https");
    device = await gpuDevice(gpu).catch((e) => { throw new Error(`WebGPU would not start: ${e.message}`); });
    if (!device) throw new Error("WebGPU finds no graphics card that it can use");
    return (options) => onWebGpu(options, device);
  };
  const { gl, why, name } = context(canvas);
  const webgl = async () => {
    if (!gl) throw new Error(why);
    return async (options) => {
      if (options.g) throw new Error("not written for it");
      return new WebGlSplitStep2D(gl, options, PAINT);
    };
  };
  const info = () => {
    const { vendor, architecture, description, isFallbackAdapter } = device?.adapterInfo ?? {};
    const words = [...new Set([description || vendor, architecture])].filter(Boolean).join(", ") || "does not say its name";
    return { name: device ? words : null, soft: Boolean(isFallbackAdapter) || SOFT.test(words) };
  };
  const list = [
    { id: "js", name: "JavaScript", on: "CPU", digits: "double", why: null, open: async (options) => new Handing(qm, options) },
    { id: "wasm", name: "Rust, library", on: "CPU", digits: "double", ...(await has(library)) },
    { id: "kept", name: "Rust, kept", on: "CPU", digits: "double", ...(await has(compiled(files.plain))) },
    { id: "simd", name: "Rust, kept, SIMD", on: "CPU", digits: "double", ...(await has(compiled(files.simd))) },
    { id: "webgl", name: "WebGL 2", on: "GPU", digits: "single", ...(await has(webgl)) },
    { id: "webgpu", name: "WebGPU", on: "GPU", digits: "single", ...(await has(webgpu)) },
  ];
  return { list, rust, device, webgpu: info(), webgl: { name: gl ? name : null, soft: Boolean(gl) && SOFT.test(name) } };
}
/** Graphics cards that are not there: the work is done by the processor. */
const SOFT = /swiftshader|llvmpipe|softpipe|basic render|software/i;
