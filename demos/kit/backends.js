// What can do a demo's physics: QMKit in JavaScript, QMKit in Rust as WebAssembly, and for a wave on a grid the graphics card. The answers
// are the same to 9 digits or more between the first two, and to about 4 on the card, which works in single precision.

import * as js from "../../js/qmkit.js";
import { bytes, rows as opener, rust, webgpu } from "./where.js";

/** Graphics cards that are not there: the work is done by the processor. */
export const SOFT = /swiftshader|llvmpipe|softpipe|basic render|software/i;

/** evolve2d.splitStep with rust/qmkit-stepper, which works on two numbers at a time. */
class Quick {
  #x;
  constructor(module, { grid, V, dt, m = 1, hbar = 1, g = 0, mask = null, A = null }) {
    const x = (this.#x = new WebAssembly.Instance(module, {}).exports);
    Object.assign(this, { grid, dt, masked: Boolean(mask) });
    const fields = [V, ...(mask ? [mask] : []), ...(A ?? [])];
    const at = x.input(fields.length * grid.size);
    fields.forEach((f, k) => this.#view(at + 8 * k * grid.size, grid.size).set(f));
    if (x.open(grid.nx, grid.ny, grid.nx * grid.dx, grid.ny * grid.dy, dt, m, hbar, g, Number(this.masked), Number(Boolean(A)))) throw new RangeError("the stepper refused this grid");
  }
  // The memory can move when it grows, so a view of it is made each time.
  #view(at, length) {
    return new Float64Array(this.#x.memory.buffer, at, length);
  }
  step(psi, steps = 1, absorbed = null) {
    const { size } = this.grid;
    if (psi.re.length !== size) throw new RangeError(`expected ${size} values, got ${psi.re.length}`);
    const x = this.#x;
    const wave = this.#view(x.wave(), 2 * size);
    for (let q = 0; q < size; q++) {
      wave[2 * q] = psi.re[q];
      wave[2 * q + 1] = psi.im[q];
    }
    if (this.masked) this.#view(x.absorbed(), size).fill(0);
    if (x.run(steps)) throw new RangeError("the stepper could not go on");
    const [after, re, im] = [this.#view(x.wave(), 2 * size), new Float64Array(size), new Float64Array(size)];
    for (let q = 0; q < size; q++) {
      re[q] = after[2 * q];
      im[q] = after[2 * q + 1];
    }
    if (absorbed && this.masked) this.#view(x.absorbed(), size).forEach((v, q) => (absorbed[q] += v));
    return { re, im };
  }
}

/** The library in Rust, out of its files' bytes. Without the second file, or without SIMD, waves in 2D go through the first too. */
export async function rustFrom(library, stepper = null) {
  if (!globalThis.WebAssembly) throw new Error("there is no WebAssembly here");
  const [{ load }, file] = await Promise.all([rust(), library]);
  const qm = load(file);
  const module = await Promise.resolve(stepper).then((file) => file && WebAssembly.compile(file)).catch(() => null);
  return module ? { ...qm, evolve2d: { ...qm.evolve2d, splitStep: (options) => new Quick(module, options) } } : qm;
}
const DIR = "../gpu/wasm/";
/** The passes of js/fluid.js in Rust, for the quantum fluid, and the camera's picture of the photon pairs, whichever steps it takes them for. Null where there is no SIMD. */
const rows = () => Promise.all([opener(), bytes(`${DIR}rows-simd.wasm`)]).then(([{ rowsFrom }, file]) => rowsFrom(file)).catch(() => null);
const openers = {
  js: async () => ({ library: js }),
  async rust() {
    const [library, passes] = await Promise.all([rustFrom(bytes(`${DIR}qmkit.wasm`), bytes(`${DIR}stepper-simd.wasm`).catch(() => null)), rows()]);
    return { library, rows: passes };
  },
  async webgpu() {
    const gpu = globalThis.navigator?.gpu;
    if (!gpu) throw new Error("this browser has no WebGPU, or the page is not on https");
    const { gpuDevice } = await webgpu();
    const device = await gpuDevice(gpu);
    if (!device) throw new Error("WebGPU finds no graphics card that it can use");
    device.lost.then(() => opened.delete("webgpu")); // the next one to ask gets another
    const { vendor, architecture, description, isFallbackAdapter } = device.adapterInfo ?? {};
    return { library: js, device, rows: await rows(), soft: Boolean(isFallbackAdapter) || SOFT.test([vendor, architecture, description].join(" ")) };
  },
};
const opened = new Map();
export const JS = Object.freeze({ id: "js", library: js, device: null, why: null });
/**
 * A backend, ready for work: `{ id, library, device, soft, why }`. One that cannot be had here comes back as JavaScript, with the reason in
 * `why`. `library` is what stands behind `qm` meanwhile, `device` a GPUDevice, and `soft` true for a card that is only the processor.
 */
export function backend(id) {
  if (id === "js") return JS;
  if (!opened.has(id)) {
    opened.set(id, openers[id]().then((it) => ({ id, device: null, why: null, ...it }), (e) => ({ ...JS, why: e.message })));
  }
  return opened.get(id);
}
/** Brings a backend from elsewhere: in Node there is nothing to fetch from. */
export const provide = (id, open) => {
  openers[id] = open;
  opened.delete(id);
};
