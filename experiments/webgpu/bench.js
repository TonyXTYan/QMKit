// What the timing page measures: one step of a 2D wave on js/qmkit.js and on the GPU, and one whole run of the double slit on both.
// No DOM here, so it also runs in Node.

import * as qm from "../../js/qmkit.js";
import { DoubleSlit } from "../../demos/sim.js";
import { GpuSplitStep2D } from "./stepper.js";

export const PER_FRAME = 2; // steps between two pictures: the double slit demo makes about 100 a second
const now = () => performance.now();
const middle = (a) => a.toSorted((p, q) => p - q)[a.length >> 1];
/** Lets the page draw. */
export const breathe = () => new Promise((r) => setTimeout(r, 0));

/** A packet moving in a bowl with a bump in it, on n × n points. */
function scene(n) {
  const grid = qm.Grid2D.periodic({ n, length: 40 });
  const V = new Float64Array(grid.size);
  for (let i = 0, q = 0; i < n; i++) for (let j = 0; j < n; j++, q++) V[q] = 0.05 * (grid.x[i] ** 2 + grid.y[j] ** 2) + 4 * Math.exp(-((grid.x[i] - 3) ** 2) - grid.y[j] ** 2);
  const at = (x0, k0, x) => qm.packets.freeGaussian({ sigma0: 1.5, x0, k0 }).psi(x);
  const psi = grid.normalize(grid.product(at(-6, 2, grid.x), at(1, 1, grid.y)));
  return { grid, V, dt: 0.001, psi };
}

/** Milliseconds a step takes: the middle of three goes, each long enough (`go` ms) for a browser's coarse clock. */
async function perStep(run, go) {
  await run(1); // the first is slower: code is compiled and memory is touched
  let steps = 1;
  let ms = await run(steps);
  while (ms < go && steps < 50000) {
    steps = Math.min(50000, Math.ceil(steps * Math.min(8, Math.max(1.5, (1.2 * go) / Math.max(ms, 0.1)))));
    ms = await run(steps);
    await breathe();
  }
  const goes = [ms / steps];
  // A step that takes seconds is not worth three goes.
  for (let i = 0; i < 2 && ms < 4 * go; i++) goes.push((await run(steps)) / steps);
  return middle(goes);
}

/** Times an n × n grid. Milliseconds: a step in JavaScript, a step on the GPU, and a frame of PER_FRAME steps with ψ read back. */
export async function timeGrid(device, n, { go = 250 } = {}) {
  const { grid, V, dt, psi } = scene(n);
  const stepper = qm.evolve2d.splitStep({ grid, V, dt });
  let wave = psi;
  const js = await perStep(async (steps) => {
    await breathe();
    const t = now();
    wave = stepper.step(wave, steps);
    return now() - t;
  }, go);
  const gpuStepper = await new GpuSplitStep2D(device, { grid, V, dt }).ready;
  try {
    gpuStepper.load(psi);
    const gpu = await perStep(async (steps) => {
      const t = now();
      gpuStepper.run(steps);
      await device.queue.onSubmittedWorkDone();
      return now() - t;
    }, go);
    const frame = await perStep(async (frames) => {
      const t = now();
      for (let f = 0; f < frames; f++) {
        gpuStepper.run(PER_FRAME);
        await gpuStepper.interleaved();
      }
      return now() - t;
    }, go);
    return { n, js, gpu, frame };
  } finally {
    gpuStepper.destroy();
  }
}

/** The double slit as the demo has it, ready for either way. */
export function slits() {
  const s = new DoubleSlit();
  const { grid, V, dt, start, peak } = s;
  const mask = s.stepper._loss.map((v) => Math.sqrt(1 - v));
  return { grid, V, dt, mask, psi: start, peak, steps: Math.ceil(s.tEnd / dt) };
}

/** One whole run of the double slit both ways, and how far apart they end. `told` hears the share that is done. */
export async function compare(device, told = () => {}) {
  const { grid, V, dt, mask, psi, steps } = slits();
  const taken = new Float64Array(grid.size);
  const gpuTaken = new Float64Array(grid.size);
  const stepper = qm.evolve2d.splitStep({ grid, V, dt, mask });
  let wave = psi;
  for (let done = 0; done < steps;) {
    const k = Math.min(20, steps - done);
    wave = stepper.step(wave, k, taken);
    told((done += k) / steps);
    await breathe();
  }
  const g = await new GpuSplitStep2D(device, { grid, V, dt, mask }).ready;
  const onGpu = await g.step(psi, steps, gpuTaken);
  g.destroy();
  let [far, top, click, most] = [0, 0, 0, 0];
  for (let q = 0; q < grid.size; q++) {
    far = Math.max(far, Math.hypot(wave.re[q] - onGpu.re[q], wave.im[q] - onGpu.im[q]));
    top = Math.max(top, Math.hypot(wave.re[q], wave.im[q]));
    click = Math.max(click, Math.abs(taken[q] - gpuTaken[q]));
    most = Math.max(most, taken[q]);
  }
  const all = (p, a) => grid.norm(p) ** 2 + grid.integrate(a) - 1;
  return { steps, wave: far / top, clicks: click / most, kept: { js: all(wave, taken), gpu: all(onGpu, gpuTaken) } };
}
