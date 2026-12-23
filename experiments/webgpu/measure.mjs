// How close the WebGPU stepper keeps to js/qmkit.js, over runs as long as the demos make.
//     node experiments/webgpu/measure.mjs [slits|wall|closed|step]     with the npm package `webgpu` (Dawn, Chrome's WebGPU) installed
// With no GPU, Dawn can run on Mesa's software Vulkan driver. The arithmetic is the same there, and the times mean nothing.

import * as qm from "../../js/qmkit.js";
import { DoubleSlit, Tunnelling } from "../../demos/sim.js";
import { GpuSplitStep2D, gpuDevice } from "./stepper.js";

const { create, globals } = await import(process.env.WEBGPU_MODULE ?? "webgpu");
Object.assign(globalThis, globals);
globalThis.gpu = create([]); // Dawn's bindings crash if this is ever collected
const { adapter, device } = await gpuDevice(globalThis.gpu);
console.log(`adapter: ${adapter.info.description || adapter.info.device}`);

const e = (v) => v.toExponential(1);
/** The largest and the root-mean-square difference of two waves, in units of the largest |ψ| there is. */
export function apart(a, b) {
  let [most, top, sum] = [0, 0, 0];
  for (let q = 0; q < a.re.length; q++) {
    const d = (a.re[q] - b.re[q]) ** 2 + (a.im[q] - b.im[q]) ** 2;
    most = Math.max(most, d);
    sum += d;
    top = Math.max(top, a.re[q] ** 2 + a.im[q] ** 2);
  }
  return { most: Math.sqrt(most / top), rms: Math.sqrt(sum / a.re.length / top) };
}
const total = (grid, psi, taken) => grid.norm(psi) ** 2 + (taken ? grid.integrate(taken) : 0);

/** A demo from its start to its end, both ways. */
async function demo(name, make) {
  const scene = make();
  const { grid, V, dt } = scene;
  const mask = scene.stepper._loss.map((v) => Math.sqrt(1 - v));
  const steps = Math.ceil(scene.tEnd / dt);
  const start = scene.start;
  scene.advance(steps);
  console.log(`${name}: ${grid.nx}×${grid.ny}, ${steps} steps`);
  for (const refined of [false, true]) {
    const taken = new Float64Array(grid.size);
    const psi = await (await new GpuSplitStep2D(device, { grid, V, dt, mask, refined }).ready).step(start, steps, taken);
    const d = apart(scene.psi, psi);
    let click = 0;
    let top = 0;
    scene.absorbed.forEach((v, q) => { click = Math.max(click, Math.abs(v - taken[q])); top = Math.max(top, v); });
    console.log(`  ${refined ? "phases in two parts" : "phases as one float"}: ψ off by at most ${e(d.most)}, clicks by ${e(click / top)}; all probability − 1 = ${e(total(grid, psi, taken) - 1)}`);
  }
  console.log(`  double precision: all probability − 1 = ${e(total(grid, scene.psi, scene.absorbed) - 1)}`);
  // What the time step itself costs, for scale: the same run at half the step.
  const fine = qm.evolve2d.splitStep({ grid, V, dt: dt / 2, mask: mask.map(Math.sqrt) }).step(start, 2 * steps);
  console.log(`  halving dt moves ψ by ${e(apart(scene.psi, fine).most)}`);
}

/** A closed box, no mask: how the norm drifts. */
async function closed(n, most) {
  const grid = qm.Grid2D.periodic({ n, length: 40 });
  const V = new Float64Array(grid.size);
  for (let i = 0, q = 0; i < n; i++) for (let j = 0; j < n; j++, q++) V[q] = 0.05 * (grid.x[i] ** 2 + grid.y[j] ** 2) + 4 * Math.exp(-((grid.x[i] - 3) ** 2) - grid.y[j] ** 2);
  const at = (x0, k0) => qm.packets.freeGaussian({ sigma0: 1.5, x0, k0 });
  const psi = grid.normalize(grid.product(at(-6, 2).psi(grid.x), at(1, 1).psi(grid.y)));
  const o = { grid, V, dt: 0.01 };
  const js = qm.evolve2d.splitStep(o);
  const runs = [false, true].map((refined) => new GpuSplitStep2D(device, { ...o, refined }));
  runs.forEach((r) => r.load(psi));
  let exact = psi;
  let done = 0;
  console.log(`closed box, ${n}×${n}, dt = 0.01: norm² − 1, and the largest error of ψ, with phases as one float, and in two parts`);
  for (const to of [100, 300, 1000, 3000, 10000].filter((v) => v <= most)) {
    exact = js.step(exact, to - done);
    const row = [];
    for (const r of runs) {
      r.run(to - done);
      const data = await r.interleaved();
      const now = { re: Float64Array.from({ length: grid.size }, (_, q) => data[2 * q]), im: Float64Array.from({ length: grid.size }, (_, q) => data[2 * q + 1]) };
      row.push(`${e(grid.norm(now) ** 2 - 1)}, ${e(apart(exact, now).most)}`);
    }
    done = to;
    console.log(`  ${String(to).padStart(5)} steps: ${row.join("  |  ")}  (double: ${e(grid.norm(exact) ** 2 - 1)})`);
  }
}

const which = process.argv[2] ?? "all";
if (which === "all" || which === "slits") await demo("double slit", () => new DoubleSlit());
if (which === "all" || which === "wall") await demo("tunnelling", () => new Tunnelling());
if (which === "all" || which === "closed") await closed(256, 3000);
if (which === "all" || which === "long") await closed(128, 10000);
if (which === "large") await closed(1024, 300);
process.exit(0);
