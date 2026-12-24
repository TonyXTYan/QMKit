// Time 2D split-step on JavaScript, WebAssembly and, where it exists, WebGPU.
import { readFileSync, existsSync } from "node:fs";
import { join, dirname } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { performance } from "node:perf_hooks";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..", "..");
const repeats = Number(process.argv[2] ?? 5);
const warmups = Number(process.argv[3] ?? 2);
const qm = await import(pathToFileURL(join(ROOT, "js/qmkit.js")));
const webgpu = await import(pathToFileURL(join(ROOT, "js/qmkit-webgpu.js")));

const median = (values) => {
  const ordered = [...values].sort((a, b) => a - b);
  const mid = ordered.length >> 1;
  return ordered.length % 2 ? ordered[mid] : 0.5 * (ordered[mid - 1] + ordered[mid]);
};

function gaussian(x, t, sigma, x0, k) {
  const q = t / (2 * sigma * sigma);
  const mag = Math.hypot(1, q);
  const angle = Math.atan(q);
  const scale = (2 * Math.PI * sigma * sigma) ** -0.25 / Math.sqrt(mag);
  const re = new Float64Array(x.length);
  const im = new Float64Array(x.length);
  for (let i = 0; i < x.length; i++) {
    const z = (x[i] - x0 - k * t) ** 2 / (4 * sigma * sigma);
    const r = scale * Math.exp(-z / (1 + q * q));
    const ph = (z * q) / (1 + q * q) - angle / 2 + k * (x[i] - x0 - (k * t) / 2);
    re[i] = r * Math.cos(ph);
    im[i] = r * Math.sin(ph);
  }
  return { re, im };
}

function product(a, b) {
  const re = new Float64Array(a.re.length * b.re.length);
  const im = new Float64Array(re.length);
  for (let i = 0, q = 0; i < a.re.length; i++) {
    for (let j = 0; j < b.re.length; j++, q++) {
      re[q] = a.re[i] * b.re[j] - a.im[i] * b.im[j];
      im[q] = a.re[i] * b.im[j] + a.im[i] * b.re[j];
    }
  }
  return { re, im };
}

function apart(a, b) {
  let far = 0;
  let top = 0;
  for (let q = 0; q < a.re.length; q++) {
    far = Math.max(far, Math.hypot(a.re[q] - b.re[q], a.im[q] - b.im[q]));
    top = Math.max(top, Math.hypot(a.re[q], a.im[q]));
  }
  return far / top;
}

async function time(run) {
  for (let i = 0; i < warmups; i++) await run();
  const samples = [];
  let out;
  for (let i = 0; i < repeats; i++) {
    const start = performance.now();
    out = await run();
    samples.push(performance.now() - start);
  }
  return { samples_ms: samples, median_ms: median(samples), min_ms: Math.min(...samples), max_ms: Math.max(...samples), spread_ms: Math.max(...samples) - Math.min(...samples), out };
}

let gpu = null;
let gpuWhy = "Node has no WebGPU here";
try {
  const modulePath = process.env.WEBGPU_MODULE ?? "webgpu";
  const { create, globals } = await import(modulePath);
  Object.assign(globalThis, globals);
  globalThis.gpu = gpu = create([]);
  if (!(await gpu.requestAdapter())) throw new Error("there is no graphics card, not even a software one");
  gpuWhy = null;
} catch (why) {
  gpu = null;
  gpuWhy = why.message ?? String(why);
}

let wasm = null;
const wasmPath = join(ROOT, "rust/target/wasm32-unknown-unknown/release/qmkit_wasm.wasm");
if (existsSync(wasmPath)) {
  const { load } = await import(pathToFileURL(join(ROOT, "rust/qmkit-wasm/js/qmkit_wasm.js")));
  wasm = await load(readFileSync(wasmPath));
}

const rows = [];
const notes = { webgpu: gpuWhy, wasm: wasm ? null : "qmkit_wasm.wasm is not built" };

for (const n of [128, 256, 512, 1024]) {
  const grid = qm.Grid2D.periodic({ n: [n, n], length: [24, 24] });
  const V = new Float64Array(n * n);
  const psi0 = product(gaussian(grid.x, 0, 0.7, -3, 2), gaussian(grid.y, 0, 0.8, 1, -1));
  const steps = 40;
  const jsOut = qm.evolve2d.splitStep({ grid, V, dt: 0.025 }).step(psi0, steps);

  const js = await time(() => qm.evolve2d.splitStep({ grid, V, dt: 0.025 }).step(psi0, steps));
  rows.push({ case: "gpu_free2d", track: "qmkit.js", params: { n, steps }, ...js, out: undefined, check: { apart: 0 } });

  if (wasm) {
    const wgrid = wasm.Grid2D.periodic({ n: [n, n], length: [24, 24] });
    const timed = await time(() => wasm.evolve2d.splitStep({ grid: wgrid, V, dt: 0.025 }).step(psi0, steps));
    rows.push({ case: "gpu_free2d", track: "wasm", params: { n, steps }, ...timed, out: undefined, check: { apart: apart(timed.out, jsOut) } });
  }

  if (gpu) {
    const device = await webgpu.gpuDevice(gpu);
    const stepper = await webgpu.splitStep({ grid, V, dt: 0.025 }, { device });
    const timed = await time(() => stepper.step(psi0, steps));
    const wave = await timed.out;
    rows.push({
      case: "gpu_free2d",
      track: stepper.on === "gpu" ? "webgpu" : "webgpu-fallback",
      params: { n, steps },
      samples_ms: timed.samples_ms,
      median_ms: timed.median_ms,
      min_ms: timed.min_ms,
      max_ms: timed.max_ms,
      spread_ms: timed.spread_ms,
      check: { apart: apart(wave, jsOut), on: stepper.on, why: stepper.why ?? null },
    });
    stepper.destroy?.();
  }
}

console.log(JSON.stringify({ schema: 2, track: "gpu", warmups, repeats, notes, rows }, null, 2));
