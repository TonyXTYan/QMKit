// Cross-language QMKit benchmark: js/qmkit.js or the WebAssembly library.
import { readFileSync, existsSync } from "node:fs";
import { join, dirname } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { execSync } from "node:child_process";
import { cpus, platform, release, arch } from "node:os";
import { performance } from "node:perf_hooks";

const ROOT = join(dirname(fileURLToPath(import.meta.url)), "..", "..");
const track = process.argv[2] ?? "qmkit.js";
const repeats = Number(process.argv[3] ?? 5);
const warmups = Number(process.argv[4] ?? 2);
if (!["qmkit.js", "wasm"].includes(track) || !Number.isInteger(repeats) || repeats < 1 || !Number.isInteger(warmups) || warmups < 1) {
  throw Error("usage: node node.mjs [qmkit.js|wasm] [repeats] [warmups]");
}

let qm;
if (track === "qmkit.js") qm = await import(pathToFileURL(join(ROOT, "js/qmkit.js")));
else {
  const wasmPath = join(ROOT, "rust/target/wasm32-unknown-unknown/release/qmkit_wasm.wasm");
  if (!existsSync(wasmPath)) throw Error("Build the WASM library first; see README.md.");
  const { load } = await import(pathToFileURL(join(ROOT, "rust/qmkit-wasm/js/qmkit_wasm.js")));
  qm = await load(readFileSync(wasmPath));
}

const rows = [];
const median = (values) => {
  const ordered = [...values].sort((a, b) => a - b);
  const mid = ordered.length >> 1;
  return ordered.length % 2 ? ordered[mid] : 0.5 * (ordered[mid - 1] + ordered[mid]);
};
const zeros = (n) => new Float64Array(n);
const line = (n, f) => Float64Array.from({ length: n }, (_, i) => f(i));

function measure(caseName, params, run, check) {
  for (let i = 0; i < warmups; i++) run();
  let out;
  const samples = [];
  for (let i = 0; i < repeats; i++) {
    const start = performance.now();
    out = run();
    samples.push(performance.now() - start);
  }
  const got = check(out);
  const row = {
    case: caseName,
    params,
    samples_ms: samples,
    median_ms: median(samples),
    min_ms: Math.min(...samples),
    max_ms: Math.max(...samples),
    spread_ms: Math.max(...samples) - Math.min(...samples),
    check: got,
  };
  if (![row.median_ms, ...Object.values(got)].every(Number.isFinite)) throw Error(`nonfinite ${caseName}`);
  rows.push(row);
}

function gaussian(x, t, sigma, x0, k) {
  const q = t / (2 * sigma * sigma);
  const mag = Math.hypot(1, q);
  const angle = Math.atan(q);
  const scale = (2 * Math.PI * sigma * sigma) ** -0.25 / Math.sqrt(mag);
  const re = zeros(x.length);
  const im = zeros(x.length);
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
  const re = zeros(a.re.length * b.re.length);
  const im = zeros(re.length);
  for (let i = 0, q = 0; i < a.re.length; i++) {
    for (let j = 0; j < b.re.length; j++, q++) {
      re[q] = a.re[i] * b.re[j] - a.im[i] * b.im[j];
      im[q] = a.re[i] * b.im[j] + a.im[i] * b.re[j];
    }
  }
  return { re, im };
}

function waveCheck(value, exact, weight) {
  let err = 0;
  let norm = 0;
  for (let i = 0; i < value.re.length; i++) {
    err += (value.re[i] - exact.re[i]) ** 2 + (value.im[i] - exact.im[i]) ** 2;
    norm += value.re[i] ** 2 + value.im[i] ** 2;
  }
  return { l2: Math.sqrt(err * weight), norm: norm * weight };
}

for (const n of [64, 128, 256, 512, 1024]) {
  const grid = qm.Grid.periodic({ n, length: 32 });
  const psi0 = gaussian(grid.x, 0, 0.6, -4, 5);
  const exact = gaussian(grid.x, 1, 0.6, -4, 5);
  const V = zeros(n);
  measure("free1d", { n, dt: 0.01, steps: 100 }, () => qm.evolve1d.splitStep({ grid, V, dt: 0.01 }).step(psi0, 100), (value) => waveCheck(value, exact, grid.dx));
}

{
  const grid = qm.Grid.periodic({ n: 512, length: 20 });
  const V = Float64Array.from(grid.x, (x) => 0.5 * x * x);
  const re = Float64Array.from(grid.x, (x) => Math.PI ** -0.25 * Math.exp((-x * x) / 2));
  const psi0 = { re, im: zeros(512) };
  const exact = { re: re.map((v) => v * Math.cos(1)), im: re.map((v) => -v * Math.sin(1)) };
  for (const steps of [10, 20, 40, 80, 160]) {
    const dt = 2 / steps;
    measure("harmonic1d_time", { n: 512, dt, steps }, () => qm.evolve1d.splitStep({ grid, V, dt }).step(psi0, steps), (value) => waveCheck(value, exact, grid.dx));
  }
}

for (const n of [32, 64, 128, 256]) {
  const grid = qm.Grid2D.periodic({ n: [n, n], length: [24, 24] });
  const V = zeros(n * n);
  const psi0 = product(gaussian(grid.x, 0, 0.7, -3, 2), gaussian(grid.y, 0, 0.8, 1, -1));
  const exact = product(gaussian(grid.x, 1, 0.7, -3, 2), gaussian(grid.y, 1, 0.8, 1, -1));
  measure("free2d", { n, dt: 0.025, steps: 40 }, () => qm.evolve2d.splitStep({ grid, V, dt: 0.025 }).step(psi0, 40), (value) => waveCheck(value, exact, grid.dA));
}

for (const n of [63, 127, 255, 511, 1023]) {
  const grid = qm.Grid.dirichlet({ n, xMin: 0, xMax: 1 });
  const V = zeros(n);
  const continuum = [1, 2, 3].map((k) => (Math.PI * k) ** 2 / 2);
  measure("eigen1d_box", { n, count: 3 }, () => qm.solve1d.eigen({ grid, V, count: 3 }), (out) => ({
    energy0: out.energies[0],
    rel: Math.max(...[...out.energies].map((v, i) => Math.abs(v / continuum[i] - 1))),
  }));
}

for (const n of [12, 24, 48, 72]) {
  const grid = qm.Grid2D.periodic({ n: [n, n], length: [3, 2] });
  const V = zeros(n * n);
  const levels = Array.from({ length: n - 1 }, (_, i) => i + 1);
  const continuum = levels.flatMap((i) => levels.map((j) => ((Math.PI * i) / 3) ** 2 / 2 + ((Math.PI * j) / 2) ** 2 / 2)).sort((a, b) => a - b).slice(0, 6);
  measure("eigen2d_box", { n, count: 6 }, () => qm.solve2d.eigen({ grid, V, count: 6 }), (out) => ({
    energy0: out.energies[0],
    rel: Math.max(...[...out.energies].map((v, i) => Math.abs(v / continuum[i] - 1))),
  }));
}

{
  const a = 1.3;
  const energies = Array.from({ length: 20 }, () => [0.2, 0.8, 1, 1 + 1e-10, 1.2, 4]).flat();
  const expected = energies.map((E) => {
    const z = E - 1;
    if (z === 0) return 1 / (1 + (a * a) / 2);
    const w = Math.sqrt(2 * Math.abs(z)) * a;
    const v = z < 0 ? Math.sinh(w) : Math.sin(w);
    return 1 / (1 + (v * v) / (4 * E * Math.abs(z)));
  });
  measure("rectangular_barrier", { energies: energies.length, height: 1, width: a }, () => {
    const barrier = qm.scatter.piecewise({ edges: [0, a], V: [0, 1, 0] });
    return energies.map((E) => barrier.solve(E));
  }, (out) => ({
    T: out[5].T,
    max_abs: Math.max(...out.map((shot, i) => Math.abs(shot.T - expected[i]))),
    flux: Math.max(...out.map((shot) => Math.abs(shot.T + shot.R - 1))),
  }));
}

const P_REF = 0.88335341101115;
for (const step of [0.1, 0.05, 0.025, 0.0125, 0.00625]) {
  measure("bragg_square", { order: 1, rabi: 4, width: 0.8, offset: 0.13, step }, () => qm.bragg.pulse({ order: 1, rabi: 4, width: 0.8, shape: "square", step }).amplitudes(0.13), (out) => {
    const i = Array.from(out.orders).indexOf(1);
    const transfer = out.re[i] ** 2 + out.im[i] ** 2;
    return { transfer, abs_err: Math.abs(transfer - P_REF) };
  });
}

function vorticesFor(n) {
  const side = 0.89 * n;
  const place = (i, by) => (((i * by) % 1) - 0.5) * 0.9 * side;
  return Array.from({ length: 48 }, (_, i) => ({
    x: place(i + 0.5, 0.7548776662466927),
    y: place(i + 0.5, 0.5698402909980532),
    sign: i % 2 ? 1 : -1,
  }));
}

function fluidStart(n) {
  const grid = qm.Grid2D.periodic({ n: [n, n], length: [n, n] });
  const gas = qm.fluid.gas({ grid });
  const side = 0.89 * n;
  const V = qm.fluid.box({ grid, side, height: 5 });
  const still = gas.settle({ re: V.map((v) => Math.sqrt(Math.max(1 - v, 0))), im: zeros(grid.size) }, { V, time: 4 });
  const psi = gas.settle(gas.imprint(still, { vortices: vorticesFor(n), side }), { V, time: 2 });
  return { grid, gas, V, psi };
}

for (const [n, steps] of [[128, 80], [256, 80]]) {
  const { grid, gas, V, psi } = fluidStart(n);
  measure("fluid_evolve", { n, dt: 0.25, steps }, () => qm.evolve2d.splitStep({ grid, V, dt: 0.25, g: 1 }).step(psi, steps), (value) => {
    let norm = 0;
    for (let q = 0; q < value.re.length; q++) norm += value.re[q] ** 2 + value.im[q] ** 2;
    return { energy: gas.energy(value, { V }), vortices: gas.vortices(value).length, norm: norm * grid.dA };
  });
  const evolved = qm.evolve2d.splitStep({ grid, V, dt: 0.25, g: 1 }).step(psi, steps);
  measure("fluid_spectra", { n }, () => gas.spectra(evolved), (out) => ({
    sound: out.sound.reduce((a, b) => a + b, 0),
    vortical: out.vortical.reduce((a, b) => a + b, 0),
    rings: out.k.length,
  }));
}

let revision = null;
try {
  revision = execSync("git rev-parse HEAD", { cwd: ROOT, stdio: ["ignore", "pipe", "ignore"] }).toString().trim();
} catch {}

console.log(JSON.stringify({
  schema: 2,
  track,
  source_revision: revision,
  runtime: process.version,
  platform: [platform(), release(), arch()].join(" "),
  cpu: cpus()[0]?.model ?? null,
  warmups,
  repeats,
  rows,
}, null, 2));
