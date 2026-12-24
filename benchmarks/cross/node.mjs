// Runner of tools/bench.py for js/qmkit.js, the WebAssembly library and WebGPU:  node.mjs js|wasm|webgpu cases.txt repeats warmups min_ms
import { readFileSync } from "node:fs";

const at = (path) => new URL(`../../${path}`, import.meta.url);
const [track, path, ...numbers] = process.argv.slice(2);
const [repeats, warmups, minMs] = numbers.map(Number);

const js = await import(at("js/qmkit.js"));
let qm = js;
let card = null; // for webgpu: a stepper on the graphics card, which is made once and keeps its wave there
if (track === "wasm") {
  const { load } = await import(at("rust/qmkit-wasm/js/qmkit_wasm.js"));
  qm = await load(readFileSync(at("rust/target/wasm32-unknown-unknown/release/qmkit_wasm.wasm")));
}
if (track === "webgpu") {
  const { create, globals } = await import(process.env.WEBGPU_MODULE ?? "webgpu");
  Object.assign(globalThis, globals);
  const gpu = (globalThis.gpu = create([])); // Dawn's bindings crash if this is ever collected
  const { gpuDevice, splitStep } = await import(at("js/qmkit-webgpu.js"));
  const device = await gpuDevice(gpu);
  card = async (options) => {
    const stepper = await splitStep(options, { device });
    if (stepper.on !== "gpu") throw Error(`WebGPU did not take the wave: ${stepper.why}`);
    return stepper;
  };
}

async function measure(run) {
  let out;
  // A call that gives no promise is not waited for, which would cost time of its own.
  const batch = async (calls) => {
    const start = performance.now();
    for (let i = 0; i < calls; i++) {
      out = run();
      if (out instanceof Promise) out = await out;
    }
    return (performance.now() - start) / calls;
  };
  await batch(1);
  let calls = 1;
  for (let i = 0; i <= warmups; i++) calls = Math.max(1, Math.ceil(minMs / Math.max(await batch(calls), 1e-6))); // each a better guess of how many last minMs
  const samples = [];
  for (let i = 0; i < repeats; i++) samples.push(await batch(calls));
  return { calls, samples_ms: samples, out };
}

const sum = (a) => a.reduce((p, q) => p + q, 0);
const norm2 = ({ re, im }) => re.reduce((all, v, q) => all + v * v + im[q] * im[q], 0);
const packet = (x, t, sigma0, x0, k0) => js.packets.freeGaussian({ sigma0, x0, k0 }).psi(x, t);
const waveCheck = (exact, cell) => (psi) => ({ l2: Math.sqrt(psi.re.reduce((all, v, q) => all + (v - exact.re[q]) ** 2 + (psi.im[q] - exact.im[q]) ** 2, 0) * cell), norm: norm2(psi) * cell });
const levelCheck = (continuum) => ({ energies }) => ({ energy0: energies[0], rel: Math.max(...Array.from(energies, (v, i) => Math.abs(v / continuum[i] - 1))) });
const range = (n) => Array.from({ length: n }, (_, i) => i + 1);

const starts = new Map();
function fluidStart(n) {
  if (!starts.has(n)) {
    const grid = js.Grid2D.periodic({ n, length: n });
    const gas = js.fluid.gas({ grid });
    const side = 0.89 * n;
    const V = js.fluid.box({ grid, side, height: 5 });
    const place = (i, by) => ((((i + 0.5) * by) % 1) - 0.5) * 0.9 * side;
    const vortices = Array.from({ length: 48 }, (_, i) => ({ x: place(i, 0.7548776662466927), y: place(i, 0.5698402909980532), sign: i % 2 ? 1 : -1 }));
    const still = gas.settle(V.map((v) => Math.sqrt(Math.max(1 - v, 0))), { V, time: 4 });
    starts.set(n, { side, gas, V, psi: gas.settle(gas.imprint(still, { vortices, side }), { V, time: 2 }) });
  }
  return { ...starts.get(n), grid: qm.Grid2D.periodic({ n, length: n }) };
}
const fluidCheck = ({ gas, V, grid }) => (psi) => ({ energy: gas.energy(psi, { V }), norm: norm2(psi) * grid.dA });

/** Each gives what is timed and what is said of its answer. */
const CASES = {
  free1d({ n, dt, steps }) {
    const grid = qm.Grid.periodic({ n, length: 32 });
    const [V, psi0] = [new Float64Array(n), packet(grid.x, 0, 0.6, -4, 5)];
    return [() => qm.evolve1d.splitStep({ grid, V, dt }).step(psi0, steps), waveCheck(packet(grid.x, dt * steps, 0.6, -4, 5), grid.dx)];
  },
  harmonic1d({ n, dt, steps }) {
    const grid = qm.Grid.periodic({ n, length: 20 });
    const V = grid.x.map((x) => (x * x) / 2);
    const re = grid.x.map((x) => Math.PI ** -0.25 * Math.exp((-x * x) / 2));
    const psi0 = { re, im: new Float64Array(n) };
    const turn = (dt * steps) / 2;
    return [() => qm.evolve1d.splitStep({ grid, V, dt }).step(psi0, steps), waveCheck({ re: re.map((v) => v * Math.cos(turn)), im: re.map((v) => -v * Math.sin(turn)) }, grid.dx)];
  },
  free2d({ n, dt, steps }) {
    const grid = qm.Grid2D.periodic({ n, length: 24 });
    const V = new Float64Array(n * n);
    const wave = (t) => js.Grid2D.periodic({ n, length: 24 }).product(packet(grid.x, t, 0.7, -3, 2), packet(grid.y, t, 0.8, 1, -1));
    const psi0 = wave(0);
    return [() => qm.evolve2d.splitStep({ grid, V, dt }).step(psi0, steps), waveCheck(wave(dt * steps), grid.dA)];
  },
  eigen1d({ n, count }) {
    const [grid, V] = [qm.Grid.dirichlet({ n, xMin: 0, xMax: 1 }), new Float64Array(n)];
    return [() => qm.solve1d.eigen({ grid, V, count }), levelCheck(range(count).map((j) => (Math.PI * j) ** 2 / 2))];
  },
  eigen2d({ n, count }) {
    const [grid, V] = [qm.Grid2D.periodic({ n, length: [3, 2] }), new Float64Array(n * n)];
    const all = range(n - 1).flatMap((i) => range(n - 1).map((j) => ((Math.PI * i) / 3) ** 2 / 2 + ((Math.PI * j) / 2) ** 2 / 2));
    return [() => qm.solve2d.eigen({ grid, V, count }), levelCheck(all.sort((a, b) => a - b))];
  },
  barrier({ energies, width }) {
    const each = Array.from({ length: energies }, (_, i) => [0.2, 0.8, 1, 1 + 1e-10, 1.2, 4][i % 6]);
    const right = (e) => {
      if (e === 1) return 1 / (1 + width ** 2 / 2);
      const w = Math.sqrt(2 * Math.abs(e - 1)) * width;
      return 1 / (1 + (e < 1 ? Math.sinh(w) : Math.sin(w)) ** 2 / (4 * e * Math.abs(e - 1)));
    };
    return [() => {
      const thing = qm.scatter.piecewise({ edges: [0, width], V: [0, 1, 0] });
      return each.map((e) => thing.solve(e));
    }, (out) => ({ T: out.at(-1).T, max_abs: Math.max(...out.map((s, i) => Math.abs(s.T - right(each[i])))), flux: Math.max(...out.map((s) => Math.abs(s.T + s.R - 1))) })];
  },
  bragg: ({ order, rabi, width, offset, step }) => [() => qm.bragg.pulse({ order, rabi, width, shape: "square", step }).amplitudes(offset), ({ orders, re, im }) => {
    const i = Array.from(orders).indexOf(order);
    return { transfer: re[i] ** 2 + im[i] ** 2 };
  }],
  fluid({ n, dt, steps }) {
    const start = fluidStart(n);
    const { grid, V, psi } = start;
    return [() => qm.evolve2d.splitStep({ grid, V, dt, g: 1 }).step(psi, steps), fluidCheck(start)];
  },
  spectra({ n, dt, steps }) {
    const { V, psi } = fluidStart(n);
    const gas = qm.fluid.gas({ grid: qm.Grid2D.periodic({ n, length: n }) });
    const later = js.evolve2d.splitStep({ grid: js.Grid2D.periodic({ n, length: n }), V, dt, g: 1 }).step(psi, steps);
    return [() => gas.spectra(later), (out) => ({ sound: sum(out.sound), vortical: sum(out.vortical), rings: out.k.length })];
  },
};
const ON_CARD = {
  async free2d(settings) {
    const [, check] = CASES.free2d(settings);
    const grid = js.Grid2D.periodic({ n: settings.n, length: 24 });
    const psi0 = grid.product(packet(grid.x, 0, 0.7, -3, 2), packet(grid.y, 0, 0.8, 1, -1));
    const s = await card({ grid, V: new Float64Array(grid.size), dt: settings.dt });
    return [() => s.step(psi0, settings.steps), check, () => s.destroy()];
  },
  async fluid({ n, dt, steps }) {
    const start = fluidStart(n);
    const s = await card({ grid: start.grid, V: start.V, dt, g: 1 });
    return [() => s.step(start.psi, steps), fluidCheck(start), () => s.destroy()];
  },
};
if (track === "js") {
  // Only the demo of quantum scars has these, not the library.
  const { gauss, levels } = await import(at("demos/parts/billiard.js"));
  const [RADIUS, HALF] = [3, 3];
  const cap = (x0) => (n) => gauss(n).map(([s, w]) => {
    const [a, b] = [Math.cos((s * Math.PI) / 2), Math.sin((s * Math.PI) / 2)];
    return [x0 + RADIUS * a, RADIUS * b, a, b, (w * RADIUS * Math.PI) / 2];
  });
  const BOXES = {
    stadium: { reach: HALF + RADIUS, area: 4 * HALF * RADIUS + Math.PI * RADIUS ** 2, wall: (n) => [...gauss(n).map(([s, w]) => [HALF * s, RADIUS, 0, 1, HALF * w]), ...cap(HALF)(n)] },
    circle: { reach: RADIUS, area: Math.PI * RADIUS ** 2, wall: cap(0) },
  };
  CASES.scars = ({ box, count }) => [() => levels(BOXES[box], count), (out) => ({ states: out.length, first: out[0].k, last: out.at(-1).k })];
}

const rows = [];
for (const [line, text] of readFileSync(path, "utf8").trimEnd().split("\n").entries()) {
  const [name, ...settings] = text.trim().split(/\s+/);
  const open = (track === "webgpu" ? ON_CARD : CASES)[name];
  if (!open) continue;
  const [run, check, close] = await open(Object.fromEntries(settings.map((s) => s.split("=")).map(([k, v]) => [k, Number.isNaN(Number(v)) ? v : Number(v)])));
  const { out, ...timed } = await measure(run);
  rows.push({ line, ...timed, check: check(out) });
  close?.();
}
console.log(JSON.stringify({ runtime: `Node ${process.versions.node}`, rows }));
if (track === "webgpu") process.exit(0); // Dawn would keep the process open
