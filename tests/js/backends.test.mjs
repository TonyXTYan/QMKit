// The demos on each backend: the numbers have to come out the same whatever works them out, and "auto" has to end somewhere sensible. Rust
// runs where tools/build_wasm.sh demos/gpu/wasm has made it, and WebGPU where the npm package `webgpu` is there, as for webgpu.test.mjs.
// QMKIT_STRICT=1 makes missing WebAssembly a failure, and WEBGPU_MODULE missing WebGPU.
//
//     tools/build_wasm.sh demos/gpu/wasm && node tests/js/backends.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { Fluid, ROWS } from "../../js/fluid.js";
import { rowsFrom } from "../../js/fluid-rust.js";
import * as qm from "../../js/qmkit.js";
import { gpuDevice, splitStep } from "../../js/qmkit-webgpu.js";
import { demos, find } from "../../demos/all.js";
import { JS, backend, provide, rustFrom } from "../../demos/kit/backends.js";
import { defaults } from "../../demos/kit/define.js";
import { qm as behind, within } from "../../demos/kit/qm.js";
import { Run, engine } from "../../demos/kit/run.js";
import { imageOf, moved } from "../../demos/parts/qubit-noise.js";
import { SOURCES, aimOf, cameraJob, cutOf, windowOf } from "../../demos/parts/spdc.js";
import { expose, exposeInRust, exposeOnCard } from "../../demos/parts/spdc-camera.js";

const file = (name) => new URL(`../../demos/gpu/wasm/${name}.wasm`, import.meta.url);
const built = ["qmkit", "stepper-simd", "rows-simd"].every((name) => existsSync(file(name)));
if (process.env.QMKIT_STRICT && !built) throw new Error("no WebAssembly: run tools/build_wasm.sh demos/gpu/wasm");
const noRust = built ? false : "there is no WebAssembly here";
const rows = built ? await rowsFrom(readFileSync(file("rows-simd"))) : null;
const openRust = async () => ({ library: await rustFrom(readFileSync(file("qmkit")), readFileSync(file("stepper-simd"))), rows });
const without = async () => { throw new Error("it is not on this copy of the site"); };
provide("rust", built ? openRust : without);

let device = null;
try {
  const { create, globals } = await import(process.env.WEBGPU_MODULE ?? "webgpu");
  Object.assign(globalThis, globals);
  globalThis.gpu = create([]); // Dawn's bindings crash if this is ever collected
  device = await gpuDevice(globalThis.gpu);
  if (!device) throw new Error("there is no graphics card, not even a software one");
} catch (why) {
  if (process.env.WEBGPU_MODULE) throw why;
}
const noCard = device ? false : "no WebGPU here: see the top of webgpu.test.mjs";
const card = (more) => async () => ({ library: qm, device, rows, ...more });

/** All the numbers of a frame, by where they are in it. */
function numbers(it, at = "", out = new Map()) {
  if (typeof it === "number") out.set(at, [it]);
  else if (ArrayBuffer.isView(it)) out.set(at, it);
  else if (it && typeof it === "object") for (const [k, v] of Object.entries(it)) if (k !== "spare") numbers(v, `${at}.${k}`, out);
  return out;
}
function same(a, b, within, what) {
  const [p, q] = [numbers(a), numbers(b)];
  assert.deepEqual([...p.keys()], [...q.keys()], what);
  for (const [at, v] of p) {
    const w = q.get(at);
    assert.equal(v.length, w.length, `${what}${at}`);
    let [top, off] = [1, 0];
    for (let i = 0; i < v.length; i++) {
      top = Math.max(top, Math.abs(v[i]));
      if (!Object.is(v[i], w[i])) off = Math.max(off, Math.abs(v[i] - w[i]));
    }
    assert.ok(off <= within * top, `${what}${at} is off by ${off} of ${top}`);
  }
}
/** A run told by messages, as a page has it. */
function told(demo, open = {}) {
  let answer;
  const to = engine(() => demo, (it) => answer(it));
  const ask = (message) => new Promise((done, fail) => {
    answer = (it) => (it.failed ? fail(new Error(it.failed)) : done({ ...it, frame: structuredClone({ ...it.frame, spare: null }) }));
    to(message);
  });
  return { ask, first: ask({ open: { name: demo.name, seed: null, ...open } }), close: to.close };
}

for (const demo of demos) {
  test(`${demo.name}: the same numbers from Rust`, { skip: noRust }, async () => {
    const on = await backend("rust");
    assert.equal(on.id, "rust");
    const to = Math.min(1.2, find(demo.name).clock.end ?? 1.2);
    const [a, b] = [JS, on].map((it) => new Run(demo, { grid: "coarse", ...(!demo.params.grid && { grid: undefined }) }, { seed: 3, on: it }));
    for (const run of [a, b]) run.seek(to);
    // Eigenvectors have a sign and more to choose freely.
    same({ ...a.frame, vectors: 0 }, { ...b.frame, vectors: 0 }, 3e-6, demo.name);
  });
  test(`${demo.name}: it says rightly whether the library works for it`, () => {
    let used = 0;
    const watched = (it) => (typeof it === "function"
      ? new Proxy(it, { apply: (f, self, a) => (used++, Reflect.apply(f, self, a)), get: (f, k) => (typeof f[k] === "function" && !Object.hasOwn(Function.prototype, k) ? watched(f[k]) : f[k]) })
      : Object.fromEntries(Object.entries(it).map(([k, v]) => [k, typeof v === "function" ? watched(v) : v])));
    const library = Object.fromEntries(Object.entries(qm).map(([k, v]) => [k, watched(v)]));
    const run = new Run(demo, {}, { seed: 1, on: { ...JS, library, rows: Object.assign(() => (used++, ROWS), { open: () => (used++, null) }) } });
    run.advance(run.pace / 2);
    void run.frame;
    const pick = Object.entries(demo.params).find(([, p]) => p.kind === "choice" && !p.advanced && !p.look);
    for (const [option] of pick?.[1].options.slice(1) ?? [[]]) { // some keep what they have once worked out, and some need it for one picture only
      if (option !== undefined) run.set({ [pick[0]]: option });
      run.advance(run.pace / 2);
      void run.frame;
    }
    assert.equal(used > 0, demo.backends.length > 1, `${used} calls`);
    assert.equal(Boolean(demo.params.backend), demo.backends.length > 1);
    if (demo.params.backend) assert.deepEqual([demo.params.backend.value, demo.params.backend.advanced], ["auto", true]);
  });
}

test("universe: matter clumps the same in Rust", { skip: noRust }, async () => {
  const [a, b] = [JS, await backend("rust")].map((on) => new Run(find("universe"), { show: "clumping" }, { seed: 3, on }));
  for (const run of [a, b]) run.seek(8);
  same(a.frame.clumps, b.frame.clumps, 3e-6, "universe");
});
test("decoherence: Rust gives JavaScript's balls and the same single qubits, for every kind of noise and at any time", { skip: noRust }, async () => {
  const demo = find("decoherence");
  const on = await backend("rust");
  const WAYS = [
    {}, { axis: "x", turning: 0.7 }, { kind: "together" }, { kind: "together", axis: "y", dephase: 2, depolarise: 2, damp: 2, warm: 0.5, turning: 2, span: 12 },
    { kind: "damp", warm: 0.2, damp: 2 }, { kind: "depolarise", depolarise: 0 }, { dephase: 0, depolarise: 0, damp: 0, turning: 1 },
  ];
  for (const way of WAYS) for (const show of ["states", "qubits"]) {
    const [a, b] = [JS, on].map((it) => new Run(demo, { ...way, show, qubits: 60 }, { seed: 7, on: it }));
    for (const t of [0, 0.013, 1.1, 5, 12, 0.4]) {
      for (const run of [a, b]) run.seek(t);
      same(a.frame, b.frame, 1e-10, `${JSON.stringify(way)}, ${show}, ${t}`);
      a.frame.balls.forEach(({ qubits }, i) => assert.deepEqual(qubits, b.frame.balls[i].qubits, "the dots are to the last bit the same"));
    }
  }
  // Rust by itself against the closed forms of docs/decoherence.md.
  within(on.library, () => {
    const [x, y, z] = [0.3, -0.5, 0.6];
    for (const rate of [0.05, 0.8, 2]) for (const t of [0.01, 1, 12]) for (const warm of [0, 0.3]) {
      const [keep, end] = [Math.exp(-rate * t), 1 - 2 * warm];
      for (const [noise, to] of [
        [{ dephase: rate }, [keep * x, keep * y, z]], [{ depolarise: rate }, [keep * x, keep * y, keep * z]],
        [{ damp: rate, warm }, [Math.sqrt(keep) * x, Math.sqrt(keep) * y, end + keep * (z - end)]],
      ]) moved(imageOf(noise, t), [x, y, z]).forEach((v, k) => assert.ok(Math.abs(v - to[k]) < 1e-12, `${JSON.stringify(noise)}, ${t}`));
    }
  });
  // Picked in the middle of a run, it goes on with the same qubits at the same time.
  const { ask, first, close } = told(demo, { params: { show: "qubits", kind: "together", backend: "js" }, seed: 5 });
  await first;
  const before = await ask({ seek: 1.7 });
  const after = await ask({ set: { backend: "rust" }, seek: 1.7 });
  assert.deepEqual([before.using.backend, after.using.backend, after.t], ["js", "rust", before.t]);
  same(before.frame, after.frame, 1e-10, "after the change");
  close();
});
/** The camera of the photon pairs, for crystals cut along an axis and not, both kinds of profile, and settings that ask much of single precision. */
const CAMERAS = Object.entries(SOURCES).flatMap(([source, { start }]) => [{}, { length: 40 }, { length: 30, detail: "coarse", profile: "gauss", zoom: "12" }].map((more) => ({ source, ...start, ...more })));
test("spdc: Rust and the graphics card give JavaScript's picture of the light", { skip: noRust && noCard }, async () => {
  for (const more of CAMERAS) {
    const p = { ...defaults(find("spdc")), ...more };
    const it = cutOf(p);
    const signal = 1e3 * (aimOf(it, p)?.signal ?? 0) || undefined;
    const job = cameraJob(it, p, (u) => [0.5 + u / 2, 0.5, 0.5 - u / 2], p.zoom === "auto" ? windowOf(it, p, signal) : Number(p.zoom), signal);
    const js = expose(job);
    const top = Math.max(...js.filter((_, i) => i % 4 === 0));
    const others = [...(noRust ? [] : [["Rust", exposeInRust(rows, job), 1e-9]]), ...(noCard ? [] : [["the card", await exposeOnCard(device, job), 1e-3]])];
    for (const [who, light, within] of others) {
      const off = js.reduce((far, v, i) => Math.max(far, Math.abs(v - light[i])), 0);
      assert.ok(off < within * top, `${who} is off by ${off / top} of the brightest for ${JSON.stringify(more)}`);
    }
  }
});
test("spdc: on the graphics card the same pairs land, also those asked for before the picture was there, and the other pictures are left to JavaScript", { skip: noCard }, async () => {
  provide("webgpu", card());
  const frames = [];
  for (const id of ["js", "webgpu"]) {
    const { ask, first, close } = told(find("spdc"), { params: { backend: id, detail: "coarse" }, seed: 4 });
    await first;
    const { frame, using } = await ask({ set: { length: 5 }, seek: 300 });
    assert.deepEqual([using.backend, using.why, frame.landed > 299], [id, null, true]);
    frames.push(frame);
    const other = await ask({ set: { show: "tuning" }, advance: 0.1 });
    assert.equal(other.using.backend, "js");
    if (id === "webgpu") assert.match(other.using.why, /only the camera/);
    close();
  }
  const [a, b] = frames.map(({ shots }) => shots.reduce((s, v) => s + v));
  assert.ok(Math.abs(a - b) < 0.05 * a, `${a} and ${b}`);
});
test("a trial that finds nothing for Rust to do is made again when the settings change", async () => {
  const library = { ...qm };
  provide("rust", async () => ({ library }));
  const demo = slow({ start: () => (behind.units === library.units ? 5 : 40) });
  library.units = { ...qm.units };
  const { simulate } = demo;
  demo.simulate = (p, given) => Object.assign(simulate(p, given), { instead: given.by === "rust" && p.grid === "coarse" ? { backend: "js", why: "" } : null });
  const { ask, first } = told(demo, { params: { backend: "auto", grid: "coarse" } });
  await first;
  for (let i = 0; i < 2; i++) assert.equal((await ask({ advance: 0.05 })).using.backend, "js");
  await ask({ set: { grid: "usual" } });
  assert.equal((await ask({ advance: 0.05 })).using.backend, "rust");
  provide("rust", built ? openRust : without);
});
test("what works a demo out is changed by a setting, and the same moment looks the same after it", { skip: noRust }, async () => {
  const { ask, first } = told(find("reference-frames"), { params: { backend: "js" }, seed: 5 });
  assert.equal((await first).using.backend, "js");
  const before = await ask({ seek: 0.4 });
  const changed = await ask({ set: { backend: "rust" }, seek: 0.4 });
  assert.deepEqual([changed.fresh, changed.using.backend, changed.using.why, changed.t], [true, "rust", null, before.t]);
  same(before.frame, changed.frame, 1e-9, "reference-frames");
  assert.equal((await ask({ set: { backend: "rust" } })).fresh, false, "nothing to do for the one there is");
});

test("a backend that is not here leaves the work to JavaScript, and says why", async () => {
  provide("rust", without);
  provide("webgpu", async () => { throw new Error("this browser has no WebGPU, or the page is not on https"); });
  for (const [id, why] of [["rust", /not on this copy/], ["webgpu", /no WebGPU/]]) {
    const { first, ask } = told(find("tunnelling"), { params: { backend: id, grid: "coarse" } });
    const { using } = await first;
    assert.equal(using.backend, "js");
    assert.match(using.why, why);
    assert.ok((await ask({ advance: 0.1 })).t > 0.09);
  }
  const { using } = await told(find("tunnelling")).first;
  assert.deepEqual([using.backend, using.grid], ["js", "usual"]);
  provide("rust", built ? openRust : without);
});

/** A demo that takes as long as it is told to, by the library that is at work. */
const slow = (cost) => ({
  ...find("bell"), name: "slow", backends: ["js", "rust"],
  params: { ...find("tunnelling").params }, clock: { unit: "s", pace: () => 1 }, readings: () => ({}),
  simulate: ({ grid }, { random }) => {
    const wait = (ms) => { for (const end = performance.now() + ms; performance.now() < end;); };
    const first = random();
    wait(cost.start?.() ?? 0);
    return { t: 0, advance(by) { this.t += by; wait(cost.frame?.(grid) ?? 0); }, frame() { return { grid, first, t: this.t }; } };
  },
});
test("left to the device, the faster of JavaScript and Rust does a slow demo, and it goes on where it was", async () => {
  let js = true; // which library is at work
  for (const [rust, wins] of [[5, "rust"], [60, "js"]]) {
    const library = { ...qm };
    provide("rust", async () => ({ library }));
    const demo = slow({ start: () => (js ? 40 : rust) });
    const { simulate } = demo;
    demo.simulate = (...a) => {
      js = behind.units === qm.units;
      return simulate(...a);
    };
    library.units = { ...qm.units };
    const { ask, first } = told(demo, { params: { backend: "auto" } });
    const { using, frame } = await first;
    assert.equal(using.backend, "js");
    const next = await ask({ advance: 0.05 });
    assert.deepEqual([next.using.backend, next.fresh, next.frame.first], [wins, false, frame.first]);
    assert.ok(Math.abs(next.t - 0.05) < 1e-12);
    assert.equal((await ask({ reset: true })).using.backend, wins);
    // With a seed it is the same everywhere.
    const fixed = told(demo, { params: { backend: "auto" }, seed: 4, fixed: true });
    await fixed.first;
    assert.equal((await fixed.ask({ advance: 0.05 })).using.backend, "js");
  }
  provide("rust", built ? openRust : without);
});

for (const [name, at] of [["double-slit", 1.4], ["aharonov-bohm", 1.2], ["tunnelling", 0.7]]) {
  test(`${name}: the graphics card gives JavaScript's picture, and on a finer grid the same physics`, { skip: noCard }, async () => {
    provide("webgpu", card());
    const demo = find(name);
    const runs = {};
    for (const [id, grid] of [["js", "coarse"], ["webgpu", "coarse"], ["webgpu", "usual"], ["js", "usual"]]) {
      const { ask, first, close } = told(demo, { params: { backend: id, grid }, seed: 2 });
      await first;
      await ask({ advance: at / 2 });
      runs[`${id} ${grid}`] = await ask({ seek: at });
      close();
    }
    const [a, b, fine, right] = Object.values(runs);
    assert.deepEqual([a.using.backend, b.using.backend, b.using.why], ["js", "webgpu", null]);
    const off = Math.max(...a.frame.data.map((v, q) => Math.abs(v - b.frame.data[q])));
    assert.ok(off < 5e-5, `the wave is off by ${off} of its peak`);
    const f = demo.readings(fine.frame, fine.params);
    for (const [key, v] of Object.entries(demo.readings(right.frame, right.params))) {
      if (key === "hits") assert.ok(Math.abs(f.hits - v) <= 2, `${f.hits} dots and ${v}`);
      else assert.ok(Math.abs(f[key] - v) <= 1e-3 * Math.max(1, Math.abs(v)), `${key}: ${f[key]} and ${v}`);
    }
  });
}

const FLUID = { box: 30, vortices: 8, wait: 0.2 };
const WAYS = [
  {}, { loop: "off", stir: "paddles", barrier: "wall" }, { stir: "random", delay: 0.2, coarsest: 6 }, { start: "calm", stir: "lattice", form: "lattice", spectrum: "phase" }, { trap: "ring", start: "calm", form: "scatter", feed: 100 },
  { loop: "camera" }, { loop: "warm" }, { form: "switch", depth: 0.02 },
];
test("quantum-fluid: Rust gives the same numbers to the last bit, whatever acts on the fluid", { skip: noRust }, async () => {
  const on = await backend("rust");
  for (const more of WAYS) {
    const [a, b] = [JS, on].map((it) => new Run(find("quantum-fluid"), { ...FLUID, ...more, views: "push+pushk+waves" }, { seed: 3, on: it }));
    for (const run of [a, b]) {
      run.advance(0.5);
      run.act("hold", [0.1, 0.2]);
      run.advance(0.7);
    }
    // The warm cloud needs an e^x, which every engine rounds its own way.
    same(a.frame, b.frame, more.loop === "warm" ? 1e-12 : 0, JSON.stringify(more));
    assert.ok(more.start === "calm" || a.frame.vortices.length > 0);
  }
  await assert.rejects(async () => new Run(find("quantum-fluid"), FLUID, { on: { ...on, rows: null } }), /no SIMD/);
});
test("quantum-fluid: the graphics card gives JavaScript's fluid, and hands over what it cannot do", { skip: noCard || noRust }, async () => {
  provide("webgpu", card());
  for (const more of WAYS) {
    const frames = [];
    for (const id of ["js", "webgpu"]) {
      const { ask, first, close } = told(find("quantum-fluid"), { params: { ...FLUID, ...more, backend: id, views: "push" }, seed: 3 });
      await first;
      await ask({ advance: 0.5 });
      const { frame, using } = await ask({ acts: [["hold", [0.1, 0.2]]], advance: 0.7 });
      frames.push(frame);
      const back = await ask({ set: { loop: "all", form: "even" }, advance: 0.1 });
      assert.equal(back.using.backend, id);
      close();
      if (id === "js") continue;
      const taken = ["camera", "warm"].includes(more.loop);
      assert.deepEqual([using.backend, using.why === null], taken ? ["rust", false] : ["webgpu", true], JSON.stringify(more));
      if (taken) assert.match(using.why, /on the processor/);
    }
    const [a, b] = frames;
    // Light that only switches goes the other way where the last digit decides, and the test after this one sees that it does so nowhere else. One place
    // that has it for one look, half a unit of time, turns ψ there by up to 0.02 · 0.5. JavaScript with its own ψ off by 1e-6 at every step comes to 6e-3.
    const within = more.form === "switch" ? 1e-2 : 3e-5;
    const off = Math.max(...a.data.map((v, q) => Math.abs(v - b.data[q])));
    assert.ok(off < within, `${JSON.stringify(more)}: ψ is off by ${off}`);
    for (const part of ["vortical", "sound"]) assert.ok(Math.abs(a.energies[part] - b.energies[part]) < within * a.energies[part], part);
    assert.equal(a.vortices.length, b.vortices.length);
    if (more.form !== "switch") assert.ok(a.push.every((v, q) => Math.abs(v - b.push[q]) < within), "the loop's potential");
  }
});

test("quantum-field: a poked sheet and a trail come out the same from Rust and from the graphics card, and the card says where it has no work", { skip: noCard || noRust }, async () => {
  provide("webgpu", card());
  for (const sheet of [37, 145]) {
    const frames = [];
    for (const id of ["js", "rust", "webgpu"]) {
      const { ask, first, close } = told(find("quantum-field"), { params: { show: "poke", sheet, mass: 135, backend: id }, seed: 3 });
      assert.equal((await first).using.backend, id);
      await ask({ advance: 1.5 });
      await ask({ acts: [["poke", 2.2, -3.1]], advance: 0.8 });
      const { frame, using } = await ask({ acts: [["poke", -6, 5]], advance: 3.3 });
      assert.deepEqual([using.backend, using.why, frame.fronts.length], [id, null, 2]);
      frames.push(frame);
      const lighter = await ask({ set: { mass: 0 } }); // where it stands, without the clock
      assert.ok(numbers(lighter.frame).get(".heights").some((v, q) => Math.abs(v - frame.heights[q]) > 0.01));
      const other = await ask({ set: { show: "race" } });
      assert.deepEqual([other.using.backend, other.using.why === null], id === "webgpu" ? ["rust", false] : [id, true]);
      close();
    }
    same(frames[1], frames[0], 3e-7, "Rust ");
    same(frames[2], frames[0], 2e-6, "the card ");
  }
  const [js, rust] = [JS, await backend("rust")].map((on) => new Run(find("quantum-field"), { mass: 77 }, { seed: 1, on }).frame.trail);
  same(rust, js, 1e-7, "the trail ");
  // Left to itself it does not wait for a card: there is too little for it to do.
  const { first, close } = told(find("quantum-field"));
  assert.equal((await first).using.backend, "js");
  close();
});
test("light that only switches does the same on the graphics card, but where JavaScript's own number is at the edge", { skip: noCard }, async () => {
  const [n, most, every] = [64, 0.02, 2];
  let looks = 0;
  for (let start = 0; start < 6; start++) {
    const [js, on] = [0, 1].map(() => {
      let seed = start + 7;
      const random = () => (seed = (seed * 16807) % 2147483647) / 2147483647;
      const fluid = new Fluid({ n, dx: 1, dt: 0.25, box: 44 });
      fluid.imprint([{ x: -8, y: 3 + start, sign: 1 }, { x: 9, y: -5, sign: -1 }]);
      fluid.shake({ strong: 0.3, k: 0.6, random });
      fluid.cool({ rate: () => 0.05, every, most, switched: true });
      return fluid;
    });
    const stepper = await splitStep({ grid: qm.Grid2D.periodic({ n, length: js.grid.side }), V: on.walls.map((v) => v - 1), dt: on.dt, g: 1 }, { device });
    on.lend(stepper);
    // What the light goes by, before it is made to switch.
    let asked = null;
    const { inverse } = js.grid;
    js.grid.inverse = function (z) {
      inverse.call(this, z);
      if (z !== js.psi) asked = Float64Array.from(z.re);
    };
    // Up to the first look at which the two differ. After that they are two fluids.
    for (let look = 1, same = true; look <= 60 && same; look++) {
      js.run(every);
      await on.runOn(every);
      const off = js.psi.re.reduce((far, v, q) => Math.max(far, Math.hypot(v - on.psi.re[q], js.psi.im[q] - on.psi.im[q])), 0);
      js.control.forEach((v, q) => {
        if (Math.abs(v - on.control[q]) < 1e-6) return;
        same = false;
        const from = Math.abs(asked[q]) / (most / 10) - 1;
        assert.ok(Math.abs(from) < 2e-3, `start ${start}, look ${look}: ${v} and ${on.control[q]}, ${from} from the edge`);
      });
      if (!same) break;
      looks++;
      assert.ok(off < 3e-5, `start ${start}, look ${look}: ψ is off by ${off}`);
      if (look > 1) assert.ok(js.control.some((v) => v > 0) && js.control.some((v) => v < 0) && js.control.some((v) => v === 0), "it is on, off and the other way round");
    }
    stepper.destroy();
  }
  assert.ok(looks >= 20, `only ${looks} looks to go by`);
});

test("a loop that is changed while it runs goes on the same way on the graphics card, with what it has seen and what is on its way", { skip: noCard }, async () => {
  const [n, size] = [64, 64 * 64];
  const rate = (r) => (k) => r * Math.exp(-(k ** 4));
  const camera = { light: 1e-4, efficiency: 1, blur: 1, atoms: 50 };
  const loops = { every: 4, rate: rate(0.05), most: 0.02 };
  const late = { ...loops, delay: 2 };
  // How many steps, then what is changed. None of them falls on a look alone.
  const runs = {
    "the rate": [[21, loops], [1, { ...loops, rate: rate(0.08) }], [2, { ...loops, rate: rate(0.03) }], [9, { ...loops, rate: rate(0.08) }], [5]],
    "the rate of a late one": [[21, late], [1, { ...late, rate: rate(0.08) }], [2, { ...late, rate: rate(0.03) }], [9, { ...late, rate: rate(0.08) }], [15]],
    "how late": [[21, late], [6, { ...late, delay: 0 }], [5, { ...late, delay: 3 }], [7, { ...late, delay: 1 }], [17]],
    "how often": [[21, late], [7, { ...late, every: 1 }], [3, { ...late, every: 6 }], [5, { ...late, every: 2 }], [14]],
    "before two looks": [[2, late], [3, { ...late, rate: rate(0.08) }], [1, { ...late, rate: rate(0.02) }], [18]],
    "how deep": [[21, late], [2, { ...late, most: 0.004 }], [13]],
    "off and on": [[21, late], [3, null], [6, late], [18]],
    "a shake and new vortices": [[21, late], [6, "shake"], [14, "imprint"], [19]],
    "a camera between": [[21, late], [6, { ...late, camera }], [7, late], [17]],
  };
  for (const [name, list] of Object.entries(runs)) {
    const [a, b] = [0, 1].map(() => new Fluid({ n, box: 44 }));
    const s = await splitStep({ grid: qm.Grid2D.periodic({ n, length: n }), V: b.walls.map((v) => v - 1), dt: b.dt, g: 1 }, { device });
    assert.equal(s.on, "gpu", s.why);
    let held = 0;
    for (const g of [a, b]) {
      let seed = 5;
      const random = () => ((seed = (seed * 16807) % 2147483647) - 1) / 2147483646;
      g.imprint([{ x: -8, y: 3, sign: 1 }, { x: 7, y: -5, sign: -1 }]);
      g.shake({ strong: 0.3, k: 0.4, random });
      if (g === b) g.lend(s);
      g.cool({ ...loops, ...list[0][1], random });
      for (const [i, [steps, what]] of list.entries()) {
        if (what === "shake") g.shake({ strong: 0.1, k: 0.3, random });
        else if (what === "imprint") g.imprint([{ x: 2, y: 9, sign: 1 }]);
        else if (what !== undefined && i > 0) g.cool(what && { ...what, random });
        // In bits, as a page asks for them.
        for (let left = steps; left > 0; left -= 3) await g.runOn(Math.min(left, 3));
        if (g === a) held = Math.max(held, ...a.control);
      }
    }
    let [off, push] = [0, 0];
    for (let q = 0; q < size; q++) {
      off = Math.max(off, Math.hypot(a.psi.re[q] - b.psi.re[q], a.psi.im[q] - b.psi.im[q]));
      push = Math.max(push, Math.abs(a.control[q] - b.control[q]));
    }
    s.destroy();
    assert.ok(held > 3e-3, `${name}: the loop does something`);
    assert.ok(off < 3e-5 && push < 3e-3 * held, `${name}: ψ is off by ${off}, and the potential by ${push} of ${held}`);
  }
});

test("a real card is taken without asking, with a grid that it can do in time; one that is only the processor is not", { skip: noCard }, async () => {
  provide("webgpu", card({ soft: true }));
  assert.equal((await told(find("tunnelling")).first).using.backend, "js");
  provide("webgpu", card());
  const { ask, first } = told(find("tunnelling"));
  const { using, t } = await first;
  assert.deepEqual([using.backend, using.grid, t], ["webgpu", "usual", 0]);
  const playing = await ask({ advance: 0.02 });
  assert.ok(["usual", "fine", "finest"].includes(playing.using.grid));
  assert.deepEqual([playing.fresh, playing.t], [true, 0.02]);
  assert.equal((await ask({ advance: 0.02 })).fresh, false);
  assert.equal((await told(find("tunnelling"), { seed: 1, fixed: true }).first).using.backend, "js");
  const later = told(find("tunnelling"));
  await later.first;
  await later.ask({ seek: 0.1 });
  const on = await later.ask({ advance: 0.02 });
  assert.ok(Math.abs(on.t - 0.12) < 1e-9 && !on.fresh, `it goes on from where it stood, and not to ${on.t}`);
  // Not once the run has a history that a new start would lose.
  let made = 0;
  const old = find("tunnelling");
  const lived = told({ ...old, simulate: (...a) => (made++, Object.assign(old.simulate(...a), { set: () => true })) });
  await lived.first;
  await lived.ask({ seek: 0.1 });
  await lived.ask({ set: { height: 3 } });
  const before = made;
  assert.deepEqual([(await lived.ask({ advance: 0.02 })).fresh, made], [false, before]);
  // The same for a seed that comes later, until it is let go.
  const own = await ask({ reset: true, seed: 7, fixed: true });
  assert.deepEqual([own.using.backend, own.using.grid, own.sample, own.t], ["js", "usual", 7, 0]);
  assert.equal((await ask({ advance: 0.02 })).using.backend, "js");
  assert.equal((await ask({ reset: true, seed: null, fixed: false })).using.backend, "webgpu");
});

test("a first run that Rust cannot make is made by JavaScript, and one with a history is not made again", async () => {
  const { warn } = console;
  console.warn = () => {};
  try {
    const library = { ...qm, units: { ...qm.units } };
    provide("rust", async () => ({ library }));
    const demo = { ...find("bell"), simulate: (...a) => {
      if (behind.units === library.units) throw new Error("unreachable");
      return find("bell").simulate(...a);
    } };
    const { first, ask } = told(demo, { params: { backend: "rust" } });
    const { using } = await first;
    assert.deepEqual([using.backend, using.why], ["js", "unreachable"]);
    assert.ok((await ask({ advance: 1 })).t === 1);
  } finally {
    console.warn = warn;
  }
  // JavaScript is slow here, and Rust quick.
  const library = { ...qm, units: { ...qm.units } };
  provide("rust", async () => ({ library }));
  for (const [kept, wins] of [[true, "js"], [false, "rust"]]) {
    const demo = slow({ start: () => (behind.units === qm.units ? 40 : 2) });
    const { simulate } = demo;
    demo.simulate = (...a) => Object.assign(simulate(...a), { set: () => kept });
    const { first, ask } = told(demo);
    await first;
    await ask({ seek: 0.5 });
    await ask({ set: { height: 3 } });
    const { t, using } = await ask({ advance: 0.1 });
    assert.equal(using.backend, wins);
    if (kept) {
      const next = await ask({ set: { height: 4 } });
      assert.deepEqual([next.t, next.fresh, next.using.backend], [t, false, "js"], "the history stays");
    }
    assert.equal((await ask({ reset: true })).using.backend, "rust", "from the next start on");
  }
  provide("rust", built ? openRust : without);
});

test("a trial of Rust that fails leaves JavaScript as it was", async () => {
  const library = { ...qm, units: { ...qm.units } };
  provide("rust", async () => ({ library }));
  const demo = slow({ start: () => 40 });
  const { simulate } = demo;
  demo.simulate = (...a) => {
    if (behind.units === library.units) throw new Error("unreachable");
    return simulate(...a);
  };
  const { first, ask } = told(demo);
  await first;
  const { using, t, failed } = await ask({ advance: 0.1 });
  assert.deepEqual([failed, using.backend], [undefined, "js"]);
  assert.ok(t > 0);
  provide("rust", built ? openRust : without);
});

test("where Rust fails later on, JavaScript comes to the same place by the same way", async () => {
  // What it has counted depends on the rate at each moment, and on what was done in between.
  const library = { ...qm, units: { ...qm.units } };
  provide("rust", async () => ({ library }));
  let gone = false;
  const old = find("tunnelling");
  const demo = { ...old, backends: ["js", "rust"], clock: { ...old.clock, pace: () => 1, real: undefined }, simulate: ({ height }) => ({
    t: 0, end: 100, total: 0, rate: height,
    advance(by) {
      if (gone && behind.units === library.units) throw new Error("unreachable");
      this.t += by;
      this.total += by * this.rate;
    },
    set(own) {
      this.rate = own.height;
      return true;
    },
    add(n) {
      this.total += n;
    },
    clear() {
      this.t = 0;
    },
    frame() {
      return { total: this.total };
    },
  }) };
  const { warn } = console;
  console.warn = () => {};
  try {
    for (const last of [{ advance: 0.1 }, { set: { height: 2 }, advance: 0.1 }, { acts: [["add", 5]], advance: 0.1 }, { step: 1 }, { seek: 2 }]) {
      const all = [];
      for (const fails of [false, true]) {
        gone = false;
        const { first, ask, close } = told(demo, { params: { backend: "rust", height: 10 } });
        assert.equal((await first).using.backend, "rust");
        await ask({ advance: 0.1 });
        await ask({ advance: 0.2 });
        await ask({ set: { height: 1 } });
        await ask({ acts: [["add", 100]] });
        await ask({ acts: [["add", 0.5]], advance: 0.7 });
        await ask({ acts: [["clear"]] });
        await ask({ set: { height: 3 }, advance: 0.4 });
        gone = fails;
        const { using, t, fresh, frame: { total }, params } = await ask(last);
        assert.equal(using.backend, fails ? "js" : "rust");
        all.push([+t.toFixed(9), fresh, +total.toFixed(9), params.height]);
        close();
      }
      assert.deepEqual(all[1], all[0], JSON.stringify(last));
    }
  } finally {
    console.warn = warn;
    provide("rust", built ? openRust : without);
  }
});

test("a run that is closed while its backend is still being opened is never made", async () => {
  let made = 0;
  let open;
  provide("rust", () => new Promise((done) => (open = () => done({ library: qm }))));
  const demo = { ...find("bell"), simulate: (...a) => (made++, find("bell").simulate(...a)) };
  let answers = 0;
  const to = engine(() => demo, () => answers++);
  to({ open: { name: "bell", params: { backend: "rust" }, seed: null } });
  to.close();
  open();
  await new Promise((done) => setTimeout(done, 20));
  assert.deepEqual([made, answers], [0, 0]);
  provide("rust", built ? openRust : without);
});

test("two pictures of the coil on one thread do not take each other's wave without flux away", { skip: noCard }, async () => {
  provide("webgpu", card());
  const [a, b] = [6, 7].map((separation) => told(find("aharonov-bohm"), { params: { backend: "webgpu", grid: "coarse", separation }, seed: 1 }));
  await a.first;
  await a.ask({ advance: 0.4 });
  await b.first;
  const { using, frame } = await a.ask({ seek: 1.1 });
  assert.deepEqual([using.backend, using.why, frame.finished], ["webgpu", null, true]);
  assert.ok(frame.without.some((v) => v > 0));
  a.close();
  const later = await b.ask({ seek: 1.1 });
  assert.deepEqual([later.using.backend, later.using.why, later.frame.finished], ["webgpu", null, true]);
  b.close();
});

test("the coil's wave without flux ends where it should, also when two pictures go by the same one", { skip: noCard }, async () => {
  provide("webgpu", card());
  const open = (backend) => told(find("aharonov-bohm"), { params: { backend, grid: "coarse", separation: 6.5 }, seed: 1 });
  const [a, b, js] = [open("webgpu"), open("webgpu"), open("js")];
  await a.first;
  await a.ask({ advance: 0.4 });
  await b.first;
  const { frame: { without } } = await b.ask({ seek: 1.1 });
  await js.first;
  const { frame: right } = await js.ask({ seek: 1.1 });
  const most = Math.max(...right.without);
  const off = Math.max(...right.without.map((v, j) => Math.abs(v - without[j]))) / most;
  assert.ok(off < 1e-3, `off by ${off} of its peak`);
  a.close();
  b.close();
});

test("a card that is lost on the way leaves the rest to JavaScript", { skip: noCard }, async () => {
  let gone = false;
  const failing = new Proxy(device, { get: (it, key) => {
    if (gone && key === "queue") throw new Error("the device is lost");
    return typeof it[key] === "function" ? it[key].bind(it) : it[key];
  } });
  provide("webgpu", async () => ({ library: qm, device: failing }));
  const { warn } = console;
  console.warn = () => {};
  try {
    const { ask, first } = told(find("tunnelling"), { params: { backend: "webgpu", grid: "coarse" } });
    assert.equal((await first).using.backend, "webgpu");
    const { sample: was } = await ask({ advance: 0.3 });
    gone = true;
    const { using, t, fresh, sample } = await ask({ advance: 0.1 });
    assert.equal(using.backend, "js");
    assert.match(using.why, /lost/);
    assert.equal(sample, was, "the same chances");
    assert.ok(!fresh && Math.abs(t - 0.4) < 1e-9, `on from where it was, and not from ${t}`);
    assert.ok(Math.abs((await ask({ advance: 0.1 })).t - 0.5) < 1e-9);
    assert.equal((await ask({ set: { height: 5 } })).using.backend, "js");
    // A change that keeps what there is keeps it here too.
    gone = false;
    const old = find("tunnelling");
    const kept = told({ ...old, simulate: (own, tools) => Object.assign(old.simulate(own, tools), { set: () => {
      if (tools.gpu) throw new Error("the device is lost");
      return true;
    } }) }, { params: { backend: "webgpu", grid: "coarse" } });
    await kept.first;
    const { sample: chances } = await kept.ask({ advance: 0.3 });
    const after = await kept.ask({ set: { height: 5 } });
    assert.deepEqual([after.using.backend, after.sample, after.params.height], ["js", chances, 5]);
    assert.ok(Math.abs(after.t - 0.3) < 1e-9, `still where it was, and not at ${after.t}`);
    // A change that the card cannot take is made by JavaScript, and the card has another chance when the grid is picked again.
    gone = false;
    assert.equal((await ask({ set: { grid: "usual" } })).using.backend, "webgpu");
    gone = true;
    const refused = await ask({ set: { grid: "coarse" } });
    assert.deepEqual([refused.using.backend, refused.params.grid, refused.frame.grid.nx], ["js", "coarse", 256]);
    assert.match(refused.using.why, /lost/);
  } finally {
    console.warn = warn;
    provide("webgpu", card());
  }
});

test("a demo without a word on it has both, and one cannot call a setting of its own backend", () => {
  assert.deepEqual(find("bell").backends, ["js", "rust"]);
  assert.equal(defaults(find("double-slit")).grid, "auto");
});
