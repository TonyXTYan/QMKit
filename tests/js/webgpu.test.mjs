// js/qmkit-webgpu.js against js/qmkit.js.
//
//     node tests/js/webgpu.test.mjs
//
// Handing over to JavaScript is tested anywhere. The rest needs the npm package `webgpu` (Dawn, the WebGPU of Chrome) and a driver, for
// which Mesa's software Vulkan will do: `npm install --no-save webgpu`, or WEBGPU_MODULE=/path/to/webgpu/index.js. Without it those tests
// are skipped, and say so. With WEBGPU_MODULE set it is a failure instead.

import { test } from "node:test";
import assert from "node:assert/strict";
import * as qm from "../../js/qmkit.js";
import * as webgpu from "../../js/qmkit-webgpu.js";
import { DoubleSlit } from "../../demos/parts/sim.js";

let device = null;
try {
  const { create, globals } = await import(process.env.WEBGPU_MODULE ?? "webgpu");
  Object.assign(globalThis, globals);
  globalThis.gpu = create([]); // Dawn's bindings crash if this is ever collected
  device = await webgpu.gpuDevice(globalThis.gpu);
  if (!device) throw new Error("there is no graphics card, not even a software one");
} catch (why) {
  // No package, or no driver: the tests are skipped, unless the package was named, as tests.yml does.
  if (process.env.WEBGPU_MODULE) throw why;
}
const skip = device ? false : "no WebGPU here: see the top of this file";

// A generator of its own, so that a failure can be repeated.
let seed = 7;
const random = () => ((seed = (seed * 48271) % 2147483647) / 2147483647);
const noise = (n, scale = 1) => Float64Array.from({ length: n }, () => scale * (2 * random() - 1));

/** The largest difference of two waves against the largest value there is. */
function apart(a, b) {
  let [far, top] = [0, 0];
  for (let q = 0; q < a.re.length; q++) {
    far = Math.max(far, Math.hypot(a.re[q] - b.re[q], a.im[q] - b.im[q]));
    top = Math.max(top, Math.hypot(a.re[q], a.im[q]));
  }
  return far / top;
}
const furthest = (a, b) => a.reduce((m, v, q) => Math.max(m, Math.abs(v - b[q])), 0) / a.reduce((m, v) => Math.max(m, Math.abs(v)), 0);

/** White noise in a potential of noise, so that a frequency or a point in the wrong place cannot hide. */
function noisy(n, { A = false, mask = false } = {}) {
  const grid = qm.Grid2D.periodic({ n, length: [20, 24], center: [1, -2] });
  const { size } = grid;
  return {
    psi: grid.normalize({ re: noise(size), im: noise(size) }),
    options: {
      grid, V: noise(size, 5), dt: 0.01, m: 1.3, hbar: 0.8,
      mask: mask ? Float64Array.from(noise(size), (v) => 1 - 0.01 * Math.abs(v)) : null,
      A: A ? [noise(size, 0.7), noise(size, 0.7)] : null,
    },
  };
}

test("without WebGPU the steps are JavaScript's own, and it says why", async () => {
  const { psi, options } = noisy([32, 16], { mask: true });
  for (const [given, why] of [[{ device: null }, /asked to/], [{}, /no WebGPU/]]) {
    if (given.device === undefined && globalThis.navigator?.gpu) continue;
    const s = await webgpu.splitStep(options, given);
    assert.equal(s.on, "cpu");
    assert.match(s.why, why);
    const [a, b] = [new Float64Array(512), new Float64Array(512)];
    const want = qm.evolve2d.splitStep(options).step(psi, 5, a);
    assert.deepEqual(await s.step(psi, 5, b), want);
    assert.deepEqual(b, a);
    // The other way to drive it.
    s.load(psi);
    s.run(2);
    s.run(3);
    await s.done();
    const data = await s.interleaved();
    assert.ok(apart(want, { re: want.re.map((_, q) => data[2 * q]), im: want.im.map((_, q) => data[2 * q + 1]) }) < 1e-7);
    assert.ok(furthest(a, await s.absorbed()) < 1e-7);
    s.destroy();
  }
});

/** A fluid with walls, vortices and sound, and a loop. */
function fluid(n, { mask = false, delay = 0 } = {}) {
  const grid = qm.Grid2D.periodic({ n, length: [n[0] * 0.9, n[1] * 0.8], center: [1, -2] });
  const gas = qm.fluid.gas({ grid, g: 1.3, density: 0.7, m: 0.8, hbar: 1.1 });
  const side = 0.6 * Math.min(...n);
  const V = qm.fluid.box({ grid, side, height: 4 });
  const ripple = noise(grid.size, 0.05);
  const psi = gas.imprint(ripple.map((r, q) => (V[q] < 1 ? 0.8 : 0.1) + r), { side, vortices: [{ x: 2, y: 0, sign: 1 }, { x: -1.5, y: -3, sign: -1 }] });
  const dt = 0.5 * gas.longestStep;
  const { g, m, hbar } = gas;
  const options = { grid, V, dt, m, hbar, g, mask: mask ? Float64Array.from(noise(grid.size), (v) => 1 - 0.01 * Math.abs(v)) : null };
  const loop = () => gas.loop({ rate: (k) => 0.4 * Math.exp(-k * k), time: 2 * dt, most: 0.05, delay });
  return { psi, options, loop };
}
/** A run by js/qmkit.js alone, with the potential changed on the way. */
function byHand({ psi, options, loop }, looks, moved) {
  const [steppers, watch, taken] = [qm.evolve2d.splitStep(options), loop(), new Float64Array(options.grid.size)];
  let [s, answer] = [steppers, new Float64Array(taken.length)];
  for (let i = 0; i < looks; i++) {
    psi = s.step(psi, 2, taken);
    answer = watch.look(psi.re.map((a, q) => a * a + psi.im[q] ** 2));
    s = steppers.potential((i < 3 ? options.V : moved).map((v, q) => v + answer[q]));
  }
  return { psi, taken, answer };
}

for (const [given, name] of [[() => ({ device: null }), "in JavaScript"], [() => ({ device }), "on the card"]]) {
  test(`a fluid with a loop, and a potential that changes, ${name}`, { skip: name === "on the card" && skip }, async () => {
    for (const [n, what] of [[[32, 64], {}], [[64, 32], { mask: true, delay: 2 }]]) {
      const all = fluid(n, what);
      const { psi, options } = all;
      const s = await webgpu.splitStep(options, given());
      assert.equal(s.on, name === "on the card" ? "gpu" : "cpu", s.why);
      const got = await s.step(psi, 40);
      assert.ok(apart(qm.evolve2d.splitStep(options).step(psi, 40), got) < 1e-5);
      const moved = options.V.map((v, q) => v + 0.2 * Math.sin(q));
      s.follow(all.loop(), 2);
      for (let again = 0; again < 2; again++) { // a new ψ starts the loop afresh
        s.setPotential(options.V);
        s.load(psi);
        for (const steps of [3, 4, 1]) s.run(steps);
        s.setPotential(moved);
        s.run(13);
        s.run(3);
        const want = byHand(all, 12, moved);
        const data = await s.interleaved();
        assert.ok(apart(want.psi, { re: want.psi.re.map((_, q) => data[2 * q]), im: want.psi.im.map((_, q) => data[2 * q + 1]) }) < 1e-5);
        assert.ok(furthest(want.answer, await s.answer()) < 1e-4);
        if (what.mask) assert.ok(furthest(want.taken, await s.absorbed()) < 1e-5);
      }
      s.follow(null);
      s.setPotential(options.V);
      assert.ok(apart(got, await s.step(psi, 40)) < 1e-6);
      assert.ok((await s.answer()).every((v) => v === 0));
      s.destroy();
    }
  });
}
test("a loop or a potential that does not fit is refused", async () => {
  const { options, loop } = fluid([32, 32]);
  const [other, still] = [fluid([32, 64]), noisy([32, 32]).options];
  for (const given of [null, device]) {
    const [s, fixed] = await Promise.all([webgpu.splitStep(options, { device: given }), webgpu.splitStep(still, { device: given })]);
    for (const bad of [() => s.setPotential([1]), () => s.follow(loop(), 3), () => s.follow(loop(), 0), () => s.follow(other.loop(), 2), () => s.follow({}), () => fixed.setPotential(still.V), () => fixed.follow(loop(), 2)]) assert.throws(bad, RangeError);
    const changing = await webgpu.splitStep(still, { device: given, moving: true });
    const psi = { re: noise(1024), im: noise(1024) };
    changing.setPotential(options.V);
    // With a g the push is there whatever `moving` says.
    const pushed = await webgpu.splitStep(options, { device: given, moving: false });
    const right = qm.evolve2d.splitStep(options).step(psi, 9);
    assert.ok(pushed.moving && apart(right, await pushed.step(psi, 9)) < 1e-5);
    pushed.destroy();
    assert.ok(apart(qm.evolve2d.splitStep({ ...still, V: options.V }).step(psi, 9), await changing.step(psi, 9)) < 1e-5);
    [s, fixed, changing].forEach((one) => one.destroy());
  }
});
test("a fluid's norm does not drift", { skip }, async () => {
  const { psi, options } = fluid([64, 64]);
  const s = await webgpu.splitStep(options, { device });
  const drift = options.grid.norm(await s.step(psi, 4000)) ** 2 / options.grid.norm(psi) ** 2 - 1;
  assert.ok(Math.abs(drift) < 1e-5, `norm² moved by ${drift}`);
  s.destroy();
});

test("wrong arguments are refused as evolve2d refuses them", async () => {
  const { psi, options } = noisy([32, 16]);
  await assert.rejects(webgpu.splitStep({ ...options, V: new Float64Array(3) }), RangeError);
  await assert.rejects(webgpu.splitStep({ ...options, grid: null }), RangeError);
  for (const given of [null, device]) {
    const s = await webgpu.splitStep(options, { device: given });
    await assert.rejects(s.step(psi, 0), RangeError);
    await assert.rejects(s.step({ re: [1], im: [0] }), RangeError);
    await assert.rejects(s.step(psi, 1, new Float64Array(3)), RangeError);
    assert.throws(() => s.run(1.5), RangeError);
    s.destroy();
  }
});

for (const [n, what] of [
  [[16, 16], {}], [[32, 64], { mask: true }], [[512, 16], { mask: true }], [[64, 1024], {}],
  [[32, 16], { A: true }], [[64, 128], { A: true, mask: true }], [[16, 256], { A: true, mask: true }],
]) {
  test(`${n.join(" × ")}${what.A ? ", vector potential" : ""}${what.mask ? ", mask" : ""}: the same wave as in double precision`, { skip }, async () => {
    const { psi, options } = noisy(n, what);
    const s = await webgpu.splitStep(options, { device });
    assert.equal(s.on, "gpu", s.why);
    const [a, b] = [new Float64Array(options.grid.size), new Float64Array(options.grid.size)];
    for (const steps of [1, 70]) {
      const want = qm.evolve2d.splitStep(options).step(psi, steps, a);
      const got = await s.step(psi, steps, b);
      assert.ok(apart(want, got) < 1e-5, `off by ${apart(want, got)} after ${steps}`);
    }
    if (what.mask) assert.ok(furthest(a, b) < 1e-5, `absorbed off by ${furthest(a, b)}`);
    else assert.ok(b.every((v) => v === 0));
    s.destroy();
  });
}

test("the norm does not drift", { skip }, async () => {
  const grid = qm.Grid2D.periodic({ n: 64, length: 20 });
  const V = Float64Array.from({ length: grid.size }, (_, q) => 0.05 * (grid.x[q >> 6] ** 2 + grid.y[q & 63] ** 2));
  const at = (x0, k0) => qm.packets.freeGaussian({ sigma0: 1.5, x0, k0 });
  const psi = grid.normalize(grid.product(at(-4, 2).psi(grid.x), at(1, 1).psi(grid.y)));
  const s = await webgpu.splitStep({ grid, V, dt: 0.01 }, { device });
  const drift = grid.norm(await s.step(psi, 2000)) ** 2 - 1;
  assert.ok(Math.abs(drift) < 1e-5, `norm² moved by ${drift}`); // with phases of one float it moves by 3e-4
  s.destroy();
});

test("the Aharonov-Bohm demo, start to end", { skip }, async () => {
  const demo = new DoubleSlit({ flux: 0.5 });
  const { grid, V, dt, start, stepper } = demo;
  const steps = 300; // through the slits
  const mask = stepper._loss.map((v) => Math.sqrt(1 - v));
  const A = qm.evolve2d.fluxTube({ grid, flux: -0.5, radius: 0.5, center: [-4.6, 0] });
  const s = await webgpu.splitStep({ grid, V, dt, mask, A }, { device });
  const want = stepper.step(start, steps);
  assert.ok(apart(want, await s.step(start, steps)) < 2e-5);
  s.destroy();
});

test("run by run, two at once, and from the buffer itself", { skip }, async () => {
  const { psi, options } = noisy([64, 32], { mask: true });
  const s = await webgpu.splitStep(options, { device });
  const [one, two] = await Promise.all([s.step(psi, 3), s.step(psi, 9)]);
  assert.ok(apart(qm.evolve2d.splitStep(options).step(psi, 3), one) < 1e-5);
  assert.ok(apart(qm.evolve2d.splitStep(options).step(psi, 9), two) < 1e-5);
  s.load(psi);
  for (let i = 0; i < 3; i++) s.run(3);
  await s.done();
  const data = await s.interleaved();
  assert.ok(data.every((v, i) => Math.abs(v - (i % 2 ? two.im : two.re)[i >> 1]) < 1e-5));
  assert.equal(s.device, device);
  assert.equal(s.wave.size, 8 * options.grid.size);
  assert.ok(s.wave.usage & GPUBufferUsage.STORAGE);
  s.destroy();
});

test("what the GPU cannot take goes to JavaScript", { skip }, async () => {
  const small = await webgpu.splitStep(noisy([8, 16]).options, { device });
  assert.deepEqual([small.on, small.why], ["cpu", "an axis has fewer than 16 points"]);
  const long = device.limits.maxComputeWorkgroupStorageSize / 4;
  const s = await webgpu.splitStep(noisy([16, long]).options, { device });
  assert.equal(s.on, "cpu");
  assert.match(s.why, /more than/);
});

// Dawn keeps Node alive for as long as a device is open.
test.after?.(() => device?.destroy());
if (skip) console.log(`# the tests on a GPU were left out: ${skip}`);
