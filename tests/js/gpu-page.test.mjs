// The benchmark page, demos/gpu, run without a browser: page.mjs stands in for the DOM. JavaScript always runs. The WebAssembly does
// where tools/build_wasm.sh demos/gpu/wasm has made it, and WebGPU where the npm package `webgpu` is there, as for webgpu.test.mjs.
// QMKIT_STRICT=1 makes missing WebAssembly a failure, and WEBGPU_MODULE missing WebGPU. Node has no WebGL 2, so here that is only seen
// to be missing.
//
//     tools/build_wasm.sh demos/gpu/wasm && node tests/js/gpu-page.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { existsSync, readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import * as qm from "../../js/qmkit.js";
import { demos } from "../../demos/all.js";
import { $, parse } from "./page.mjs";
import { backends } from "../../demos/gpu/backends.js";
import { compare, exact, fluidBox, play, slits, timeGrid, timeKernel } from "../../demos/gpu/bench.js";
import { apart, kernels } from "../../demos/gpu/kernels.js";
import { begin, ms, small, sumUp } from "../../demos/gpu/page.js";

let gpu = null;
try {
  const { create, globals } = await import(process.env.WEBGPU_MODULE ?? "webgpu");
  Object.assign(globalThis, globals);
  globalThis.gpu = gpu = create([]); // Dawn's bindings crash if this is ever collected
  if (!(await gpu.requestAdapter())) throw new Error("there is no graphics card, not even a software one");
} catch (why) {
  // No package, or no driver: those tests are skipped, unless the package was named, as tests.yml does.
  gpu = null;
  if (process.env.WEBGPU_MODULE) throw why;
}
const at = (path) => fileURLToPath(new URL(path, import.meta.url));
const file = (name) => async () => readFileSync(at(`../../demos/gpu/wasm/${name}`));
const files = { library: file("qmkit.wasm"), plain: file("stepper.wasm"), simd: file("stepper-simd.wasm") };
const built = ["qmkit", "stepper", "stepper-simd"].every((name) => existsSync(at(`../../demos/gpu/wasm/${name}.wasm`)));
if (process.env.QMKIT_STRICT && !built) throw new Error("no WebAssembly: run tools/build_wasm.sh demos/gpu/wasm");
const gone = async () => { throw new Error("it is not on this copy of the site"); };
const none = { library: gone, plain: gone, simd: gone };

const html = readFileSync(at("../../demos/gpu/index.html"), "utf8");
const said = (id) => $(id).textContent;
const words = (id) => {
  const all = (e) => [e.textContent, ...e.children.flatMap(all)];
  return all($(id)).join(" ");
};
/** Opens the page, presses its button and waits for the end. */
async function checked(options) {
  parse(html.replace(/<style>[\s\S]*?<\/style>/, ""));
  const copied = [];
  Object.defineProperty(globalThis, "navigator", { value: { userAgent: "a test", hardwareConcurrency: 4, clipboard: { writeText: async (text) => copied.push(text) } }, configurable: true });
  assert.ok("disabled" in $("go").attributes);
  const found = await begin({ sizes: [16, 32], go: 2, short: { steps: 6 }, canvas: null, ...options });
  assert.equal($("go").disabled, false);
  assert.equal($("demos").children.length, 3);
  assert.equal($("sizes").children.length, 2);
  assert.match(words("sizes"), /not timed yet/);
  assert.ok(document.querySelector("canvas").context.put.data.some((v, i) => i % 4 < 3 && v > 60), "a wave shows");
  $("go").click();
  assert.equal($("go").disabled, true, "one run at a time");
  while ($("go").disabled) await new Promise((r) => setTimeout(r, 20));
  assert.equal($("out").hidden, false);
  assert.doesNotMatch(words("sizes") + words("others") + words("demos") + words("errors"), /not (timed|run) yet|could not run|NaN|undefined/);
  $("device").value = "my tablet";
  $("device").fire("input");
  assert.match(said("text"), /^QMKit benchmark, \d{4}-\d\d-\d\d, my tablet\na test\nprocessor threads: 4 \| /);
  assert.doesNotMatch(said("text"), /NaN|undefined/);
  $("copy").click();
  await new Promise((r) => setTimeout(r, 0));
  assert.deepEqual(copied, [said("text")]);
  assert.equal(said("said"), "Copied.");
  return found;
}

test("numbers read as people write them", () => {
  assert.deepEqual([123.4, 12.34, 1.234, 0.0123, 0.00987].map(ms), ["123 ms", "12.3 ms", "1.23 ms", "0.012 ms", "0.0099 ms"]);
  assert.deepEqual([0, 9.2e-6, -3e-7, 9.99e-6, 0.5, 12].map(small), ["0", "9.2 × 10⁻⁶", "−3.0 × 10⁻⁷", "1.0 × 10⁻⁵", "5.0 × 10⁻¹", "1.2 × 10¹"]);
});

test("the summary names the fastest of each kind", () => {
  const list = [["js", "CPU"], ["kept", "CPU"], ["simd", "CPU"], ["webgl", "GPU"], ["webgpu", "GPU"]].map(([id, on]) => ({ id, name: id, on }));
  const played = new Map([["js", 4], ["kept", 3], ["simd", 2], ["webgl", 8]].map(([id, picture]) => [`${id} slit`, { picture }]).concat([["webgpu slit", { failed: "could not run" }]]));
  assert.deepEqual(sumUp(list, played), { now: 4, CPU: { name: "simd", times: 2, picture: 2 }, GPU: { name: "webgl", times: 0.5, picture: 8 } });
  assert.equal(sumUp(list, new Map()), null);
  assert.deepEqual(sumUp(list, new Map([["js slit", { picture: 4 }]])), { now: 4, CPU: null, GPU: null });
});

for (const [what, given] of [["no WebGPU", null], ["WebGPU and no graphics card", { requestAdapter: async () => null }], ["WebGPU that fails", { requestAdapter: async () => { throw new Error("out of order"); } }]]) {
  test(`${what}, and nothing else either: it says so, and times JavaScript`, async () => {
    await checked({ gpu: given, files: none });
    assert.match(said("webgpu"), { "no WebGPU": /not in this browser/ }[what] ?? /no graphics card|out of order/);
    assert.match(said("webgl"), /no WebGL 2/);
    assert.match(said("wasm"), /not on this copy of the site/);
    assert.match(said("what"), /in JavaScript, and nothing here is faster/);
    assert.equal(said("best-cpu"), "nothing else ran");
    assert.match(said("text"), /\njs: \S+ \| \S+ \| \S+\n/);
    assert.equal(said("text").match(/^not here: /gm).length, 5);
  });
}

test("every backend that is here ends with JavaScript's wave", { skip: built || gpu ? false : "there is neither WebAssembly nor WebGPU here" }, async () => {
  const { list, device } = await backends({ gpu, canvas: null, files: built ? files : none });
  const here = list.filter((b) => !b.why).map((b) => b.id);
  assert.deepEqual(here, ["js", ...(built ? ["wasm", "kept", "simd"] : []), ...(gpu ? ["webgpu"] : [])]);
  for (const demo of [slits(), slits(0.5), fluidBox()]) {
    if (!demo.loop) demo.steps = 301; // through the slits, and an odd number, so that the last picture has one step
    else {
      demo.steps = 81;
      // The loop does what it is there for, and the vortices stay.
      const { grid } = demo.options;
      const gas = qm.fluid.gas({ grid });
      const parts = async (steps, change = {}) => {
        const { wave } = await play(list[0], { ...demo, ...change, steps });
        const psi = { re: Float64Array.from({ length: grid.size }, (_, q) => wave[2 * q]), im: Float64Array.from({ length: grid.size }, (_, q) => wave[2 * q + 1]) };
        const sound = gas.spectra(psi).sound.reduce((a, b) => a + b);
        return [sound, gas.vortices(psi, { inside: demo.options.V.map((v) => Number(v < 0.05)) }).length];
      };
      const [[calmed, left], [loud, there]] = [await parts(160), await parts(160, { loop: null })];
      assert.ok(calmed < 0.75 * loud && left === there && left > 40, `sound ${calmed} against ${loud}, vortices ${left} and ${there}`);
    }
    let right = null;
    for (const b of list.filter((v) => !v.why)) {
      const got = await play(b, demo);
      if (!right) {
        if (!demo.loop) {
          const { re } = qm.evolve2d.splitStep(demo.options).step(demo.psi, demo.steps);
          assert.ok(re.every((v, q) => Math.abs(v - got.wave[2 * q]) < 1e-6 * demo.peak), "two steps at a time are the same as all at once");
        }
        right = got;
      }
      const c = compare(demo, right, got);
      const [wave, rest] = b.digits === "double" ? [1e-7, 1e-10] : [2e-5, 4e-5];
      assert.ok(c.wave < wave && c.clicks < rest && Math.abs(c.kept) < (b.digits === "double" ? 1e-7 : 1e-5), `${b.name}: ${JSON.stringify(c)}`);
      assert.ok(got.picture > 0);
    }
  }
  for (const b of list.filter((v) => !v.why)) {
    assert.ok((await exact(b)) < (b.digits === "double" ? 1e-7 : 1e-5), b.name);
    const t = await timeGrid(b, 32, { go: 2 });
    assert.ok(t.step > 0 && t.picture > 0 && (b.on === "GPU" ? t.onCard > 0 : t.onCard === null), b.name);
  }
  device?.destroy(); // or it keeps Node alive
});

test("the other demos' calculations come out the same in Rust", { skip: built ? false : "there is no WebAssembly here" }, async () => {
  const { rust } = await backends({ gpu: null, canvas: null, files });
  const known = new Set(demos.flatMap((d) => [d.title, d.tab]));
  for (const k of kernels) {
    for (const name of k.demos.split(", ")) assert.ok(known.has(name), `no demo is called ${name}`);
    const [a, b] = [qm, rust].map((library) => k.open(library)());
    assert.ok(apart(a, b) < 1e-9, `${k.name}: ${apart(a, b)}`);
    assert.ok(apart(a, a) === 0);
  }
  const [js, other] = await timeKernel(kernels[1], [qm, { Grid: null }], { go: 2 });
  assert.ok(js.ms > 0 && js.off === 0 && /^could not run/.test(other.failed));
  assert.equal(apart(2, 1), 0.5);
});

test("a wrong wave does not pass for the right one", async () => {
  const demo = { ...slits(), steps: 4 };
  const { list } = await backends({ gpu: null, canvas: null, files: none });
  const right = await play(list[0], demo);
  const wrong = { ...right, wave: right.wave.map((v) => 1.01 * v), taken: right.taken.map((v) => 0.5 * v) };
  const c = compare(demo, right, wrong);
  assert.ok(Math.abs(c.wave - 0.01) < 1e-4 && Math.abs(c.clicks - 0.5) < 1e-9 && Math.abs(c.kept - 0.0201) < 1e-3, JSON.stringify(c));
});

test("the whole page, with all there is", { skip: built || gpu ? false : "there is neither WebAssembly nor WebGPU here" }, async () => {
  const { device } = await checked({ gpu, files: built ? files : none });
  if (built) {
    assert.equal(said("wasm"), "yes, with SIMD");
    assert.match(said("best-cpu"), /^Rust, .* ms, /);
    assert.match(said("text"), /\nsimd: \S+ \| \S+ \| none\n/);
  }
  if (gpu) {
    assert.match(said("webgpu"), /^yes/);
    assert.match(said("best-gpu"), /^WebGPU: /);
    assert.match(words("sizes"), /WebGPU, drawn on the card/);
    $("pictures").checked = false;
    $("steps").checked = true;
    $("steps").fire("change");
    assert.doesNotMatch(words("sizes"), /drawn on the card/);
  }
  device?.destroy();
});
