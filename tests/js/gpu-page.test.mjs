// The page "GPU check", demos/gpu, run without a browser: page.mjs stands in for the DOM. With no WebGPU it has to say so and time
// JavaScript. Where the npm package `webgpu` is there, as for webgpu.test.mjs, it is run against that too.
//
//     node tests/js/gpu-page.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { fileURLToPath } from "node:url";
import { $, parse } from "./page.mjs";
import { begin, largest, ms, small } from "../../demos/gpu/page.js";

let gpu = null;
try {
  const { create, globals } = await import(process.env.WEBGPU_MODULE ?? "webgpu");
  Object.assign(globalThis, globals);
  globalThis.gpu = gpu = create([]); // Dawn's bindings crash if this is ever collected
  if (!(await gpu.requestAdapter())) throw new Error("there is no graphics card, not even a software one");
} catch (why) {
  // No package, or no driver: that test is skipped, unless the package was named, as tests.yml does.
  gpu = null;
  if (process.env.WEBGPU_MODULE) throw why;
}

const html = readFileSync(fileURLToPath(new URL("../../demos/gpu/index.html", import.meta.url)), "utf8");
const said = (id) => $(id).textContent;
async function checked(options) {
  parse(html.replace(/<style>[\s\S]*?<\/style>/, ""));
  const copied = [];
  Object.defineProperty(globalThis, "navigator", { value: { userAgent: "a test", clipboard: { writeText: async (text) => copied.push(text) } }, configurable: true });
  assert.ok("disabled" in $("go").attributes);
  const device = await begin({ sizes: [16, 32], go: 2, ...options });
  assert.equal($("go").disabled, false);
  assert.equal($("sizes").children.length, 2);
  assert.ok(document.querySelector("canvas").context.put.data.some((v, i) => i % 4 < 3 && v > 60), "a wave shows");
  $("go").click();
  assert.equal($("go").disabled, true, "one check at a time");
  while ($("go").disabled) await new Promise((r) => setTimeout(r, 20));
  assert.equal($("out").hidden, false);
  $("copy").click();
  await new Promise((r) => setTimeout(r, 0));
  assert.deepEqual(copied, [said("text")]);
  assert.equal(said("said"), "Copied.");
  return device;
}

test("numbers read as people write them", () => {
  assert.deepEqual([123.4, 12.34, 1.234, 0.0123, 0.00987].map(ms), ["123 ms", "12.3 ms", "1.23 ms", "0.012 ms", "0.0099 ms"]);
  assert.deepEqual([0, 9.2e-6, -3e-7, 9.99e-6, 0.5, 12].map(small), ["0", "9.2 × 10⁻⁶", "−3.0 × 10⁻⁷", "1.0 × 10⁻⁵", "5.0 × 10⁻¹", "1.2 × 10¹"]);
});

test("the largest grid is one the stepper takes", () => {
  const limits = (line, buffer, binding = buffer) => ({ maxComputeWorkgroupStorageSize: line, maxStorageBufferBindingSize: binding, maxBufferSize: buffer });
  assert.equal(largest(limits(16384, 2 ** 30)), 2048);
  assert.equal(largest(limits(49152, 2 ** 30)), 4096); // 6144 points would fit in a line
  assert.equal(largest(limits(65536, 2 ** 28)), 4096);
  assert.equal(largest(limits(65536, 2 ** 30, 2 ** 27)), 2048);
});

for (const [what, given] of [["no WebGPU", undefined], ["WebGPU and no graphics card", { requestAdapter: async () => null }], ["WebGPU that fails", { requestAdapter: async () => { throw new Error("out of order"); } }]]) {
  test(`${what}: it says so, and times JavaScript`, async () => {
    await checked({ gpu: given });
    assert.match(said("webgpu"), { undefined: /not in this browser/ }[given] ?? /no graphics card|out of order/);
    assert.equal(said("uses"), "in JavaScript");
    assert.match(said("what"), /32 × 32 in JavaScript/);
    assert.equal(said("live-gpu"), "no graphics card");
    assert.equal(said("live-js"), "32 × 32 or more");
    assert.equal(said("same"), "nothing to compare");
    assert.equal($("compared").hidden, true);
    assert.match(said("text"), /\n16: \S+ \| none \| none\n32: \S+ \| none \| none$/);
  });
}

test("with WebGPU it times and compares both", { skip: gpu ? false : "no WebGPU here: see webgpu.test.mjs" }, async () => {
  const device = await checked({ gpu });
  assert.equal(said("webgpu"), "yes");
  assert.match(said("most"), /^\d+ × \d+$/);
  assert.match(said("times"), /^[\d.]+×$/);
  assert.match(said("same"), /^yes, to \d/);
  assert.ok(!$("compared").hidden);
  assert.match(said("slit-far"), /× 10⁻[⁵⁶]$/);
  assert.match(said("ab-far"), /× 10⁻[⁵⁶]$/);
  assert.match(said("text"), /\n32: \S+ \| [\d.e-]+ \| [\d.e-]+\ndouble slit, 920 steps: .*\nAharonov-Bohm, 920 steps: /);
  device.destroy(); // or it keeps Node alive
});
