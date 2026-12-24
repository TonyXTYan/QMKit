// The trapped-ion gate: what the demo says is what it does.
//
//     node tests/js/demos/ion-gate.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { IonGate, gateFor } from "../../../demos/ion-gate.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run } from "../../../demos/kit/run.js";

const settings = (more = {}) => ({ ...defaults(find("ion-gate")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);

test("a closed loop entangles the ions however warm they are, and an open or a noisy one does not", () => {
  const end = (more) => {
    const run = new IonGate(settings(more));
    run.seek(run.end);
    return run.frame();
  };
  for (const loops of [1, 3, 5]) {
    for (const warm of [0, 10]) near(end({ loops, warm }).fidelity, 1, 1e-12);
    near(end({ loops }).phase, Math.PI / 2, 1e-12);
    near(1 - end({ loops, heating: 100 }).fidelity, (100e-6 * 100 * Math.sqrt(loops)) / (2 * loops), 1e-4, "the rate times the time over twice the loops,");
  }
  assert.ok(end({ off: 1.5, warm: 6 }).fidelity < end({ off: 1.5 }).fidelity - 0.1);
  assert.equal(gateFor(settings()).time.toFixed(6), "100.000000");
});
test("the settings can change while the gate runs, and the drawn path ends at the patch", () => {
  const run = new Run(find("ion-gate"), {}, { seed: 1 });
  run.seek(60);
  assert.equal(run.set({ warm: 4, off: -4 }), "kept");
  assert.equal(run.t, 60);
  const f = run.frame;
  f.path.at(-1).forEach((v, i) => near(v, f.alpha[i], 1e-12));
  near(f.both0 + f.both1 + f.odd, 1, 1e-12);
  assert.deepEqual(f.curves.length, 161);
});
