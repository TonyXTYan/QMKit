// How much work a frame of each lab takes, in JavaScript and with the settings that it opens with. A change that makes a lab much slower fails here, which no picture shows. tools/pages/pace.mjs says what is
// counted, and how the speed of this computer is kept out of it.
//
//     node tests/js/pace.test.mjs     by itself, because other work beside it takes time too

import { test } from "node:test";
import assert from "node:assert/strict";
import { demos } from "../../demos/all.js";
import { Run } from "../../demos/kit/run.js";
import { pace, tooSlow } from "../../tools/pages/pace.mjs";

test("no lab takes longer for a frame than a slow computer has", () => {
  const all = pace(demos, Run);
  console.log(all.slice(0, 8).map(({ name, work, limit }) => `${name} ${work.toFixed(1)} of ${limit}`).join(", "));
  assert.deepEqual(tooSlow(all), []);
});
