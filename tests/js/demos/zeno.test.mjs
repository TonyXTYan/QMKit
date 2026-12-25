// The Zeno effect: what the demo says is what it does.
//
//     node tests/js/demos/zeno.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { ATOMS, Watched, staying } from "../../../demos/zeno.js";

const settings = (more = {}) => ({ ...defaults(find("zeno")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);

test("atoms that never left follow the closed form, and so do those that came back", () => {
  for (const more of [{ looks: 1 }, { looks: 8 }, { looks: 100 }, { kind: "decay", looks: 5 }, { kind: "decay", looks: 6, width: 1, detuning: 6 }]) {
    const run = new Watched(settings(more), { random: randomFrom(9) });
    run.advance(25);
    const f = run.frame();
    const [it] = f.tally;
    assert.equal(it.atoms, 25 * ATOMS);
    near(it.value, f.expected, 4 * it.error, JSON.stringify(more));
    if (f.back !== null) near(it.back, f.back, 4 * Math.sqrt(0.25 / it.atoms));
    else near(it.back, it.value, 1e-12, "a decayed atom does not come back:");
  }
  near(staying(settings())(1 / 8) ** 8, Math.cos(Math.PI / 16) ** 16, 1e-12);
});
test("the presets show what they are called", () => {
  const { presets } = find("zeno");
  const frame = (p) => new Watched(settings(p)).frame();
  assert.ok(frame(presets["Freeze it"]).expected > 0.97);
  const short = frame(presets["Short memory"]);
  near(short.expected, short.alone, 0.05);
  const fast = frame(presets["Speed it up"]);
  assert.ok(fast.expected < fast.alone - 0.05);
  assert.match(find("zeno").tell(short, settings(presets["Short memory"])).story, /next to nothing/);
  assert.match(find("zeno").tell(fast, settings(presets["Speed it up"])).story, /anti-Zeno/);
  const slow = frame({ kind: "decay", looks: 100, width: 2 });
  assert.ok(slow.expected > slow.alone + 0.4);
});
test("another number of looks keeps what was found, and another atom does not", () => {
  const run = new Run(find("zeno"), {}, { seed: 3 });
  run.advance(1.4);
  assert.equal(run.set({ looks: 20 }), "kept");
  assert.equal(run.t, 2);
  run.advance(1.2);
  assert.deepEqual(run.frame.tally.map((r) => [r.looks, r.atoms]), [[8, ATOMS], [20, ATOMS]]);
  assert.equal(run.set({ miss: 100 }), "fresh", "a detector that misses is another experiment");
  assert.equal(run.frame.tally.length, 0);
  run.advance(1.2);
  assert.equal(run.set({ kind: "decay" }), "fresh");
  assert.equal(run.frame.tally.length, 0);
});

test("looks that see nothing: the closed form is the mean over which of them work, and with none that works there is one look", () => {
  for (const kind of ["driven", "decay"]) {
    const params = { ...defaults(find("zeno")), kind, looks: 6, width: 1, detuning: 2, miss: 35, atoms: 6400 };
    const stay = staying(params);
    // Every way in which five looks can fail or work, and the sixth that always works.
    let [never, back] = [0, 0];
    for (let ways = 0; ways < 32; ways++) {
      let [chance, left, turned, last] = [1, 1, 1, 0];
      for (let k = 1; k <= 6; k++) {
        const works = k === 6 || (ways >> (k - 1)) & 1;
        if (k < 6) chance *= works ? 0.65 : 0.35;
        if (!works) continue;
        left *= stay((k - last) / 6);
        turned *= Math.cos((Math.PI * (k - last)) / 6);
        last = k;
      }
      never += chance * left;
      back += (chance * (1 + turned)) / 2;
    }
    const it = new Watched(params, { random: randomFrom(5) });
    near(it.frame().expected, never, 1e-12, kind);
    if (kind === "driven") near(it.frame().back, back, 1e-12, "returns included");
    it.advance(20.5);
    const { value, error } = it.frame().tally.find((r) => r.looks === 6);
    near(value, never, 5 * error, "counted");
  }
  const blind = new Watched({ ...defaults(find("zeno")), kind: "decay", looks: 40, miss: 100 }, { random: randomFrom(1) }).frame();
  near(blind.expected, blind.alone, 1e-12);
});

test("the chart counts looks that fail for every number of looks, whichever is set", () => {
  const ends = (looks, miss) => new Watched({ ...defaults(find("zeno")), looks, miss }).frame().ends;
  for (const miss of [0, 40, 100]) assert.deepEqual(ends(1, miss), ends(2, miss));
  for (const [, left] of ends(1, 100)) near(left, 0, 1e-12, "only the last look works, and finds every atom gone");
});
