// Grover's search, Shor's algorithm and the trapped-ion gate: what each demo says is what it does.
//
//     node tests/js/quantum-computing.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../demos/all.js";
import { Hunt } from "../../demos/grover.js";
import { IonGate, gateFor } from "../../demos/ion-gate.js";
import { defaults } from "../../demos/kit/define.js";
import { Run, randomFrom } from "../../demos/kit/run.js";
import { still, stillTime } from "../../demos/kit/still.js";
import { PARTS, Runs, baseFor, bases, chances, verdict } from "../../demos/shor.js";
import * as qm from "../../js/qmkit.js";

const NAMES = ["grover", "shor", "ion-gate"];
const settings = (name, more = {}) => ({ ...defaults(find(name)), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const size = ([re, im]) => re * re + im * im;

// --- what every demo owes the page ----------------------------------------------------------------------------------------------------
for (const name of NAMES) {
  const demo = find(name);
  test(`${name}: the same seed gives the same run, however its time is cut up`, () => {
    const [once, bits] = [new Run(demo, {}, { seed: 5 }), new Run(demo, {}, { seed: 5 })];
    const end = Math.min(name === "shor" ? 7.4 : 20.3, once.end);
    once.seek(end);
    for (let i = 1; i <= 37; i++) bits.seek((end * i) / 37);
    const round = (v) => JSON.stringify(v, (_, x) => (typeof x === "number" ? +x.toFixed(9) + 0 : x));
    assert.equal(round(once.frame), round(bits.frame));
  });
  test(`${name}: every choice and preset draws, says something and leaves no hole`, () => {
    const looks = [{}, ...Object.values(demo.presets)];
    for (const [key, p] of Object.entries(demo.params)) {
      if (key === "backend") continue; // backends.test.mjs has that
      if (p.kind === "choice") looks.push(...p.options.map(([value]) => ({ [key]: value })));
      else looks.push({ [key]: p.min }, { [key]: p.max });
    }
    for (const params of looks) {
      const run = new Run(demo, params, { seed: 2 });
      for (const share of [0, 0.3, 0.5, 0.75, 0.83, 1, 3.95]) {
        run.seek(share * (name === "shor" ? 1 : stillTime(demo, run.params)));
        const told = demo.tell(run.frame, run.params);
        const said = [told.story, told.key, ...told.figure, ...told.rows.flat()].filter((v) => v !== null && v !== undefined);
        for (const words of said) assert.ok(typeof words === "string" && !/NaN|undefined|Infinity|null/.test(words), `${JSON.stringify(params)}: ${words}`);
        assert.deepEqual(structuredClone(run.frame), run.frame, "a frame is plain data");
      }
    }
    for (const theme of ["dark", "light"]) {
      for (const [width, height] of [[1200, 560], [440, 260], [390, 500]]) {
        for (const picture of Object.keys(demo.pictures)) {
          for (const params of looks.slice(0, 4)) {
            const svg = still(demo, { params, theme, width, height, picture });
            assert.ok(svg.length > 700 && !/NaN|undefined|Infinity/.test(svg.replace(/base64,[^"]*/g, "")), `${picture} at ${width} × ${height}`);
            for (const [, x, y] of svg.matchAll(/<text x="([-\d.]+)" y="([-\d.]+)"/g)) assert.ok(+x >= -1 && +x <= width + 1 && +y >= 0 && +y <= height + 6, `words at ${x}, ${y}`);
          }
        }
      }
    }
  });
}

// --- Grover's search ----------------------------------------------------------------------------------------------------------------------
test("what is said of a look now agrees with its chance", () => {
  const demo = find("grover");
  for (const [items, marked] of [[16, 1], [16, 7], [64, 1], [1024, 1], [1024, 8]]) {
    const run = new Run(demo, { items, marked }, { seed: 3 });
    for (let k = 0; k <= 12 * run.frame.best; k++) {
      run.seek(k / 12);
      const { story } = demo.tell(run.frame, run.params);
      const { success } = run.frame;
      if (/most likely find a wrong one/.test(story)) assert.ok(success < 0.5, `${items}, ${marked}: ${success}`);
      if (/more likely than not/.test(story)) assert.ok(success >= 0.5 && success < run.frame.top, `${items}, ${marked}: ${success}`);
    }
  }
});
test("the columns hold a whole state at every moment, and the best moment is where it says", () => {
  for (const [items, marked] of [[16, 4], [64, 1], [256, 3], [1024, 1]]) {
    const run = new Hunt({ items, marked }, { random: randomFrom(items) });
    assert.equal(new Set(run.places).size, marked);
    let top = 0;
    for (let i = 0; i < 60; i++) {
      const f = run.frame();
      near(marked * size(f.marked) + (items - marked) * size(f.rest), 1, 1e-12);
      near(f.success, marked * size(f.marked), 1e-12);
      if (f.steps <= f.best + 1) top = Math.max(top, f.success);
      run.advance(0.5);
    }
    near(run.frame().top, top, 1e-9);
  }
  // One right place in four is found for certain after a single step.
  near(new Hunt({ items: 16, marked: 4 }).frame().top, 1, 1e-12);
  near(new Hunt({ items: 1024, marked: 1 }).frame().top, 0.99946, 1e-5);
});
test("the chart's curve runs through the state that is shown, between the steps too", () => {
  for (const time of [0.5, 0.8, 1.3, 2.7]) {
    const svg = still(find("grover"), { params: { items: 16, marked: 4 }, picture: "chart", time, width: 400, height: 120, theme: "dark" });
    const numbers = (d) => [...d.matchAll(/[ML](-?[\d.]+) (-?[\d.]+)/g)].map((m) => [+m[1], +m[2]]);
    const [curve] = [...svg.matchAll(/<path d="([^"]*)" fill="none"/g)].map((m) => numbers(m[1])).sort((a, b) => b.length - a.length);
    const [, tip] = numbers([...svg.matchAll(/<path d="([^"]*)" fill="none"/g)].at(-1)[1]); // the line up to the present chance
    const i = curve.findIndex(([x]) => x >= tip[0] - 1e-9);
    const [a, b] = [curve[Math.max(i - 1, 0)], curve[i]];
    const s = b[0] === a[0] ? 0 : (tip[0] - a[0]) / (b[0] - a[0]);
    near(a[1] + s * (b[1] - a[1]), tip[1], 0.6, `after ${time} steps`);
  }
});
test("looks find what they should as often as they should, and each one ends its search", () => {
  const run = new Hunt({ items: 64, marked: 2 }, { random: randomFrom(9) });
  let wanted = 0;
  for (let i = 0; i < 3000; i++) {
    run.advance(i % 7);
    wanted += run.frame().success;
    run.look();
    const { found } = run.frame();
    assert.equal(found.hit, run.places.includes(found.place));
    assert.ok(found.place >= 0 && found.place < 64);
    run.look(); // nothing more to see until the next search
    assert.equal(run.looks, i + 1);
    run.advance(run.start - run.t);
    assert.deepEqual([run.frame().found, run.frame().steps], [null, 0]);
  }
  near(run.hits, wanted, 4 * Math.sqrt(3000 / 4));
});

// --- Shor's algorithm -------------------------------------------------------------------------------------------------------------------------
test("a run splits its number as often as the exact chances say", () => {
  for (const [modulus, base] of [[15, 7], [21, 2], [21, 4], [35, 1]]) {
    const run = new Runs({ modulus, base }, { random: randomFrom(4) });
    const n = 1500;
    run.advance(n);
    const all = chances(modulus);
    const chance = base === 1 ? all.reduce((s, v) => s + v.chance, 0) / all.length : all.find((v) => v.base === base).chance;
    assert.equal(run.done, n);
    near(run.hits / n, chance, 3.5 * Math.sqrt((chance * (1 - chance)) / n), `${modulus} with ${base}`);
  }
  near(chances(15).find((v) => v.base === 7).chance, 0.5, 1e-12);
});
test("the bases, the factors and the reasons are right", () => {
  assert.deepEqual(bases(15), [2, 4, 7, 8, 11, 13]);
  assert.deepEqual([1, 2, 3, 6, 89].map((base) => baseFor({ modulus: 21, base })), [null, 2, 4, 8, 19]);
  for (const modulus of [15, 21, 35, 55, 91]) {
    const run = new Runs({ modulus, base: 1 }, { random: randomFrom(modulus) });
    const seen = new Set();
    for (let i = 0; i < 150; i++) {
      const f = run.frame();
      const why = verdict(f);
      seen.add(why);
      let r = 1;
      for (let v = f.base; v !== 1; v = (v * f.base) % modulus) r++;
      assert.equal(f.period, r);
      if (f.factors.length) assert.equal(f.factors[0] * f.factors[1], modulus);
      else if (f.read === r && r % 2 === 0) assert.equal(why, "minus");
      if (why === "missed") assert.notEqual(f.read, r);
      run.advance(1);
    }
    assert.ok(seen.has("factors") && seen.size > 1, `${modulus}: ${[...seen]}`);
  }
  const order = Object.values(PARTS);
  assert.deepEqual(order, order.toSorted((a, b) => a - b));
});
test("the readings pile up where the closed form has its peaks", () => {
  const run = new Runs({ modulus: 21, base: 2 }, { random: randomFrom(6) });
  run.advance(300);
  const p = qm.shor.register({ period: 6, qubits: 9 }).probabilities();
  const close = (c) => Math.min(...[0, 1, 2, 3, 4, 5, 6].map((s) => Math.abs(c - (s * 512) / 6))) < 1;
  const share = p.reduce((s, v, c) => s + (close(c) ? v : 0), 0);
  near(run.earlier[2].filter(close).length / 300, share, 0.09);
});

// --- the trapped-ion gate -----------------------------------------------------------------------------------------------------------------------
test("a closed loop entangles the ions however warm they are, and an open or a noisy one does not", () => {
  const end = (more) => {
    const run = new IonGate(settings("ion-gate", more));
    run.seek(run.end);
    return run.frame();
  };
  for (const loops of [1, 3, 5]) {
    for (const warm of [0, 10]) near(end({ loops, warm }).fidelity, 1, 1e-12);
    near(end({ loops }).phase, Math.PI / 2, 1e-12);
    near(1 - end({ loops, heating: 100 }).fidelity, (100e-6 * 100 * Math.sqrt(loops)) / (2 * loops), 1e-4, "the rate times the time over twice the loops,");
  }
  assert.ok(end({ off: 1.5, warm: 6 }).fidelity < end({ off: 1.5 }).fidelity - 0.1);
  assert.equal(gateFor(settings("ion-gate")).time.toFixed(6), "100.000000");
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
