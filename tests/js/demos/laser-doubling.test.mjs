// Build a laser, with a crystal behind it that doubles the light: against published crystals, against limits, and on the bench.
//
//     node tests/js/demos/laser-doubling.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { themes } from "../../../demos/kit/style.js";
import { cut, double, doubleBeam, focusing, given, matchPeriod } from "../../../js/crystals.js";
import { Bench, advice } from "../../../demos/laser.js";
import { run, still } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { doubled, overPulse, poledFor, reaches, together } from "../../../demos/parts/doubling.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const alike = (a, b, share, words) => near(a / b, 1, share, words);
const { demo } = run("laser");
const own = defaults(demo);
const set = (name, more = {}) => ({ ...own, ...demo.presets[name], ...more });
const [GREEN, PULSES] = ["Green light from Nd:YAG", "Green pulses, half of the light"];
const bench = (params, seconds = 5) => {
  const it = new Bench(params, { random: randomFrom(2) });
  for (let i = 0; i < seconds * 10; i++) it.advance(0.1);
  return it;
};
const BASE = { crystal: "ktp", made: 1064, oven: 40, length: 0.01, waist: 30e-6, lambda: 1064, power: 1 };

test("a focus: Boyd and Kleinman's best, and a wide beam's sin²x/x²", () => {
  let best = [0];
  for (let a = 2.4; a < 3.3; a += 0.02) for (let b = 0.4; b < 0.75; b += 0.01) if (focusing(a, b) > best[0]) best = [focusing(a, b), a, b];
  near(best[0], 1.068, 1e-3);
  near(best[1], 2.84, 0.05);
  near(best[2], 0.573, 0.02);
  for (const x of [0, 0.7, 2, 4]) near(focusing(1e-3, x / 1e-3) / 1e-3, x ? (Math.sin(x) / x) ** 2 : 1, 1e-3, `${x}:`);
  for (const a of [0.1, 1, 10]) for (const b of [-2, 0, 0.5, 3]) assert.ok(focusing(a, b) <= a && focusing(a, b) >= 0);
});
test("a round beam that is used up, and a wide one against the coupled equations", () => {
  near(given(0.0009999), given(0.0010001), 3e-7);
  assert.ok(given(1e-6) / 1e-6 > 0.99999 && given(1e4) < 1 && given(1e4) > 0.98);
  const it = cut({ crystal: "ktp", type: "0", period: matchPeriod({ crystal: "ktp", type: "0" }, { pump: 0.532 }) });
  const [length, waist, power] = [5000, 400, 4e4];
  // Ring by ring, each a plane wave of its own strength
  let sum = 0;
  for (let i = 0; i < 200; i++) sum += double(it, { fundamental: 1.064, length, intensity: (((i + 0.5) / 200) * 2 * power) / (Math.PI * (waist * 1e-4) ** 2) }) / 200;
  const beam = doubleBeam(it, { fundamental: 1.064, length, waist, power });
  assert.ok(sum > 0.2);
  alike(beam.share, sum, 1e-3);
});
test("poled KTP of Eismann and others: 1.53% a watt with their strength, 1.13% measured", () => {
  const best = (more) => {
    let most = 0;
    for (let temperature = 61; temperature < 64; temperature += 0.2) most = Math.max(most, doubleBeam(cut({ crystal: "ktp", type: "0", period: 17.61, temperature }), { fundamental: 1.342, length: 17250, waist: 27, power: 1, ...more }).weak);
    return most;
  };
  alike(best({ d: (16.9 * 2) / Math.PI }), 0.0153, 0.02);
  alike(best({}), 0.0113, 0.04);
});
test("pulses: in step nothing is lost, far out of step it goes as 3/q, and a sweep of colour makes it worse", () => {
  assert.equal(together(0), 1);
  let was = 1;
  for (const q of [0.2, 1, 3, 10, 40]) { const now = together(q); assert.ok(now < was && now > 0); was = now; }
  alike(together(80), 3 / 80, 0.03);
  assert.ok(together(3, 2) < together(3));
  alike(overPulse(1e-5) / 1e-5, 2 / 3, 1e-3);
  assert.ok(overPulse(50) > 0.7 && overPulse(50) < 1);
});
test("the crystal: made for one colour, tuned by its oven, and none for light beyond what was measured", () => {
  near(poledFor("ktp", 1064), 9, 0.05, "KTP that doubles 1064 nm has stripes of 9 µm");
  const it = doubled(BASE);
  near(it.lambda, 532, 1e-9);
  near(it.power + it.left, 1, 1e-12);
  assert.ok(it.best < 40 && it.best > 37, "a focus moves the best temperature");
  assert.ok(it.at(it.best) > it.at(it.best - 0.5) && it.at(it.best) > it.at(it.best + 0.5));
  const wide = doubled({ ...BASE, waist: 300e-6 });
  near(wide.best, 40, 0.05);
  near(wide.at(wide.best + wide.width / 2) / wide.at(wide.best), 0.5, 0.02, "half as much at half the width");
  alike(doubled({ ...BASE, power: 2e-3 }).power / doubled({ ...BASE, power: 1e-3 }).power, 4, 1e-3, "twice the power gives four times");
  assert.equal(doubled({ ...BASE, lambda: 780 }), null);
  assert.ok(reaches("ktp", 860) && !reaches("ktp", 859) && !reaches("mgln", 900));
});
test("on the bench: green light, its oven, and pulses that double much better", () => {
  const f = bench(set(GREEN)).frame();
  near(f.green.lambda, 532.1, 0.01);
  assert.ok(f.green.power > 0.05 && f.green.power < 0.07);
  assert.equal(f.graph, "double");
  assert.ok(f.parts.some((it) => it.name === "double"));
  assert.match(advice(f, set(GREEN)), /In step/);
  const warm = set(GREEN, { oven: 45 });
  const off = bench(warm).frame();
  assert.ok(off.green.power < f.green.power / 20);
  assert.match(advice(off, warm), /model peaks at 38\.6 °C; that is not a calibrated temperature/);
  const pulsed = bench(set(PULSES), 6).frame();
  assert.ok(pulsed.green.power / pulsed.out > 0.5);
  near(pulsed.green.power + pulsed.green.left, pulsed.out, 1e-9);
});
test("a Q-switched laser doubles what its pulses hold, not what it would give without the switch", () => {
  for (const rate of [1, 10, 50]) {
    const f = bench(set(PULSES, { rate }), 6).frame();
    near(f.out, f.pulse.energy * rate * 1000, 1e-9);
    near(f.green.power + f.green.left, f.out, 1e-9);
    assert.ok(f.out < f.power);
  }
  const plain = bench(set("Q-switched Nd:YAG"), 6).frame();
  near(plain.out, plain.pulse.energy * plain.pulse.rate, 1e-9);
});
test("what it cannot do is said, and an amplifier before it helps", () => {
  const say = (p) => { const f = bench(p).frame(); return [f, advice(f, p)]; };
  assert.match(say(set("Ti:sapphire frequency comb", { double: "ktp", graph: "double" }))[1], /octave fibre/);
  assert.match(say(set("Ti:sapphire, tuned by a filter", { double: "ktp", graph: "double" }))[1], /lies outside/);
  assert.match(say(set(GREEN, { made: 1150 }))[1], /At no temperature/);
  const lone = set("Gain chip and grating, at 1083 nm", { double: "ktp", graph: "double" });
  const [weak] = say(lone);
  const [strong] = say({ ...lone, amp: "fibre" });
  assert.ok(strong.green.power > 100 * weak.green.power);
  assert.equal(bench(set("Plain laser diode", { double: "ktp" })).frame().green, null, "and none at 780 nm");
});
test("the graph stays put while the oven moves, and shows all of its range where no temperature fits", () => {
  for (const more of [{ made: 1150 }, {}]) {
    const it = bench(set(GREEN, { ...more, oven: 40 }));
    const range = ({ curve }) => [curve[0][0], curve.at(-1)[0]];
    const was = range(it.frame().green);
    it.set(set(GREEN, { ...more, oven: 150 }), ["oven"]);
    const now = it.frame().green;
    assert.deepEqual(range(now), was);
    assert.equal(now.best === null, Boolean(more.made));
    if (more.made) {
      assert.ok(was[0] <= 40 && was[1] >= 150);
      const [t, power] = now.curve.reduce((a, b) => (Math.abs(b[0] - 150) < Math.abs(a[0] - 150) ? b : a));
      assert.ok(Math.abs(t - 150) < 1 && Math.abs(power - now.power) <= Math.max(...now.curve.map((r) => r[1])));
    }
  }
});
test("the picture has its words and nothing that is no number", () => {
  for (const params of [demo.presets[GREEN], demo.presets[PULSES], { ...demo.presets[GREEN], pump: 0.1 }]) {
    for (const [width, height] of [[960, 640], [360, 640]]) {
      const svg = still(demo, { width, height, time: 6, params });
      assert.doesNotMatch(svg, /NaN|undefined/);
      assert.match(svg, /Doubled light/);
    }
  }
});

test("the doubled-light readout and chart use the green theme accent", () => {
  for (const theme of ["light", "dark"]) {
    const green = themes[theme].apart[2];
    for (const name of [GREEN, PULSES]) {
      const params = demo.presets[name];
      const svg = still(demo, { width: 960, height: 640, time: 6, params, theme });
      const chart = still(demo, { width: 440, height: 300, time: 6, params, theme, picture: "chart" });
      assert.match(svg, /532\.[0-9]+ nm/);
      assert.match(svg, new RegExp(`<text[^>]*fill="${green}"[^>]*>[^<]* W</text>|<text[^>]*fill="${green}"[^>]*>[^<]*mW</text>`));
      assert.ok(chart.includes(`stroke="${green}"`));
    }
  }
});
