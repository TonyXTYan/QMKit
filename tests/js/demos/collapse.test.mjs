// Collapse against quantum mechanics: the formulas by a second route, the limits against what their papers print, and the lab at the ends of its sliders.
//
//     node tests/js/demos/collapse.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { MAP, contrasts, sci } from "../../../demos/collapse.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run } from "../../../demos/kit/run.js";
import { still } from "../../../demos/kit/still.js";
import {
  LIMITS, RUBIDIUM, SODIUM, U, erf, erfcx, landing, meanShare, needed, perRate, radiusOf, ruledOut, seen, shaking, share, twist, weakest,
} from "../../../demos/parts/collapse.js";

const demo = find("collapse");
const near = (a, b, share, words = "") => assert.ok(Math.abs(a / b - 1) <= share, `${words} got ${a}, wanted ${b} to ${share}`);
const limit = (id) => LIMITS.find((it) => it.id === id).most;
/** Simpson's rule. */
const sum = (f, a, b, n) => {
  let s = f(a) + f(b);
  for (let i = 1; i < n; i++) s += (i % 2 ? 4 : 2) * f(a + ((b - a) * i) / n);
  return (s * (b - a)) / (3 * n);
};
const HBAR = 1.054571817e-34;

test("the error function and its scaled complement", () => {
  near(erf(0.5), 0.5204998778130465, 1e-14); // Abramowitz and Stegun, table 7.1
  near(erf(2), 0.9953222650189527, 1e-14);
  near(erfcx(1), 0.427583576155807, 1e-13);
  near(erfcx(1.999999), erfcx(2.000001), 2e-6);
  near(erfcx(10), 0.05614099274382259, 1e-13);
});

test("the loss for a ball is the integral over k, whatever its size and however far apart", () => {
  const inside = (x) => (x < 0.01 ? 1 - (x * x) / 10 : (3 * (Math.sin(x) - x * Math.cos(x))) / x ** 3);
  const apart = (x) => (x < 0.01 ? (x * x) / 6 - x ** 4 / 120 : 1 - Math.sin(x) / x);
  for (const a of [1e-5, 0.1, 1, 3, 10]) {
    for (const d of [1e-4, 0.01, 0.29, 0.31, 1, 3, 10, 100]) {
      const it = sum((k) => 4 * Math.PI * k * k * Math.exp(-k * k) * inside(k * a) ** 2 * apart(k * d), 0, 8, 6000) / Math.PI ** 1.5;
      near(share(d * 1e-7, a * 1e-7, 1e-7), it, 1e-6, `ball ${a}, apart ${d}:`);
    }
  }
});
test("over a flight it is the mean, and for a point the published formula for atoms", () => {
  for (const [apart, radius, rc] of [[1e-6, 3e-8, 1e-7], [1e-5, 5e-7, 1e-7], [1e-7, 5e-7, 1e-8], [1e-9, 5e-7, 1e-2]]) {
    near(meanShare(apart, radius, rc), sum((u) => 2 * u * share(apart * u * u, radius, rc), 0, 1, 4000), 2e-5, `${apart}, ${radius}, ${rc}:`);
  }
  for (const x of [0.01, 0.049, 0.051, 1, 30]) near(meanShare(2 * x, 0, 1), sum((u) => -Math.expm1(-((x * u) ** 2)), 0, 1, 20000), 1e-9, `x = ${x}:`);
});
test("the loss grows as m², then as m for paths far apart, and as m^⅔ for close ones", () => {
  const grows = (p) => Math.log(perRate({ ...p, mass: p.mass * 1.01 }) / perRate({ ...p, mass: p.mass / 1.01 })) / (2 * Math.log(1.01));
  const p = { density: 2200, time: 1, apart: 1e-3, rc: 1e-7 };
  near(grows({ ...p, mass: 1e4 }), 2, 1e-3);
  near(grows({ ...p, mass: 1e15, rc: 1e-8 }), 1, 0.01);
  near(grows({ ...p, mass: 1e15, rc: 1e-8, apart: 5e-7 }), 2 / 3, 0.02);
});

test("the clusters' limit is that of the paper's own formula (Pedalino et al. 2026, Methods)", () => {
  const [q, tau, length, speed, period, electron] = [HBAR / 10e-9, 2.84e15, 0.983, 160, 133e-9, 9.1093837e-31];
  const m = SODIUM.mass * U;
  const R = radiusOf(SODIUM.mass, SODIUM.density);
  const talbot = (m * speed * period ** 2) / (2 * Math.PI * HBAR);
  const j1 = (z) => (z < 1e-3 ? z / 3 : Math.sin(z) / z ** 2 - Math.cos(z) / z);
  const Si = (x) => sum((s) => (s === 0 ? 1 : Math.sin(s) / s), 0, x, 2 * Math.ceil(20 + 4 * x));
  const f = (x) => (x < 1e-3 ? (x * x) / 18 : 1 - Si(x) / x);
  const integral = sum((z) => Math.exp((-z * z) / 2) * j1((R * q * z) / HBAR) ** 2 * f((period * q * length * z) / (HBAR * talbot)), 0, 9, 1200);
  const exponent = 2 * Math.sqrt(2 / Math.PI) * ((3 * HBAR * m) / (R * q * electron)) ** 2 * (length / (speed * tau)) * integral;
  const rc = 10e-9 / Math.SQRT2;
  near(limit("sodium")(rc) * perRate({ ...SODIUM, rc }), exponent, 2e-5);
  near(limit("sodium")(1e-7), 1e-8, 0.1); // as arXiv:2605.26860 quotes it
});
test("the rubidium limit is the paper's, and level from about 1 µm to 300 µm as it says", () => {
  near(limit("rubidium")(1e-5), 1.27e-5, 1e-12);
  near(limit("rubidium")(1e-6), 1.27e-5, 0.01);
  near(limit("rubidium")(3e-4), 1.27e-5, 0.25);
  near(RUBIDIUM.apart, 2.94e-3, 0.01);
});
test("the force and the torque of the noise on a cube are their integrals over k", () => {
  for (const b of [4.6, 10, 46]) { // the side in units of r_C
    const m = (k) => (k < 1e-5 ? b : (2 * Math.sin((k * b) / 2)) / k);
    const slope = (k) => (k < 1e-4 ? (-(b ** 3) * k) / 12 : (b * k * Math.cos((k * b) / 2) - 2 * Math.sin((k * b) / 2)) / k ** 2);
    const [A, B, C, E] = [(k) => m(k) ** 2, (k) => (k * m(k)) ** 2, (k) => slope(k) ** 2, (k) => k * m(k) * slope(k)].map((f) => 2 * sum((k) => Math.exp(-k * k) * f(k), 0, 8, 4000));
    near(shaking([[0, 1], [b, -1]], [b, b], 1) * U ** 2, (B * A * A) / Math.PI ** 1.5, 1e-9, `force, ${b}:`);
    near(twist(b), (A * (2 * B * C - 2 * E * E)) / (B * A * A) / b ** 2, 1e-7, `torque, ${b}:`);
  }
  near(twist(1e5), 1 / 6, 1e-3); // the limit that arXiv:2501.08971 names
});
test("a mirror of 7.71 mg gives the limit that its paper prints (arXiv:2611.37853)", () => {
  // Two faces 3 mm across: for r_C far below that, a face of any shape counts by its area.
  const side = Math.sqrt(Math.PI) * 1.5e-3;
  near(1.14e-28 / (2 * HBAR ** 2 * shaking([[0, 2200], [5e-4, -2200]], [side, side], 1e-5)), 1.66e-7, 0.02);
});
test("the other limits lie where the papers' figures have them", () => {
  near(limit("cantilever")(10 ** -6.85), 1.4e-10, 0.1); // PRL 125, 100404, figure 4: the dip, the bump and the lowest point
  near(limit("cantilever")(10 ** -6.55), 4e-10, 0.2);
  near(limit("cantilever")(1e-5), 1.2e-12, 0.1);
  near(limit("space")(1e-5), 1.9e-13, 0.05); // arXiv:2501.08971, figure 2
  near(limit("xray")(1e-5), 3.7e-13, 1e-9); // as arXiv:2611.37853 quotes it
  near(limit("heat")(1e-7), 3.1e-11, 1e-9);
  // LIGO's first runs, 9·10⁻²⁷ N²/Hz on cylinders of 20 cm: weaker than LISA Pathfinder over the whole map.
  const face = Math.sqrt(Math.PI) * 0.17;
  for (const rc of [1e-8, 1e-6, 1e-4, 1e-2]) assert.ok(9e-27 / (2 * HBAR ** 2 * shaking([[0, 2200], [0.2, -2200]], [face, face], rc)) > 10 * limit("space")(rc));
});
test("only X-rays reach the first proposal, and a cutoff takes them away and leaves the rest", () => {
  const first = { rate: 1e-16, rc: 1e-7 };
  assert.deepEqual(ruledOut(first).map(({ id }) => id), ["xray"]);
  assert.deepEqual(ruledOut({ ...first, cutoff: 1e12 }), []);
  assert.ok(ruledOut({ rate: 1e-8, rc: 1e-7, cutoff: 1e12 }).some(({ id }) => id === "cantilever"));
  for (const { id, most } of LIMITS) {
    near(most(1e-7, 1e22), most(1e-7), 1e-3, id); // far above all that any of them hears
    assert.ok(most(1e-7, 1e10) >= most(1e-7) * (1 - 1e-12), id);
  }
  for (const [rc, cutoff] of [[1e-8, 1e10], [1e-7, 1e10], [1e-7, 1e11], [1e-6, 1e10]]) { // Adler and Vinante's eq. 5: each wave of sound takes up the noise of its own pitch
    const left = sum((w) => (4 * Math.PI * w ** 4 * Math.exp(-w * w)) / (1 + ((3000 * w) / (rc * 2 * Math.PI * cutoff)) ** 2), 0, 9, 4000) * (2 / (3 * Math.PI ** 1.5));
    near(limit("heat")(rc, cutoff), (3.1e3 * rc * rc) / left, 1e-6, `heat, ${rc}, ${cutoff}:`);
  }
  assert.ok(weakest(1e-7) < 1e-16 && weakest(1e-7) > 1e-18 && weakest(1e-5) < 1e-19);
});

test("each landing is the place that its luck stands for, and the dots show the contrast that is there", () => {
  for (const C of [0, 0.3, 0.999, 1]) for (const u of [0, 1e-6, 0.2, 0.5, 0.999]) {
    const x = landing(u, C);
    assert.ok(Math.abs(x - (C * Math.sin(2 * Math.PI * x)) / (2 * Math.PI) - u) < 1e-9, `${C}, ${u}`);
  }
  const run = new Run(demo, {}, { seed: 8 });
  run.seek(3000);
  const { contrast, seen: found, n } = run.frame;
  assert.equal(n, 3000);
  for (const name of ["quantum", "collapse"]) assert.ok(Math.abs(found[name].contrast - contrast[name]) < 4 * found[name].error, name);
  assert.ok(contrast.quantum > 0.99 && contrast.collapse > 0.2 && contrast.collapse < 0.6);
  assert.equal(seen([]).contrast, 0);
  near(needed(1, 0), 50, 1e-9);
});
test("a change of settings keeps the particles, and is the same as having had it from the start", () => {
  const [one, two] = [new Run(demo, {}, { seed: 3 }), new Run(demo, { mass: 3e7 }, { seed: 3 })];
  one.seek(500);
  two.seek(500);
  assert.equal(one.set({ mass: 3e7 }), "kept");
  assert.equal(one.t, 500);
  assert.deepEqual(one.frame, two.frame);
});

test("the ends of every two sliders together: numbers that can be, words without holes, and pictures", () => {
  const ranges = Object.entries(demo.params).filter(([, p]) => p.kind === "range");
  const run = new Run(demo, {}, { seed: 1 });
  run.seek(60);
  const look = (given) => {
    run.set({ ...defaults(demo), noise: "cut", ...given });
    const { readings, frame, params } = run;
    const about = JSON.stringify(given);
    assert.ok(readings.collapse >= 0 && readings.collapse <= readings.quantum && readings.quantum <= 1, about);
    for (const [k, v] of Object.entries(readings)) assert.ok(Array.isArray(v) || Number.isFinite(v), `${about}: ${k} is ${v}`);
    assert.ok(readings.exponent > 0 && readings.grows > 0.3 && readings.grows < 2.01, `${about}: ${readings.grows}`);
    for (const line of [frame.reach, frame.floor, ...frame.limits.map((it) => it.line)]) assert.ok(line.every(Number.isFinite), about);
    const told = demo.tell(frame, params);
    for (const text of [told.story, told.key, ...told.figure, ...told.rows.flat()]) assert.doesNotMatch(text, /NaN|undefined|Infinity|null|e[+-]\d/, about);
  };
  ranges.forEach(([a, p], i) => ranges.slice(i + 1).forEach(([b, q]) => {
    for (const u of [p.min, p.max]) for (const v of [q.min, q.max]) look({ [a]: u, [b]: v });
  }));
  for (const extreme of ["min", "max"]) look(Object.fromEntries(ranges.map(([name, p]) => [name, p[extreme]])));
  for (const [name, p] of ranges) for (const v of [p.min, p.max]) {
    const svg = still(demo, { params: { [name]: v }, time: 40, width: 900, height: 560 });
    assert.doesNotMatch(svg, /NaN|undefined|Infinity/, `${name} at ${v}`);
  }
});
test("every preset is on its sliders, and the two flown in 2026 are the experiments", () => {
  for (const [words, params] of Object.entries(demo.presets)) {
    const run = new Run(demo, params, { seed: 1 });
    for (const [k, v] of Object.entries(params)) assert.equal(run.params[k], v, words);
  }
  const p = { ...defaults(demo), ...demo.presets["Sodium clusters, the record of 2026"], rate: 1e-8 };
  const { quantum, collapse } = contrasts(p);
  assert.ok(quantum > 0.99);
  near(-Math.log(collapse / quantum), 0.338 * (1e-8 / limit("sodium")(1e-7)), 0.01);
});
test("the endpoint-scaled X-ray estimate is no smaller than uniform scaling at any frequency in the band", () => {
  const h = 6.62607015e-34 / 1.602176634e-19; // eV s
  for (const cutoff of [1e10, 1e17, 1e18, 1e19, 1e20]) {
    const [cut, white] = [limit("xray")(1e-7, cutoff), limit("xray")(1e-7)];
    for (const energy of [1e3, 1e4, 5e4, 1.4e5]) assert.ok(cut >= white * (1 + (energy / h / cutoff) ** 2) * (1 - 1e-6), `${energy} eV, ${cutoff} Hz`);
    near(cut / white, 1 + (1.4e5 / h / cutoff) ** 2, 1e-6);
  }
});
test("the map moves the lines that a cutoff concerns, and no others", () => {
  const line = (run, id) => run.frame.limits.find((it) => it.id === id).line[12];
  const [white, cut] = [{}, { noise: "cut", cutoff: 1e10 }].map((params) => new Run(demo, params, { seed: 1 }));
  for (const { id, most, listens } of LIMITS) {
    near(10 ** line(cut, id), most(1e-7, 1e10), 1e-9, id);
    assert.equal(line(cut, id) > line(white, id) + 0.1, Boolean(listens), id);
  }
});
test("a press on the map picks what is there", () => {
  const { hand } = demo.pictures.stage;
  let got = null;
  const state = { w: 1000, h: 600, room: 50, params: defaults(demo) };
  const view = { set: (it) => (got = it) };
  assert.equal(hand.down({ x: 20, y: 20 }, state, view), false);
  assert.equal(got, null);
  hand.down({ x: 980, y: 20 }, state, view);
  assert.ok(got.rc > 10 ** (9 + MAP.x[1] - 0.2) && got.rate > 10 ** (MAP.y[1] - 0.4), JSON.stringify(got));
  hand.key("ArrowUp", state, view);
  near(got.rate, 1.6e-16, 0.01);
  assert.equal(hand.key("a", state, view), false);
  assert.equal(sci(1e-16), "10⁻¹⁶");
  assert.equal(sci(9.96e-17), "10⁻¹⁶");
  assert.equal(sci(3.7e-17), "3.7·10⁻¹⁷");
});

test("the displayed verdict distinguishes the published X-ray limit from a finite-cutoff estimate", () => {
  const run = new Run(demo, { rate: 1e-16, rc: 100, cutoff: 1e20 }, { seed: 1 });
  assert.deepEqual(run.readings.ruledOutBy, ["xray"]);
  assert.match(demo.tell(run.frame, run.params).story, /search for X-rays rules this collapse out/);
  run.set({ noise: "cut" });
  assert.deepEqual(run.frame.out, ["xray"], "the numerical sensitivity curve is still exceeded");
  assert.deepEqual(run.readings.ruledOutBy, [], "an estimate is not a confidence exclusion");
  const told = demo.tell(run.frame, run.params);
  assert.match(told.story, /new spectral fit is needed/);
  assert.deepEqual(told.rows.find(([name]) => name === "Ruled out by"), ["Ruled out by", "none of these"]);
  assert.deepEqual(told.rows.find(([name]) => name === "X-ray sensitivity estimate"), ["X-ray sensitivity estimate", "curve exceeded; not a confidence exclusion"]);
  run.set({ cutoff: 1e12 });
  assert.match(demo.tell(run.frame, run.params).rows.find(([name]) => name === "X-ray sensitivity estimate")[1], /not exceeded/);
});
