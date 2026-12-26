// Photon pairs from a crystal: that every pair keeps the laser's energy and momentum, that what lands follows the map, and that each picture shows what the crystal does.
//
//     node tests/js/demos/spdc.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";

import { ANGLES, DEGREE, NONE, SOURCES, Spdc, aimOf, bellOf, bothPass, camera, cutOf, dipOf, filterOf, jointOf, matched, throwerOf, tuningOf, twinsOf } from "../../../demos/parts/spdc.js";
import { hue } from "../../../demos/parts/spdc-view.js";
import { matching, ring, turn } from "../../../js/crystals.js";

const near = (a, b, by, words = "") => assert.ok(Math.abs(a - b) <= by, `${words} got ${a}, wanted ${b} to ${by}`);
const chance = (seed) => () => {
  seed = (seed + 0x6d2b79f5) | 0;
  let t = Math.imul(seed ^ (seed >>> 15), 1 | seed);
  t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
  return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
};
const lab = find("spdc");
const base = Object.fromEntries(Object.entries(lab.params).map(([k, v]) => [k, v.start ?? v.value ?? v.initial]));
const of = (source, more = {}) => ({ ...base, source, temperature: 25, pulse: "cw", ...SOURCES[source].start, ...more });

test("every crystal starts out matched and within its limits, and says so if its colours were not all measured", () => {
  for (const [name, { limits, start }] of Object.entries(SOURCES)) {
    const p = of(name);
    const told = new Spdc({ ...p, show: "none" }, { random: chance(1), hue }).told;
    assert.ok(told.matched, name);
    assert.equal(told.beyond, name.startsWith("ktp"), name); // KTP's index was measured from 430 nm, and the lab says so
    for (const [k, [low, high]] of Object.entries(limits)) assert.ok(start[k] >= low && start[k] <= high, `${name} ${k}`);
    const it = cutOf({ ...p, ...matched(p) });
    near(it.mismatch(turn(p.pump / 1000), turn(p.pump / 500)), 0, 1e-9, name);
    for (const pump of limits.pump) {
      const m = matched({ ...p, pump });
      const [k, v] = Object.entries(m)[0];
      assert.ok(v >= limits[k][0] && v <= limits[k][1], `${name} at ${pump} nm wants ${k} ${v}`);
    }
  }
});

test("a pair on the camera has opposite momenta, and lands where and with the colours that the map says", () => {
  for (const name of ["bbo1", "bbo2"]) {
    const p = of(name, { detail: "coarse", waist: 1e6 });
    const it = cutOf(p);
    const wide = 6;
    const seen = camera(it, p, hue, wide);
    const draw = throwerOf(it, p, seen, chance(3));
    const reach = Math.sin(wide * DEGREE);
    const all = seen.signal.reduce((s, v) => s + v, 0);
    const [n, N, B] = [seen.n, 40000, 6];
    const [want, got] = [new Float64Array(B * B), new Float64Array(B * B)];
    const box = (x) => Math.min(B - 1, Math.floor(((x + 1) / 2) * B));
    seen.signal.forEach((v, i) => (want[box((2 * (Math.floor(i / n) + 0.5)) / n - 1) * B + box((2 * ((i % n) + 0.5)) / n - 1)] += v / all));
    let [good, landed] = [0, 0];
    for (let i = 0; i < N; i++) {
      const pair = draw();
      near(pair.share * pair.x + (1 - pair.share) * pair.X, 0, 1e-5);
      near(pair.share * pair.y + (1 - pair.share) * pair.Y, 0, 1e-5);
      // In type I either photon can be called the signal, so both count
      for (const [x, y] of name === "bbo1" ? [[pair.x, pair.y], [pair.X, pair.Y]] : [[pair.x, pair.y]]) if (Math.abs(x) < 1 && Math.abs(y) < 1) (got[box(y) * B + box(x)]++, landed++);
      if (i < 4000) {
        // Where a pair lands, the crystal keeps it in step
        const w = pair.share * turn(p.pump / 1000);
        const q = [pair.x, pair.y].map((v) => (v * reach * w) / 0.299792458);
        if (Math.abs(it.mismatch(turn(p.pump / 1000), w, q) * p.length * 500) < 6) good++;
      }
    }
    want.forEach((v, i) => near(got[i] / landed, v, 5 * Math.sqrt((v + 1e-4) / N), `${name} box ${i}`));
    assert.ok(good > 0.93 * 4000, `${name}: ${good} of 4000 in step`);
  }
});

test("photon by photon and in a long exposure each kind of photon gets the same share of the picture, also where only one of a pair lands", () => {
  for (const [name, wide] of [["bbo2", 4], ["ktp2", 2]]) {
    const p = of(name, { detail: "coarse", waist: 1e6, filter: NONE });
    const it = cutOf(p);
    const seen = camera(it, p, hue, wide);
    const [signal, idler] = seen.kinds.map((kind) => seen[kind].reduce((s, v) => s + v, 0));
    const draw = throwerOf(it, p, seen, chance(6));
    const got = [0, 0, 0];
    for (let i = 0; i < 40000; i++) {
      const pair = draw();
      const [a, b] = [[pair.x, pair.y], [pair.X, pair.Y]].map(([x, y]) => Math.abs(x) < 1 && Math.abs(y) < 1);
      assert.ok(a || b);
      if (a) got[0]++;
      if (b) got[1]++;
      if (a && b) got[2]++;
    }
    near(got[1] / got[0], idler / signal, 0.02, name);
    assert.ok(got[2] < Math.min(got[0], got[1]), `${name}: some land alone`);
  }
});

test("the filter is the same one in every picture: centred on the pair that the detectors are set for", () => {
  const p = of("ktp0", { temperature: 40, filter: 0.5 });
  const it = new Spdc({ ...p, show: "rings" }, { random: chance(2), hue });
  const { signal, idler } = it.told;
  near(signal, 795.43, 0.01);
  near(idler, 825.12, 0.01);
  const { windows, pass } = filterOf(p, signal);
  assert.equal(windows.length, 2);
  near(pass(p.pump / signal), 1, 1e-9);
  assert.ok(pass(0.5) < 1e-9 && it.seen.top > 0);
  it.advance(300);
  for (const { share } of it.latest) assert.ok(Math.min(Math.abs(p.pump / share - signal), Math.abs(p.pump / share - idler)) < 1.5, `${p.pump / share} nm`);
  // Half as many get through at half the width, for one photon as for the other
  for (const [centre, far] of [[signal, 0.25], [idler, 0.25]]) near(Math.sqrt(filterOf({ ...p, filter: 0.5 }, signal).pass(p.pump / (centre + far))), 0.5, 0.03);
  // The strength along the crystal reaches the camera and the map too
  const lobes = (profile) => {
    const q = of("ktp0", { ...matched(of("ktp0")), profile, detail: "coarse" });
    const { signal: light, n } = camera(cutOf(q), q, hue, 4);
    return { corner: light[0] / Math.max(...light), n, map: tuningOf(cutOf(q), q, [40, 40]).map };
  };
  const [even, gauss] = ["even", "gauss"].map(lobes);
  assert.ok(gauss.corner < even.corner);
  assert.notDeepEqual(even.map, gauss.map);
});

test("a picture is drawn again when a setting changes the crystal, and not for a setting that doesn't", () => {
  const p = of("bbo1", { show: "tuning" });
  const frame = (more) => new Spdc({ ...p, ...more }, { random: chance(1), hue });
  const one = frame({});
  const before = one.frame().id;
  assert.ok(one.set({ ...p, rate: 2 }, ["rate"]));
  assert.equal(one.frame().id, before);
  assert.notEqual(frame({ angle: 30.3 }).frame().id, before);
});

test("the ring on the camera is where the crystal's ring is, above and below alike", () => {
  const p = of("bbo1", { detail: "usual", filter: 2 });
  const it = cutOf(p);
  const { signal, n, wide } = camera(it, p, hue, 4);
  // Along the line up from the middle
  const up = Array.from({ length: n / 2 }, (_, j) => signal[(n / 2 + j) * n + n / 2]);
  const at = up.indexOf(Math.max(...up));
  near(((at + 0.5) / (n / 2)) * wide, ring(it, { pump: 0.405, side: Math.PI / 2 })[0] / DEGREE, (1.5 * wide) / (n / 2));
  for (let i = 0; i < n * n; i += 37) assert.equal(signal[i], signal[(n - 1 - Math.floor(i / n)) * n + (i % n)]);
});

test("the dip at a half mirror is deep where the photons are alike, as wide as they are long, and a delay of half the crystal's own puts it right", () => {
  const p = of("ktp2", { ...matched(of("ktp2")), filter: NONE });
  const it = cutOf(p);
  const aim = aimOf(it, p);
  const { curve, reach, apart, same } = dipOf(it, p, aim);
  near((1 - same(apart).re) / 2, 0, 2e-3);
  near(curve[0], 0.5, 0.01);
  assert.ok(reach > 2 * Math.abs(apart));
  const twins = (compensate) => twinsOf(it, { ...p, compensate }, aim).alike;
  assert.ok(twins(50) > 0.99);
  assert.ok(twins(0) < 0.02);
  assert.ok(twins(100) < 0.02);
  near(twins(75), 0.5, 0.02);
  // Beside equal colours the two orders have nothing in common, whatever the delay
  const off = { ...p, temperature: p.temperature + 30 };
  const other = cutOf(off);
  assert.ok(twinsOf(other, { ...off, compensate: 50 }, aimOf(other, off)).alike < 0.05);
});

test("joint spectrum: the picture is that of the settings, or of a line as wide as its points, and its weights are only shown where they are its own", () => {
  const joined = (p) => jointOf(cutOf(p), p, aimOf(cutOf(p), p));
  const good = joined(of("tele", { pulse: "pulses", bandwidth: 0.6, filter: NONE, profile: "gauss", ...matched(of("tele")) }));
  assert.ok(!good.thin && good.pure > 0.99);
  near(good.weights.reduce((s, v) => s + v * v, 0), good.pure, 2e-3);
  const cw = joined(of("ktp2"));
  assert.ok(cw.thin && cw.pure === null && cw.weights === null);
  const long = joined(of("kdp2", { pulse: "pulses", length: 40, bandwidth: 15 }));
  assert.ok(long.thin && long.weights === null);
  near(long.sums.at(-1), 1, 1e-9);
  // Every point that lights up keeps the energy: signal and idler lie on the falling diagonal
  let [a, b] = [0, 0];
  cw.f.forEach((v, i) => ([a, b] = [a + v * v, b + (Math.abs(Math.floor(i / cw.n) + (i % cw.n) - cw.n + 1) < 4 ? v * v : 0)]));
  near(b / a, 1, 0.01);
});

test("polarisers: counts follow the state's curve, and its best Bell value is the most over all settings", () => {
  const p = of("bbo2", { show: "twins", compensate: 50, polariser: 45, rate: 2000 });
  const it = new Spdc(p, { random: chance(8), hue });
  it.advance(60000);
  const { each, twins, bin } = it.frame();
  assert.ok(bin >= 0 && bin < ANGLES);
  each.forEach(([n, k], j) => {
    const want = bothPass(45 * DEGREE, (j * Math.PI) / (ANGLES - 1), twins.alike);
    near(k / n, want, 5 * Math.sqrt((want * (1 - want) + 1e-3) / n), `angle ${j}`);
  });
  for (const v of [0, 0.6, 1]) {
    const E = (a, b) => bothPass(a, b, v) + bothPass(a + Math.PI / 2, b + Math.PI / 2, v) - bothPass(a + Math.PI / 2, b, v) - bothPass(a, b + Math.PI / 2, v);
    let best = 0;
    for (let i = 0; i < 20000; i++) {
      const u = chance(i * 7 + 1);
      const [a, c] = [0, Math.PI / 4];
      const [b, d] = [u() * Math.PI, u() * Math.PI];
      best = Math.max(best, Math.abs(E(a, b) + E(a, d) + E(c, b) - E(c, d)));
    }
    near(best, bellOf(v), 0.01);
  }
});

test("every preset runs, says something of itself, and is the same again with the same seed", () => {
  for (const [name, more] of Object.entries(lab.presets)) {
    const p = { ...base, ...more };
    const one = [1, 1].map(() => {
      const it = new Spdc(p, { random: chance(4), hue });
      it.advance(200);
      return it.frame();
    });
    assert.equal(one[0].n, 200, name);
    assert.deepEqual(one[0].shots, one[1].shots, name);
    assert.ok(one[0].told.matched, name);
    for (const [k, v] of Object.entries(lab.readings(one[0], p))) assert.ok(v === null || Number.isFinite(v), `${name} ${k} ${v}`);
  }
  near(matching(0), 1, 0);
});
