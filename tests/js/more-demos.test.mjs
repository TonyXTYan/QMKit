// The path integral, Hong-Ou-Mandel, reference frames, Bloch oscillations and the Zeno effect: what each demo says is what it does.
//
//     node tests/js/more-demos.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../demos/all.js";
import { Tilted } from "../../demos/bloch-oscillations.js";
import { BINS, PairCount, chances, delayOf } from "../../demos/hong-ou-mandel.js";
import { defaults } from "../../demos/kit/define.js";
import { Run, randomFrom } from "../../demos/kit/run.js";
import { still, stillTime } from "../../demos/kit/still.js";
import { KinkSum, RandomPaths } from "../../demos/path-integral.js";
import { BINS as DISTANCES, Frames, carry, eased, lumps } from "../../demos/reference-frames.js";
import { ATOMS, Watched, staying } from "../../demos/zeno.js";
import * as qm from "../../js/qmkit.js";

const NAMES = ["path-integral", "hong-ou-mandel", "reference-frames", "bloch-oscillations", "zeno",
  "hanbury-brown-twiss", "condensate", "stern-gerlach", "squeezing", "teleportation"];
const settings = (name, more = {}) => ({ ...defaults(find(name)), ...more });
/** A time by which there is something to see, and no more work than that. */
const soon = (demo, params) => Math.min(stillTime(demo, params), demo.heavy ? 0.6 : 400);
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

// --- what every demo owes the page -----------------------------------------------------------------------------------------------
for (const name of NAMES) {
  const demo = find(name);
  test(`${name}: the same seed gives the same run, however its time is cut up`, () => {
    const to = demo.heavy ? 1.1 : Math.min(stillTime(demo, defaults(demo)), 3000);
    const [once, bits] = [new Run(demo, {}, { seed: 5 }), new Run(demo, {}, { seed: 5 })];
    const end = Math.min(to, once.end);
    once.seek(end);
    for (let i = 1; i <= 37; i++) bits.seek((end * i) / 37);
    assert.deepEqual(once.frame, bits.frame);
    assert.notEqual(JSON.stringify(once.readings), "{}");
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
      run.seek(soon(demo, run.params));
      const told = demo.tell(run.frame, run.params);
      const said = [told.story, told.key, ...told.figure, ...told.rows.flat()].filter((v) => v !== null && v !== undefined);
      for (const words of said) assert.ok(typeof words === "string" && !/NaN|undefined|Infinity|null/.test(words), `${JSON.stringify(params)}: ${words}`);
      for (const v of Object.values(run.readings)) assert.ok(v === null || v === undefined || Number.isFinite(v) || Array.isArray(v), JSON.stringify(run.readings));
      assert.deepEqual(structuredClone(run.frame), run.frame, "a frame is plain data, so it can come from a worker");
    }
    for (const theme of ["dark", "light"]) {
      for (const [width, height] of [[1200, 560], [440, 260], [390, 500]]) {
        for (const picture of Object.keys(demo.pictures)) {
          const svg = still(demo, { theme, width, height, picture, time: soon(demo, defaults(demo)) });
          assert.ok(svg.length > 700 && !/NaN|undefined|Infinity/.test(svg.replace(/base64,[^"]*/g, "")), `${picture} at ${width} × ${height}`);
          for (const [, x, y] of svg.matchAll(/<text x="([-\d.]+)" y="([-\d.]+)"/g)) assert.ok(svg.includes("rotate") || (+x >= -1 && +x <= width + 1 && +y >= 0 && +y <= height + 6), `words at ${x}, ${y}`);
        }
      }
    }
  });
}

// --- the path integral ---------------------------------------------------------------------------------------------------------------
const finish = (run) => {
  run.seek(run.end);
  return run.frame();
};
for (const hbar of [0.05, 0.3, 1]) {
  test(`arrows of one kink add up to the propagator, ħ = ${hbar}`, () => {
    for (const detector of [-2.5, 0.8]) {
      const f = finish(new KinkSum(settings("path-integral", { hbar, detector })));
      near(Math.hypot(f.sum[0] - f.goal[0], f.sum[1] - f.goal[1]), 0, 0.004, "against the closed form of the same reach");
      // What is still missing falls as one over the reach, counted in zones: 1/(√2 π x) at each end.
      near(Math.hypot(f.sum[0] - f.whole[0], f.sum[1] - f.whole[1]), 0, (0.33 * f.zone) / 4);
      near(Math.hypot(...f.whole), 1, 1e-12);
      near(Math.hypot(...f.chain.at(-1)), Math.hypot(...f.sum), 1e-9);
    }
  });
}
test("slits: the arrows give the brightness of the closed form, and two slits make bands of the right spacing", () => {
  for (const paths of ["one", "two"]) {
    for (const detector of [-1.3, 0, 0.8]) {
      const f = finish(new KinkSum(settings("path-integral", { paths, detector })));
      near(f.sum[0] ** 2 + f.sum[1] ** 2, f.brightness, 0.002);
      const at = f.pattern.reduce((a, b) => (Math.abs(b[0] - detector) < Math.abs(a[0] - detector) ? b : a));
      near(at[1], f.brightness, 1e-9);
    }
  }
  const { pattern } = new KinkSum(settings("path-integral", { paths: "two", separation: 2, width: 0.1, hbar: 0.3 }));
  const peaks = pattern.filter(([, v], i) => v > (pattern[i - 1]?.[1] ?? Infinity) && v > (pattern[i + 1]?.[1] ?? Infinity)).map((p) => p[0]);
  near((peaks.at(-1) - peaks[0]) / (peaks.length - 1), (2 * Math.PI * 0.3) / 2, 0.04, "λL/d, which is 2πħ/d here,");
});
test("random paths tend to 2^(−K/4), and need twice as many for every two kinks more", () => {
  for (const kinks of [1, 6, 14]) {
    const run = new RandomPaths(settings("path-integral", { kinks }), { random: randomFrom(8) });
    run.advance(20000);
    const f = run.frame();
    near(f.limit, 2 ** (-kinks / 4), 1e-12);
    near(Math.hypot(f.sum[0] / f.n - f.expected[0], f.sum[1] / f.n - f.expected[1]), 0, 3 / Math.sqrt(20000));
    assert.ok(f.chain.length <= 702 && f.lines.length <= 90);
  }
});

// --- Hong, Ou and Mandel ---------------------------------------------------------------------------------------------------------------
for (const [kind, middle] of [["bosons", 0], ["fermions", 1], ["laser", 0.25]]) {
  test(`${kind}: counted pairs follow the closed form, with ${middle} at zero delay`, () => {
    const p = settings("hong-ou-mandel", { kind, rate: 20000 });
    near(chances(p, 0)[0], middle, 1e-12);
    near(chances(p, 300)[0], 0.5, 1e-4);
    const run = new PairCount(p, { random: randomFrom(3) });
    run.advance(480000); // two sweeps
    const f = run.frame();
    const misfit = total(f.measured.map((m, i) => ((m.value - f.expected[i]) / m.error) ** 2)) / BINS;
    assert.ok(misfit > 0.4 && misfit < 1.7, `χ² per delay ${misfit}`);
    assert.ok(f.measured.every((m) => m.total > 5000), "the sweep is even");
    assert.equal(total(f.measured.map((m) => m.total)), f.n);
  });
}
test("chances add up to one, and distinguishable photons make no dip", () => {
  for (const kind of ["bosons", "fermions", "laser"]) {
    for (const reflectivity of [10, 50, 80]) {
      for (const bin of [0, 13, 20]) near(total(chances(settings("hong-ou-mandel", { kind, reflectivity }), delayOf(bin))), 1, 1e-12);
    }
  }
  near(chances(settings("hong-ou-mandel", { angle: 90 }), 0)[0], 0.5, 1e-12);
  near(chances(settings("hong-ou-mandel", { purity: 60 }), 0)[0], 0.5 * (1 - 0.6), 1e-12);
});
test("setting the delay by hand keeps the counts and adds to that delay alone", () => {
  const run = new Run(find("hong-ou-mandel"), {}, { seed: 1 });
  run.advance(3000);
  const before = run.frame.measured.map((m) => m.total);
  assert.equal(run.set({ scan: "hold", delay: -45 }), "kept");
  run.advance(500);
  const after = run.frame.measured.map((m) => m.total);
  const at = (-45 + 300) / 15;
  assert.deepEqual(after.map((n, i) => n - before[i]), before.map((_, i) => (i === at ? 500 : 0)));
  assert.equal(run.set({ purity: 50 }), "fresh");
});

// --- reference frames ----------------------------------------------------------------------------------------------------------------------
test("a jump is a third of a turn, and its picture ends where the library's change of frame puts the state", () => {
  for (const at of [[1.2, -0.7], [-2, 3]]) {
    const [a, b] = at;
    carry(at, 1).forEach((v, i) => near(v, [b - a, -a][i], 1e-12));
    carry(at, 3).forEach((v, i) => near(v, at[i], 1e-12));
    carry(carry(at, 0.37), -0.37).forEach((v, i) => near(v, at[i], 1e-12));
  }
  for (const [t, s] of [[0, 0], [0.4, 0], [1, 1], [1.3, 1], [3, 3]]) near(eased(t), s, 1e-12);
  const p = settings("reference-frames");
  const run = new Frames(p, { random: randomFrom(1) });
  const { x, n } = run.grid;
  // The state in A's frame at a point, from the lumps as the picture draws them, against the relabelled array.
  for (const [i, j] of [[95, 92], [80, 68], [103, 90]]) {
    const [a, b] = carry([x[i], x[j]], -1);
    let [re, im] = [0, 0];
    for (const l of lumps(p)) {
      const g = Math.exp(-((a - l.a) ** 2) / (4 * p.sharp ** 2) - (b - l.b) ** 2 / (4 * p.wide ** 2)) / Math.sqrt(2 * Math.PI * p.sharp * p.wide);
      re += (l.z[0] * g) / Math.SQRT2;
      im += (l.z[1] * g) / Math.SQRT2;
    }
    near(run.states[1].re[i * n + j], re, 1e-9);
    near(run.states[1].im[i * n + j], im, 1e-9);
  }
});
test("which frame sees entanglement is as the words say", () => {
  const terms = (more) => new Frames(settings("reference-frames", more), { random: randomFrom(1) }).terms;
  const [split, together, both] = ["split", "together", "both"].map((state) => terms({ state }));
  near(split[0], 1, 1e-9);
  assert.ok(split[1] > 1.95 && split[1] < 2.4, `A's view of A split: ${split[1]}`);
  near(together[0], 2, 1e-3);
  assert.ok(together[1] < 1.15, `A's view of A and B together: ${together[1]}`);
  near(both[0], 1, 1e-9);
  assert.ok(both[1] > 1.9 && both[2] > 1.5);
  // What is left for B comes from B's own spread, and fades as B gets sharper than A.
  assert.ok(split[2] > 2 && terms({ wide: 0.12, sharp: 0.5 })[2] < 1.05);
});
test("both frames measure the same distances", () => {
  for (const state of ["split", "together", "both"]) {
    const { distance, exact } = new Frames(settings("reference-frames", { state }), { random: randomFrom(4) }).frame();
    const [lab, own] = distance;
    near(lab.mean, own.mean, 4 * Math.hypot(lab.spread, own.spread) / Math.sqrt(3000));
    near(total(exact.p), 1, 1e-9);
    let [sum, bins] = [0, 0];
    for (let i = 0; i < DISTANCES; i++) {
      if (lab.bins[i] + own.bins[i] < 10) continue;
      sum += (lab.bins[i] - own.bins[i]) ** 2 / (lab.bins[i] + own.bins[i]);
      bins++;
    }
    assert.ok(sum / bins < 1.9, `χ² per bin ${sum / bins}`);
  }
});

// --- Bloch oscillations ---------------------------------------------------------------------------------------------------------------------
test("the packet swings out by width/force, comes back, and stays in its band", () => {
  const run = new Tilted(settings("bloch-oscillations"));
  run.advance(0.5);
  near(run.frame().place, run.swing, 0.05 * run.swing);
  assert.equal(run.frame().crossed, null);
  run.advance(0.5);
  const f = run.frame();
  near(f.place, 0, 0.03 * run.swing);
  assert.ok(f.left > 0.999 && f.crossed < 1e-3 && f.rows === 61);
  near(run.path[32], run.swing, 1e-9);
});
test("a strong force tunnels out as Landau and Zener say", () => {
  for (const [depth, force] of [[1, 0.2], [2, 0.5]]) {
    const run = new Tilted(settings("bloch-oscillations", { depth, force }));
    run.advance(1);
    const f = run.frame();
    near(f.crossed, f.zener, 0.012, `${depth}, ${force}:`);
    assert.ok(f.zener > 0.04);
  }
});
test("a packet of one well breathes in place", () => {
  const run = new Tilted(settings("bloch-oscillations", { width: 0.2 }));
  const spread = () => {
    const { shown } = run.frame();
    const w = shown.map(([, re, im]) => re * re + im * im);
    const mean = total(shown.map(([x], i) => x * w[i])) / total(w);
    return [mean, Math.sqrt(total(shown.map(([x], i) => (x - mean) ** 2 * w[i])) / total(w))];
  };
  const before = spread();
  run.advance(0.5);
  const half = spread();
  assert.ok(half[1] > 2.5 * before[1] && Math.abs(half[0]) < 0.2 * run.swing, `${before} to ${half}`);
  run.advance(0.5);
  near(spread()[1], before[1], 0.1);
});

// --- the Zeno effect ---------------------------------------------------------------------------------------------------------------------------
test("atoms that never left follow the closed form, and so do those that came back", () => {
  for (const more of [{ looks: 1 }, { looks: 8 }, { looks: 100 }, { kind: "decay", looks: 5 }, { kind: "decay", looks: 6, width: 1, detuning: 6 }]) {
    const run = new Watched(settings("zeno", more), { random: randomFrom(9) });
    run.advance(25);
    const f = run.frame();
    const [it] = f.tally;
    assert.equal(it.atoms, 25 * ATOMS);
    near(it.value, f.expected, 4 * it.error, JSON.stringify(more));
    if (f.back !== null) near(it.back, f.back, 4 * Math.sqrt(0.25 / it.atoms));
    else near(it.back, it.value, 1e-12, "a decayed atom does not come back:");
  }
  near(staying(settings("zeno"))(1 / 8) ** 8, Math.cos(Math.PI / 16) ** 16, 1e-12);
});
test("the presets show what they are called", () => {
  const { presets } = find("zeno");
  const frame = (p) => new Watched(settings("zeno", p)).frame();
  assert.ok(frame(presets["Freeze it"]).expected > 0.97);
  const short = frame(presets["Short memory"]);
  near(short.expected, short.alone, 0.05);
  const fast = frame(presets["Speed it up"]);
  assert.ok(fast.expected < fast.alone - 0.05);
  assert.match(find("zeno").tell(short, settings("zeno", presets["Short memory"])).story, /next to nothing/);
  assert.match(find("zeno").tell(fast, settings("zeno", presets["Speed it up"])).story, /anti-Zeno/);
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
  assert.equal(run.set({ kind: "decay" }), "fresh");
  assert.equal(run.frame.tally.length, 0);
});
