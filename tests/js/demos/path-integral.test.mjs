// The path integral: what the demo says is what it does.
//
//     node tests/js/demos/path-integral.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { settle } from "../../../demos/kit/define.js";
import { read } from "../../../demos/kit/given.js";
import { run } from "../../../demos/index.js";
import { CUT, KinkSum, MAP, RandomPaths, Slices, kernels } from "../../../demos/parts/path-sums.js";

const settings = (more = {}) => ({ ...defaults(find("path-integral")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);

/** What ?paths=wild&seed=1&time=600 summed up to when that was all there was. */
const WAS = "-155.894093,146.156880";
const finish = (run) => {
  run.seek(run.end);
  return run.frame();
};
for (const hbar of [0.05, 0.3, 1]) {
  test(`arrows of one kink add up to the propagator, ħ = ${hbar}`, () => {
    for (const detector of [-2.5, 0.8]) {
      const f = finish(new KinkSum(settings({ hbar, detector })));
      near(Math.hypot(f.sum[0] - f.goal[0], f.sum[1] - f.goal[1]), 0, 0.004, "against the closed form of the same reach");
      // What is still missing falls as one over the reach, counted in zones: 1/(√2 π x) at each end.
      near(Math.hypot(f.sum[0] - f.whole[0], f.sum[1] - f.whole[1]), 0, (0.33 * f.zone) / 4);
      near(Math.hypot(...f.whole), 1, 1e-12);
      near(Math.hypot(...f.chain.at(-1)), Math.hypot(...f.sum), 1e-9);
    }
  });
}
test("slits: the arrows give the brightness of the closed form, and two slits make bands of the right spacing", () => {
  for (const wall of ["one", "two"]) {
    for (const detector of [-1.3, 0, 0.8]) {
      const f = finish(new KinkSum(settings({ wall, detector })));
      near(f.sum[0] ** 2 + f.sum[1] ** 2, f.brightness, 0.002);
      const at = f.pattern.reduce((a, b) => (Math.abs(b[0] - detector) < Math.abs(a[0] - detector) ? b : a));
      near(at[1], f.brightness, 1e-9);
    }
  }
  const { pattern } = new KinkSum(settings({ wall: "two", separation: 2, width: 0.1, hbar: 0.3 }));
  const peaks = pattern.filter(([, v], i) => v > (pattern[i - 1]?.[1] ?? Infinity) && v > (pattern[i + 1]?.[1] ?? Infinity)).map((p) => p[0]);
  near((peaks.at(-1) - peaks[0]) / (peaks.length - 1), (2 * Math.PI * 0.3) / 2, 0.04, "λL/d, which is 2πħ/d here,");
});
test("random paths tend to 2^(−K/4), and need twice as many for every two kinks more", () => {
  for (const kinks of [1, 6, 14]) {
    const run = new RandomPaths(settings({ kinks }), { random: randomFrom(8) });
    run.advance(20000);
    const f = run.frame();
    near(f.limit, 2 ** (-kinks / 4), 1e-12);
    near(Math.hypot(f.sum[0] / f.n - f.expected[0], f.sum[1] / f.n - f.expected[1]), 0, 3 / Math.sqrt(20000));
    assert.ok(f.chain.length <= 702 && f.lines.length <= 90);
  }
});

test("under a steady force the arrows are those of the action along parabolas, and the pattern moves without a blur", () => {
  const usual = defaults(find("path-integral"));
  const F = 1.7;
  const act = (y, b) => { // the action of the two parabolas over a kink at y, summed up in small pieces
    let S = 0;
    for (const [from, to] of [[0, y], [y, b]]) {
      const n = 4000;
      const at = (s) => from + (to - from) * s + (F / 2) * s * (s - 1);
      for (let i = 0; i < n; i++) S += ((at((i + 1) / n) - at(i / n)) * n) ** 2 / (2 * n) + (F * (at(i / n) + at((i + 1) / n))) / (2 * n);
    }
    return S;
  };
  const it = new KinkSum({ ...usual, force: F });
  const angle = (i) => Math.atan2(it.arrows[i][1], it.arrows[i][0]) - act(it.kinks[i], usual.detector) / usual.hbar;
  for (const i of [30, 200, 390]) near(Math.cos(angle(i) - angle(0)), 1, 1e-5);
  const free = new KinkSum({ ...usual, wall: "two" });
  const pushed = new KinkSum({ ...usual, wall: "two", force: 1 });
  free.pattern.slice(0, 141).forEach(([b, v], i) => near(pushed.pattern[i + 20][1], v, 1e-12, `moved by F·t² from ${b}`));
  const wild = new RandomPaths({ ...usual, kinks: 6, force: F }, { random: randomFrom(2) });
  wild.advance(1);
  const { lines: [{ points }], straight } = wild.frame();
  near(points.at(-1), usual.detector, 1e-12);
  near(straight[3], usual.detector * (3 / 7) + (F / 2) * 4 * (3 / 7) * (3 / 7 - 1), 1e-12);
});

test("random paths through slits tend to the closed form times the factor that is known, at the detector and all along the screen", () => {
  const N = 20000;
  for (const [wall, kinks, more] of [["one", 1, {}], ["two", 2, {}], ["two", 5, { detector: -1.3 }], ["two", 6, { force: 1.3 }], ["one", 9, { force: -2, hbar: 0.6 }], ["two", 4, { spread: 0.4 }]]) {
    const p = settings({ wall, kinks, ...more });
    const paths = new RandomPaths(p, { random: randomFrom(5) });
    paths.advance(N);
    const f = paths.frame();
    const about = `${wall}, ${kinks} kinks, ${JSON.stringify(more)}:`;
    near(f.brightness, new KinkSum(p).frame().brightness, 1e-12, `${about} the one-kink sum over the same slits,`);
    near(f.off, 0, 3 / Math.sqrt(N), `${about} the mean arrow,`);
    near(Math.abs(f.came - f.brightness), 0, 3.5 * f.give, `${about} the brightness,`);
    const sigma = paths.gain / Math.sqrt(N);
    const worst = Math.max(...f.guess.map(([, v], i) => Math.abs(Math.sqrt(v) - Math.sqrt(f.pattern[i][1]))));
    assert.ok(worst < 4 * sigma, `${about} the screen is off by ${worst}, where chance gives ${sigma}`);
    const at = f.guess.findIndex(([b]) => Math.abs(b - p.detector) < 1e-9);
    near(f.guess[at][1], f.came, 1e-9, `${about} the screen where the detector is,`);
    const walls = f.lines.map(({ points }) => points[f.times.indexOf(0.5)]);
    assert.ok(walls.every((y) => f.openings.some(([a, b]) => y >= a && y <= b)), `${about} all paths go through the slits`);
  }
});
test("the scatter falls as one over the root of the number of paths, and as many are needed as it says", () => {
  const p = settings({ wall: "two", kinks: 5 });
  const off = (n) => {
    let sum = 0;
    for (let seed = 1; seed <= 60; seed++) {
      const paths = new RandomPaths(p, { random: randomFrom(seed) });
      paths.advance(n);
      sum += paths.frame().off ** 2;
    }
    return Math.sqrt(sum / 60);
  };
  near(off(50) * Math.sqrt(50), 1, 0.2);
  near(off(800) * Math.sqrt(800), 1, 0.2);
  const f = new RandomPaths(p).frame();
  near(10 ** f.need, 9 / f.limit ** 2, 1e-6);
  near(new RandomPaths(settings({ kinks: 11 })).frame().need - new RandomPaths(settings({ kinks: 9 })).frame().need, Math.log10(2), 1e-12, "two kinks more,");
});

/** The integral over all kinks of e^{iS/ħ} with the potential taken half at each end of a slice, by elimination: against the free propagator, without its turn by 45°. */
function eliminated({ slices: n, trap, hbar, detector }) {
  const dt = 2 / n;
  // S = ½ yᵀMy − d·y_last + rest. Each pivot q gives a factor √(2πiħ/q) and moves on what couples to it.
  const own = 2 / dt - dt * trap ** 2;
  let [d, size, action] = [0, 1, detector ** 2 / (2 * dt) - (dt * (trap * detector) ** 2) / 4];
  let q = own;
  const pull = Array(n - 1).fill(0);
  if (n > 1) pull[n - 2] = detector / dt;
  for (let j = 0; j < n - 1; j++) {
    if (j) {
      d = d / dt / q;
      q = own - 1 / dt ** 2 / q;
    }
    d += pull[j];
    assert.ok(q > 0);
    size /= q * dt;
    action -= d ** 2 / (2 * q);
  }
  return { size: Math.sqrt((size * 2) / dt), turn: action / hbar };
}
test("slices: the kernel is what the integrals over all kinks give, and tends to the exact one of a trap as one over the square of their number", () => {
  for (const [trap, detector] of [[0, 0.8], [0.6, -1.7], [1.2, 0.8]]) {
    for (const slices of [1, 2, 3, 7, 40]) {
      const it = new Slices(settings({ trap, detector, slices }));
      it.seek(slices);
      const { sum } = it.frame();
      const { size, turn } = eliminated({ slices, trap, hbar: 0.3, detector });
      near(sum[0], size * Math.cos(turn), 1e-9, `trap ${trap}, ${slices} slices,`);
      near(sum[1], size * Math.sin(turn), 1e-9);
    }
  }
  const off = (more, n) => {
    const it = new Slices(settings({ slices: 64, ...more }));
    it.seek(n);
    return it.frame().off;
  };
  for (const more of [{}, { trap: 1.2, detector: 2 }, { wall: "one" }, { wall: "two", detector: -0.5 }]) near(off(more, 32) / off(more, 64), 4, 0.1, JSON.stringify(more));
  for (const more of [{ trap: 0 }, { trap: 0, wall: "two" }]) assert.ok(off(more, 2) < 1e-12 && off(more, 64) < 1e-12, "without a trap there is nothing to settle");
  // Mehler's kernel: its size is √(ω/2πħ sin ωT), and the free one has √(1/2πħT).
  const { goal } = new Slices(settings({ trap: 1.2 })).frame();
  near(Math.hypot(...goal), Math.sqrt((1.2 * 2) / Math.sin(2.4)), 1e-12);
  assert.equal(kernels(5, 0.4, 0).at(-1).B.toFixed(12), "2.000000000000");
});
test("slices: with no trap the slits let through what the closed form says", () => {
  const p = settings({ wall: "two", trap: 0, slices: 4 });
  const it = new Slices(p);
  it.seek(4);
  const f = it.frame();
  const closed = new KinkSum(p).frame();
  near(f.sum[0] ** 2 + f.sum[1] ** 2, closed.brightness, 1e-4);
  f.guess.forEach(([, v], i) => near(v, closed.pattern[i][1], 1e-4));
  assert.ok(f.map.re.length === 3 * MAP.rows && f.map.re.every(Number.isFinite));
});
test("imaginary time: the weights settle on the exact sum, with as few paths for infinitely many kinks as for one, and make no fringes", () => {
  const N = 4000;
  for (const wall of ["one", "two"]) {
    const offs = [1, 9, null].map((kinks) => {
      const paths = new RandomPaths({ ...settings({ wall }), kinks, imaginary: "yes", sum: kinks === null ? "infinite" : "many" }, { random: randomFrom(7) });
      paths.advance(kinks === null ? 1000 : N);
      const f = paths.frame();
      near(f.came, f.brightness, 3.5 * f.give, `${wall}, ${kinks} kinks`);
      f.guess.forEach(([, v], i) => near(v, f.pattern[i][1], 0.02));
      return f;
    });
    assert.equal(offs[2].kinks, CUT);
    near(offs[0].chance, offs[1].chance, 0.1 * offs[0].chance, "the scatter does not grow with the kinks");
  }
  // The share of all paths of a random walk that go through the slits: the walk itself is the second way to the same number.
  const p = settings({ wall: "two" });
  const random = randomFrom(3);
  const { openings, brightness, pattern } = new RandomPaths({ ...p, imaginary: "yes" }).frame();
  let through = 0;
  for (let i = 0; i < 40000; i++) {
    const y = p.detector / 2 + Math.sqrt(p.hbar / 2) * Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());
    if (openings.some(([a, b]) => y > a && y < b)) through++;
  }
  near(through / 40000, brightness, 0.008);
  assert.ok(pattern.filter(([, v], i) => v > (pattern[i - 1]?.[1] ?? Infinity) && v > (pattern[i + 1]?.[1] ?? Infinity)).length <= 2, "two hills at most");
  for (const kinks of [1, 2, 9]) { // half time is between two kinks if their number is even
    const open = new RandomPaths({ ...p, kinks, wall: "none", imaginary: "yes" }, { random: randomFrom(4) });
    open.advance(N);
    const { middle, mean } = open.frame();
    assert.equal(mean, 1);
    near(middle.sigma, Math.sqrt(p.hbar / 2), 1e-12);
    near(middle.width, middle.sigma, (3 * middle.sigma) / Math.sqrt(2 * N), `${kinks} kinks: the width at half time,`);
    near(middle.first / N, p.detector / 2, (3 * middle.sigma) / Math.sqrt(N), `${kinks} kinks: the middle at half time,`);
  }
});
test("infinite kinks: the chain is a plain random walk, and the magnifier finds the same jaggedness at every depth", () => {
  for (const wall of ["none", "two"]) {
    const paths = new RandomPaths({ ...settings({ wall }), sum: "infinite" }, { random: randomFrom(11) });
    paths.advance(1);
    const { lines: [{ points }], times } = paths.frame();
    near(times[(CUT + 1) / 2], 0.5, 1e-12, "a kink on the wall");
    // The mean square of the steps is ħ dt, less the little that being tied at the ends takes.
    near(points.slice(1).reduce((s, v, i) => s + (v - points[i]) ** 2, 0) / 2 / 0.3, 1, 0.15);
    const steps = [];
    for (const n of [41, 401, 1001]) {
      paths.advance(n - paths.t);
      const { window } = paths.follow;
      assert.equal(window.length, 513);
      steps.push(window.slice(1).reduce((s, v, i) => s + (v - window[i]) ** 2, 0) / 512 / ((0.3 * 2) / (CUT + 1)));
      near(window[256], 0, 1e-9);
    }
    for (const v of steps) near(v, 1, 0.25);
    const f = paths.frame();
    near(f.mean, 0, 3 / Math.sqrt(f.n));
    assert.ok(f.limit < 1e-70 && Number.isFinite(f.need) && !f.guess);
    near(f.lens.closer, 2 ** (1001 / 40), 1);
    const [was, now] = [1039.999, 1040.001].map((t) => {
      paths.advance(t - paths.t);
      return paths.frame().lens.points;
    });
    const height = (all, s) => all.reduce((a, b) => (Math.abs(b[0] - s) < Math.abs(a[0] - s) ? b : a))[1];
    for (const s of [-0.75, -0.25, 0, 0.5]) near(height(now, s), height(was, s), 1e-3, "nothing jumps where it goes a step deeper,");
  }
});

test("addresses from before the wall and the kinks were two choices show what they did", () => {
  const demo = find("path-integral");
  const old = { open: ["one", "none"], one: ["one", "one"], two: ["one", "two"], wild: ["many", "none"] };
  for (const [paths, [sum, wall]] of Object.entries(old)) {
    const { options, wrong } = read(demo, `?paths=${paths}&hbar=0.4`);
    assert.deepEqual([wrong, options.params.sum, options.params.wall, options.params.hbar], [[], sum, wall, 0.4]);
    assert.equal(settle(demo, { paths }).sum, sum);
  }
  assert.equal(settle(demo, { paths: "wild" }).kinks, 6);
  assert.equal(settle(demo, { paths: "wild", kinks: 12 }).kinks, 12);
  assert.equal(run("path-integral", {}).params.sum, "many");
  assert.throws(() => settle(demo, { paths: "all" }), /paths/);
  assert.deepEqual(read(demo, "?paths=all&hbar=0.4").options.params, { hbar: 0.4 });
  // The very same paths for a seed as before.
  const it = run("path-integral", { paths: "wild" }, { seed: 1 });
  it.seek(600);
  assert.equal(it.frame.sum.map((v) => v.toFixed(6)).join(), WAS);
});
