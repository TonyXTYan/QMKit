// The interferometer puzzle: its pulses against an integration of the same atom that knows nothing of matrices or rungs, its fringes
// against closed forms, its levels, and what a hand can do.
//
//     node tests/js/demos/interferometer.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { mount, run } from "../../../demos/index.js";
import { BENCH, LEVELS, Puzzle, arrange, chsh } from "../../../demos/interferometer.js";
import { defaults } from "../../../demos/kit/define.js";
import { Ladder, RUNGS, halves, momentum } from "../../../demos/parts/ladder.js";

const { PI, abs, cos, sin, exp, sqrt, max, min, ceil } = Math;
const near = (a, b, tolerance, words = "") => assert.ok(abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const split = (t, pair = 0) => ({ kind: "splitter", t, pair });
const mirror = (t, pair = 0) => ({ kind: "mirror", t, pair });
const at = (r) => r - RUNGS.low;

/**
 * The same atom, seen from the frame that the first lattice stands still in: i da_P/dt = (P + q)² a_P + ½ Σ Ω(t) e^{∓i(2ct − φ)} a_{P∓2}, for all
 * pulses at once, by the classical Runge-Kutta method. A lattice that moves with the momentum c is at 2ct. Phases of free flight are taken out.
 */
function integrate(ladder, pulses, q, from, phase, { step = 0.004 } = {}) {
  const size = 14; // momenta −13 to 13
  const P = Array.from({ length: size }, (_, i) => 2 * i - size + 1);
  let [a, b] = [new Float64Array(size), new Float64Array(size)];
  a[P.indexOf(momentum(from))] = 1;
  const made = pulses.map((it, i) => ({ ...it, pulse: ladder.pulse(it.kind), T: it.t * ladder.rate, c: 2 * it.pair, phase: i === pulses.length - 1 ? phase : 0 }));
  const slope = (t, x, y) => {
    const [u, v] = [new Float64Array(size), new Float64Array(size)];
    for (const { pulse, T, c, phase: f } of made) {
      const w = abs(t - T) < 8 * pulse.width ? 0.5 * pulse.rabi * exp(-((t - T) ** 2) / (2 * pulse.width ** 2)) : 0;
      if (w < 1e-13) continue;
      for (let i = 0; i + 1 < size; i++) {
        // from P to P + 2, in the interaction picture: e^{i[(P + 2 + q)² − (P + q)²]t} e^{−i(4ct − φ)}
        const g = 4 * (P[i] + 1 + q - c) * t + f;
        const [k, s] = [w * cos(g), w * sin(g)];
        u[i + 1] += k * y[i] + s * x[i];
        v[i + 1] += s * y[i] - k * x[i];
        u[i] += k * y[i + 1] - s * x[i + 1];
        v[i] += -s * y[i + 1] - k * x[i + 1];
      }
    }
    return [u, v];
  };
  const t0 = Math.min(...made.map((it) => it.T - 8 * it.pulse.width));
  const windows = made.map((it) => [it.T - 8 * it.pulse.width, it.T + 8 * it.pulse.width]).sort((m, n) => m[0] - n[0]);
  let t = t0;
  for (const [start, end] of windows) {
    t = max(t, start);
    const n = ceil(max(end - t, 0) / step);
    const h = (end - t) / max(n, 1);
    const go = (x, d, s) => x.map((v, i) => v + s * d[i]);
    for (let k = 0; k < n; k++, t += h) {
      const [p1, q1] = slope(t, a, b);
      const [p2, q2] = slope(t + h / 2, go(a, p1, h / 2), go(b, q1, h / 2));
      const [p3, q3] = slope(t + h / 2, go(a, p2, h / 2), go(b, q2, h / 2));
      const [p4, q4] = slope(t + h, go(a, p3, h), go(b, q3, h));
      a = a.map((v, i) => v + (h / 6) * (p1[i] + 2 * p2[i] + 2 * p3[i] + p4[i]));
      b = b.map((v, i) => v + (h / 6) * (q1[i] + 2 * q2[i] + 2 * q3[i] + q4[i]));
    }
  }
  return (r) => { const i = P.indexOf(momentum(r)); return [a[i], b[i]]; };
}

test("a flight through any pulses is what integrating the Schrödinger equation from end to end gives, phases included", () => {
  const flights = [
    [{ duration: 10, spread: 4 }, [split(300), mirror(1400), split(2511)], 1.1],
    [{ duration: 6, spread: 8 }, [split(300), mirror(900, 1), mirror(1500, -1), split(1800, 0), split(2300, 1)], 2.3], // short enough to leak
    [{ duration: 30, spread: 8 }, [split(300), mirror(1000), split(1700)], 0], // and too long for the cloud
  ];
  for (const [settings, pulses, phase] of flights) {
    const ladder = new Ladder(settings);
    const cloud = ladder.start(0);
    const out = ladder.fly(cloud, pulses, phase).at(-1);
    for (const j of [ladder.half, ladder.half + 13, ladder.half - 40]) {
      const true_ = integrate(ladder, pulses, ladder.q[j], 0, phase);
      for (let r = RUNGS.low + 1; r < RUNGS.high; r++) {
        const [x, y] = true_(r);
        near(out.re[at(r)][j], x, 2e-4, `${settings.duration} µs, rung ${r}, q ${ladder.q[j].toFixed(3)}, real:`);
        near(out.im[at(r)][j], y, 2e-4, `${settings.duration} µs, rung ${r}, q ${ladder.q[j].toFixed(3)}, imaginary:`);
      }
    }
  }
});
test("pulses as close as the game lets them be act as one after the other", () => {
  const ladder = new Ladder({ duration: 8, spread: 4 });
  const gap = BENCH.apart * 8;
  const pulses = [split(1000), split(1000 + gap)];
  const out = ladder.fly(ladder.start(0), pulses).at(-1);
  for (const j of [ladder.half, ladder.half + 30]) {
    const true_ = integrate(ladder, pulses, ladder.q[j], 0, 0);
    for (const r of [0, 1]) near(out.re[at(r)][j] ** 2 + out.im[at(r)][j] ** 2, true_(r).reduce((s, v) => s + v * v, 0), 0.003);
  }
});
test("no atom is lost, and the phase of the light moves nothing but shares of the outputs", () => {
  for (const settings of [{ duration: 7, spread: 2 }, { duration: 20, spread: 8 }]) {
    const ladder = new Ladder(settings);
    const pulses = [split(300), mirror(900), split(1500), mirror(2100)];
    const before = ladder.fly(ladder.start(0), pulses).at(-2);
    const f = ladder.fringe(before, pulses.at(-1));
    for (const phase of [0, 1, 2.5]) {
      const shares = f(phase);
      near(shares.reduce((s, v) => s + v, 0), 1, 1e-4);
      ladder.shares(ladder.hit(before, pulses.at(-1), phase)).forEach((v, i) => near(shares[i], v, 1e-6));
    }
  }
});
test("a loop that closes late loses its fringe as a Gaussian of how far the clouds are apart", () => {
  for (const spread of [2, 4]) {
    const ladder = new Ladder({ duration: 7, spread });
    const height = (late) => arrange(ladder, [split(300), mirror(1500), split(2700 + late)]).height;
    const whole = height(0);
    assert.ok(whole > 0.98);
    for (const late of [-40, -15, 10, 25, 60]) {
      const phase = 4 * ladder.sigma * ladder.rate * late; // rms, in rad: k_eff times the spread times the delay
      near(height(late) / whole, exp((-phase * phase) / 2), 0.012, `${spread} mm/s, ${late} µs late`);
    }
  }
});
test("where the clouds are, and what gravity writes, in the lab's own units", () => {
  const ladder = new Ladder({ duration: 10, spread: 2 });
  near(ladder.recoil, 0.065079, 1e-6); // µm/µs
  near(ladder.size, 1.054571817e-34 / (2 * 4.002603254 * 1.66053906892e-27 * 2e-3) * 1e6, 1e-7, "the least width in µm");
  const T = 1200;
  const loop = arrange(ladder, [split(300), mirror(300 + T), split(300 + 2 * T)]);
  near(loop.join.gap, 0, 1e-9);
  near(abs(loop.join.fall), 2 * ladder.k * 9.80665e-6 * T * T, 1e-9, "k_eff g T²");
  near(abs(loop.join.fall), 115.8, 0.1);
  // k_eff g T T' (T + T')/2·… for four pulses 0, T, T + T', 2T + T' with splitters only: k_eff g T (T + T').
  const four = [0, 500, 1300, 1800].map((t) => split(300 + t));
  near(abs(arrange(ladder, four).join.fall), 2 * ladder.k * 9.80665e-6 * 500 * 1300, 1e-6);
  // The same from the flight: a phase k_eff g t²/2 on each pulse moves the fringe by it.
  const at_ = (it) => ladder.k * 9.80665e-6 * it.t ** 2 * 1e-3; // a thousandth of g, so that it stays under a turn
  let cloud = ladder.start(0, { at: 300 });
  for (const it of loop.pulses.slice(0, -1)) cloud = ladder.hit(cloud, it, at_(it));
  const f = ladder.fringe(cloud, loop.pulses.at(-1));
  const peak = (g) => { let [x, y] = [0, 0]; for (let i = 0; i < 24; i++) { const p = (2 * PI * i) / 24; x += g(p)[at(1)] * cos(p); y += g(p)[at(1)] * sin(p); } return Math.atan2(y, x); };
  const moved = peak((p) => f(p + at_(loop.pulses.at(-1)))) - peak(loop.shares);
  near(abs(((moved + 3 * PI) % (2 * PI)) - PI), 0.1158, 0.002);
});
test("the picture holds every atom, each cloud where the plain sum of its flight puts it", () => {
  const ladder = new Ladder({ duration: 10, spread: 2 });
  const pulses = [split(300), mirror(1400)];
  const all = ladder.fly(ladder.start(0, { at: 300 }), pulses);
  for (const [stage, t] of [[0, 100], [1, 1200], [2, 2900]]) {
    const out = new Float32Array(3 * ladder.points);
    ladder.look(all[stage], t, out, 0);
    let sum = 0;
    const halves_ = [0, 0];
    const centre = [0, 0];
    for (let l = 0; l < ladder.points; l++) {
      const x = (l - ladder.points / 2) * ladder.dx;
      sum += out[3 * l];
      halves_[+(x > 0)] += out[3 * l];
      centre[+(x > 0)] += out[3 * l] * x;
    }
    near(sum, 1, 2e-3);
    if (stage === 1) for (const i of [0, 1]) near(centre[i] / halves_[i], (i ? 1 : -1) * ladder.recoil * 900, 0.3, "µm");
    if (stage === 0) near(centre[1] / halves_[1], ladder.recoil * 200, 0.3, "µm");
  }
  for (const [duration, spread] of [[5, 8], [60, 1]]) assert.equal(new Ladder({ duration, spread }).p.spread, spread);
  assert.throws(() => new Ladder({ spread: 40, window: 2000, points: 256 }), /too few/);
});
test("a mixture is made of the two states it is taken apart into", () => {
  for (const [a, d, c] of [[0.5, 0.5, [0, 0.5]], [0.3, 0.1, [0.1, -0.05]], [0.2, 0.7, [0, 0]], [0.4, 0.4, [0, 0]], [0.7, 0.2, [0, 0]]]) {
    const parts = halves(a, d, c);
    const sum = (f) => parts.reduce((s, it) => s + f(...it), 0);
    near(sum((w, u) => w * (u[0] ** 2 + u[1] ** 2)), a, 1e-12);
    near(sum((w, u, v) => w * (v[0] ** 2 + v[1] ** 2)), d, 1e-12);
    near(sum((w, u, v) => w * (u[0] * v[0] + u[1] * v[1])), c[0], 1e-12);
    near(sum((w, u, v) => w * (u[1] * v[0] - u[0] * v[1])), c[1], 1e-12);
  }
});
test("the correlation of a pair is what a sum over both atoms' velocities gives", () => {
  const ladder = new Ladder({ duration: 12, spread: 4 });
  const pulses = [mirror(1400), split(2508)];
  const it = arrange(ladder, pulses, { pairs: true });
  // Every fourth velocity of either atom, straight from the amplitudes of both ways.
  const ways = (phase) => [0, 1].map((r) => ladder.fly(ladder.start(r, { at: 300, smallest: 300 }), pulses, phase).at(-1));
  const E = (phase, theirs = 0, all = false) => {
    const [A, B] = [ways(phase), ways(theirs)];
    let [same, other] = [0, 0];
    for (let i = 0; i < ladder.n; i += 4) {
      for (let j = 0; j < ladder.n; j += 4) {
        const w = ladder.weight[i] * ladder.weight[j];
        for (const a of [0, 1]) {
          for (const b of [0, 1]) {
            const z = (c, r, q) => [c.re[at(r)][q], c.im[at(r)][q]];
            const [p, q, r, s] = [z(A[1], a, i), z(B[0], b, j), z(A[0], a, i), z(B[1], b, j)];
            const x = p[0] * q[0] - p[1] * q[1] + r[0] * s[0] - r[1] * s[1];
            const y = p[0] * q[1] + p[1] * q[0] + r[0] * s[1] + r[1] * s[0];
            if (a === b) same += w * (x * x + y * y);
            else other += w * (x * x + y * y);
          }
        }
      }
    }
    return (same - other) / (all ? grid ** 2 : same + other) / (all ? 2 : 1);
  };
  let grid = 0;
  for (let i = 0; i < ladder.n; i += 4) grid += ladder.weight[i];
  const values = Array.from({ length: 24 }, (_, i) => E((2 * PI * i) / 24));
  near((max(...values) - min(...values)) / 2, it.contrast, 0.005);
  // S from the four correlations themselves, with every pair counted.
  const quarter = PI / 2;
  const S = (x) => { const e = [E(x, 0, true), E(x + quarter, 0, true), E(x, quarter, true), E(x + quarter, quarter, true)]; const all = e.reduce((a, b) => a + b, 0); return max(...e.map((v) => abs(all - 2 * v))); };
  near(max(...Array.from({ length: 24 }, (_, i) => S((2 * PI * i) / 48))), it.S, 0.01);
});
test("S keeps to its bounds: 2√2 for perfect waves, 2 for answers carried along, and less where atoms leak or never meet", () => {
  const turn = (f) => Array.from({ length: 49 }, (_, i) => f((2 * PI * i) / 48));
  near(chsh(turn((a) => cos(a)), turn((a) => cos(a - PI / 2))), 2 * sqrt(2), 0.005);
  // With one setting alone these answers have a perfect fringe too. The second setting gives them away.
  const carried = (b) => turn((a) => { let s = 0; for (let k = 0; k < 7200; k++) { const l = (2 * PI * (k + 0.5)) / 7200; s += Math.sign(cos(a - l)) * Math.sign(cos(b - l)); } return s / 7200; });
  near(chsh(carried(0), carried(PI / 2)), 2, 0.01);
  near(chsh(turn(cos), turn(() => 0)), sqrt(2), 0.005);
  const of = (duration, late = 0) => arrange(new Ladder({ duration, spread: 2 }), [mirror(1400), split(2500 + late)], { pairs: true });
  assert.ok(of(10).S > 2.7 && of(10).S < 2 * sqrt(2));
  const short = of(5); // it leaks: the pairs that stay agree as well as ever, but all of them count
  assert.ok(short.contrast > 0.98 && short.S < 2 * sqrt(2) * short.contrast - 0.15, `${short.contrast} ${short.S}`);
  assert.ok(of(10, 150).S < 0.1);
});

// --- the game --------------------------------------------------------------------------------------------------------------------------
const puzzle = (more = {}) => new Puzzle({ ...defaults(run("interferometer").demo), ...more });
const place = (it, kind, t, x = 0) => {
  it.grab(kind, t, x, 5);
  it.drop();
};
test("each level's answer closes it and uses no more than there is, and its goal is out of reach with nothing done", () => {
  LEVELS.forEach((level, i) => {
    const solved = puzzle({ level: i + 1, bench: "answer" });
    const f = solved.frame();
    for (const kind of ["mirror", "splitter"]) assert.ok(level.answer.pulses.filter((it) => it.kind === kind).length <= level.left[kind], level.name);
    if (level.goal === undefined) return;
    assert.ok(f.won, `${level.name}: ${f.value}`);
    assert.deepEqual(f.solved, {}, "an answer that was shown does not count");
    const bare = puzzle({ level: i + 1 });
    bare.show = false;
    assert.ok(!bare.frame().won, level.name);
  });
});
test("each level's answer can be placed by hand, and then it counts", () => {
  LEVELS.forEach((level, i) => {
    if (level.goal === undefined) return;
    const it = puzzle({ level: i + 1, duration: level.answer.duration });
    const { ladder } = it;
    for (const p of level.answer.pulses) {
      // On the wide level a pulse is aimed: just above the cloud with the lower momentum of its pair, or just below the other.
      const before = [...level.given, ...level.answer.pulses].filter((o) => o.t < p.t);
      const way = ladder.ways([0], before, 0.02).find((w) => [p.pair, p.pair + 1].includes(w.rungs.at(-1)));
      const x = level.rungs ? ladder.where(way, before, 300, p.t) + (way.rungs.at(-1) === p.pair ? 2 : -2) : 0;
      place(it, p.kind, p.t, x);
    }
    const f = it.frame();
    assert.ok(f.won, `${level.name}: ${f.value}, ${f.fall}`);
    assert.deepEqual(f.solved, { [i + 1]: true });
  });
});
test("two splitters side by side are no loop, on any level, however high their fringe", () => {
  for (const [level, more] of [[1, []], [2, []], [6, []], [8, ["mirror"]]]) {
    const it = puzzle({ level, duration: 7 });
    for (const kind of [...more, "splitter"]) place(it, kind, 300);
    const f = it.frame();
    assert.ok(f.value > 0.9 && f.widest < 10, `${level}: ${f.value} at ${f.widest} µm`);
    assert.deepEqual([f.closed, f.won], [level !== 8 || f.value >= 2.5, false]);
    if (f.closed) assert.match(run("interferometer").demo.tell(f, it.params).story, /never more than \d/);
  }
});
test("clouds that end a millimetre apart have no fringe, and one that has left the picture does not come back in", () => {
  // Up through three more pairs and down again, on one arm only. Its velocities have to be close enough to tell 1.2 mm from nothing.
  const pulses = [split(300), mirror(340, 1), mirror(380, 2), mirror(420, 3), mirror(2000, 3), mirror(2040, 2), mirror(2080, 1), split(2120)];
  const it = puzzle({ level: 9, duration: 10, spread: 2 });
  it.own = pulses.map((p, id) => ({ ...p, id }));
  const f = it.frame();
  assert.ok(abs(f.gap) > 600, `${f.gap} µm`);
  assert.ok(f.height < 0.01, String(f.height));
  // The upper cloud is then 0.6 to 0.7 mm up. All that the picture holds must be where some way leads.
  const N = f.points;
  const column = 200;
  const t = BENCH.from + ((column + 0.5) * (BENCH.to - BENCH.from)) / BENCH.columns;
  const places = f.lines.map(({ points }) => { const i = max(points.findLastIndex(([s]) => s <= t), 0); const [[s, x], [u, y]] = [points[i], points[i + 1]]; return x + ((y - x) * (t - s)) / (u - s); });
  let [sum, astray] = [0, 0];
  for (let l = 0; l < N; l++) {
    const x = (l - N / 2) * f.dx;
    const d = f.data[3 * (column * N + l)];
    sum += d;
    if (!places.some((y) => abs(x - y) < 40)) astray += d;
  }
  near(sum, 1, 0.01);
  assert.ok(astray < 0.01, String(astray));
});
test("the two trade-offs are real: long pulses miss a warm cloud, short ones leak, and two splitters far apart are no mirror", () => {
  const height = (duration, level, pulses) => arrange(new Ladder({ duration, spread: level.spread }), pulses).height;
  const warm = LEVELS[4];
  const all = [...warm.given, ...warm.answer.pulses];
  assert.ok(height(20, warm, all) < 0.8 && height(7, warm, all) > 0.94);
  assert.ok(height(4, LEVELS[0], all) < height(7, LEVELS[0], all) - 0.05);
  const pair = (gap) => [split(300), split(1400 - gap / 2), split(1400 + gap / 2), split(2500)];
  assert.ok(height(7, LEVELS[5], pair(21)) > 0.95 && height(7, LEVELS[5], pair(120)) < 0.6);
});
test("pulses keep apart, out of the dark and within their time, and a longer duration pushes them", () => {
  const it = puzzle({ level: 3, duration: 20 });
  place(it, "mirror", 1500);
  assert.equal(it.own.at(-1).t, 1150 - 20, "to the nearer end of the dark");
  place(it, "mirror", 1160);
  assert.equal(it.own.at(-1).t, 1130 - 60);
  place(it, "mirror", 2000);
  assert.equal(it.own.length, 4, "none are left");
  const { params } = it;
  it.set({ ...params, duration: 50 }, ["duration"]);
  const times = it.own.map((p) => p.t).sort((a, b) => a - b);
  times.forEach((t, i) => i && assert.ok(t - times[i - 1] >= 150 - 1e-9, String(times)));
  assert.ok(times.every((t) => t <= 1100 || t >= 1900), String(times));
});
test("the player's pulses keep the player's distance, also after a look at the answer", () => {
  const it = puzzle({ level: 6, duration: 7 });
  for (const t of [1389, 1411]) place(it, "splitter", t);
  const go = (more) => { const params = { ...it.params, ...more }; it.set(params, Object.keys(more)); };
  go({ level: 1 });
  go({ duration: 60 });
  go({ bench: "answer" });
  go({ level: 6 });
  go({ bench: "yours" });
  const times = it.frame().pulses.map((p) => p.t);
  times.forEach((t, i) => i && assert.ok(t - times[i - 1] >= 180 - 1e-9, String(times)));
});
test("a press takes hold of a pulse near it, dragging moves it, and only up or down gives it other clouds", () => {
  const it = puzzle({ level: 7, duration: 10 });
  it.grab("mirror", 900, 45, 10);
  it.drop();
  assert.deepEqual([it.own.at(-1).t, it.own.at(-1).pair], [900, 1], "above the upper cloud");
  it.grab("splitter", 905, -200, 10);
  assert.equal(it.own.length, 2);
  it.drag(1005, -200);
  assert.deepEqual([it.own.at(-1).t, it.own.at(-1).pair], [1000, 1]);
  it.drag(1005, -60);
  assert.equal(it.own.at(-1).pair, -1, "under the lower cloud");
  it.drag(1100, null);
  assert.deepEqual([it.own.at(-1).t, it.own.at(-1).pair], [1095, -1], "by its handle it only moves in time");
  it.drop();
  it.climb(1);
  it.nudge(-3);
  assert.deepEqual([it.own.at(-1).t, it.own.at(-1).pair], [1092, 0]);
  it.grab("remove", 1090, 0, 10);
  assert.equal(it.own.length, 1);
  it.grab("remove", 300, 0, 10);
  assert.equal(it.own.length, 1, "the given pulse stays");
});
test("the first level shows itself until it is touched, and each level keeps its pulses", () => {
  const it = puzzle();
  const heights = [0, 0.5, 1.5].map((t) => (it.seek(t), it.frame().height));
  assert.ok(heights[0] > 0.95 && heights[2] < 0.05 && heights[1] < heights[0], String(heights));
  assert.equal(puzzle({ bench: "answer" }).frame().show, false, "an answer that is asked for stands still");
  place(it, "mirror", 1300);
  assert.deepEqual([it.show, it.frame().pulses.length], [false, 2]);
  const { params } = it;
  it.set({ ...params, level: 2 }, ["level"]);
  assert.equal(it.frame().pulses.length, 1);
  it.set({ ...params, level: 1 }, ["level"]);
  assert.equal(it.frame().pulses.length, 2);
  it.clear();
  assert.equal(it.frame().pulses.length, 1);
});
test("the free bench can be emptied and refilled, at the ends of every setting", () => {
  for (const [duration, spread] of [[5, 8], [60, 1], [60, 8]]) {
    const it = puzzle({ level: 9, duration, spread });
    assert.equal(it.frame().pulses.length, 3);
    it.clear();
    assert.equal(it.frame().pulses.length, 0);
    for (let i = 0; i < 6; i++) it.insert(i % 2 ? "mirror" : "splitter");
    const f = it.frame();
    assert.ok(Number.isFinite(f.height) && f.outs.length > 0);
    assert.ok(f.pulses.length >= 5);
  }
});

parse('<body><div id="a"></div></body>');
const spot = ([clientX, clientY], more = {}) => ({ pointerId: 1, pointerType: "mouse", button: 0, clientX, clientY, ...more });
test("in a page: a press starts it, a drag moves the pulse, the keys work, and an answer gives way to a hand", async () => {
  const view = mount($("a"), "interferometer", { play: false, params: { duration: 10 } });
  settle([$("a")]);
  await pass(2);
  await view.settled();
  const { canvas } = view.main;
  const [w, h] = [canvas.clientWidth, canvas.clientHeight];
  const now = () => view.shown.frame.pulses.map((it) => it.t);
  canvas.fire("pointerdown", spot([0.35 * w, 0.4 * h]));
  await view.settled();
  assert.deepEqual([view.shown.frame.show, now().length, view.shown.frame.held], [false, 2, true]);
  const [, was] = now();
  canvas.fire("pointermove", spot([0.45 * w, 0.4 * h]));
  canvas.fire("pointerup", spot([0.45 * w, 0.4 * h]));
  await view.settled();
  const [, then] = now();
  assert.ok(then > was + 200 && !view.shown.frame.held, `${was} to ${then}`);
  assert.ok(canvas.fire("keydown", { key: "ArrowRight" }).stopped);
  await view.settled();
  near(abs(now()[1] - then), 1, 1e-6);
  canvas.fire("keydown", { key: "Delete" });
  await view.settled();
  assert.equal(now().length, 1);
  view.set({ bench: "answer" });
  await view.settled();
  assert.equal(view.readings.closed, 1);
  canvas.fire("pointerdown", spot([0.35 * w, 0.4 * h]));
  canvas.fire("pointerup", spot([0.35 * w, 0.4 * h]));
  await view.settled();
  assert.deepEqual([view.params.bench, now().length], ["yours", 2]);
  view.destroy();
});
test("time runs along the longer side, and a place in the picture leads back to itself", async () => {
  const demo = run("interferometer").demo;
  const { hand } = demo.pictures.stage;
  for (const [w, h] of [[1000, 560], [380, 640], [440, 260]]) {
    const { frame, params } = run("interferometer");
    const got = [];
    const view = { act: (...a) => got.push(a), set() {} };
    const state = { frame, params, w, h, room: 50, head: 50, keep: {} };
    hand.down({ x: w / 2, y: h / 2 }, state, view);
    hand.move({ x: w / 2 + 20, y: h / 2 + 20 }, state, view);
    const [[, , t], [, u]] = got;
    assert.ok(t > 700 && t < 2500 && u > t, `${w} by ${h}: ${t}, ${u}`);
    assert.equal(hand.down({ x: w / 2, y: 2 }, state, view), false, "words are no place for a pulse");
  }
});
