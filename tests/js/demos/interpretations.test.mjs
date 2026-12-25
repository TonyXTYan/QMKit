// Interpretations: what the demo says is what it does. Above all that the pilot wave's paths come from the guiding equation and still end on
// the dots that Born's rule gave.
//
//     node tests/js/demos/interpretations.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { still } from "../../../demos/kit/still.js";
import { PASS, SCREEN, Stories, VIEWS, fired } from "../../../demos/interpretations.js";
import { Phases, prior } from "../../../demos/parts/bets.js";
import { SlitWave } from "../../../demos/parts/slit-paths.js";
import * as qm from "../../../js/qmkit.js";

const demo = find("interpretations");
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const settings = (more = {}) => ({ ...defaults(demo), ...more });
const shares = (n) => Array.from({ length: n }, (_, i) => (i + 0.5) / n);
/** The corners of what the sliders reach, and the start. */
const CORNERS = [{}, ...[4, 10].flatMap((separation) => [1, 3].flatMap((width) => [0.6, 1.6].map((wave) => ({ separation, width, wave }))))];

test("the velocity is Im(ψ′/ψ) of the wave that is drawn, which is the library's", () => {
  for (const p of [{}, { open: "upper" }, { separation: 4, width: 3 }]) {
    const wave = new SlitWave(settings(p));
    for (const t of [0, 0.3 * wave.end, wave.end]) {
      for (const y of [-9.1, -3.4, -0.02, 0.7, 5.5]) {
        const h = 1e-4;
        const { re, im } = wave.psi(Float64Array.from([y - h, y, y + h]), t);
        const [dre, dim] = [(re[2] - re[0]) / (2 * h), (im[2] - im[0]) / (2 * h)];
        const size = re[1] ** 2 + im[1] ** 2;
        if (size < 1e-20) continue;
        const v = (re[1] * dim - im[1] * dre) / size;
        near(wave.velocity(y, t), v, 1e-5 * (1 + Math.abs(v)), `y = ${y}, t = ${t}`);
      }
    }
  }
});

test("a path keeps its share of |ψ|² below it, so it ends on the dot with that share", () => {
  // On a line, paths that never meet can only keep their order, so the share of the chance below each stays. The equation is not told so.
  for (const p of CORNERS) {
    const wave = new SlitWave(settings(p));
    for (const u of shares(40)) {
      const path = wave.path(wave.starts.place(u));
      near(path.at(-1)[1], wave.lands.place(u), 5e-6, `${JSON.stringify(p)}, u = ${u}`);
      near(path.at(-1)[0], wave.end, 1e-12);
    }
  }
});

test("a wave on a grid, whose slope is taken from its points, moves the particles in the same way", () => {
  const wave = new SlitWave(settings());
  const grid = qm.Grid.periodic({ n: 4096, length: 160 });
  const steps = 1600;
  const dt = wave.end / steps / 2;
  const stepper = qm.evolve1d.splitStep({ grid, V: new Float64Array(grid.n), dt });
  const from = shares(24).map((u) => wave.starts.place(u));
  const at = from.slice();
  /** Im(ψ′/ψ) at y from the cubic through the four nearest points. */
  const slope = ({ re, im }) => (y) => {
    const s = (y - grid.x[0]) / grid.dx;
    const i = Math.floor(s);
    const f = s - i;
    const w = [(-f * (f - 1) * (f - 2)) / 6, ((f + 1) * (f - 1) * (f - 2)) / 2, (-(f + 1) * f * (f - 2)) / 2, ((f + 1) * f * (f - 1)) / 6];
    const d = [-(3 * f * f - 6 * f + 2) / 6, (3 * f * f - 4 * f - 1) / 2, -(3 * f * f - 2 * f - 2) / 2, (3 * f * f - 1) / 6];
    let [a, b, da, db] = [0, 0, 0, 0];
    for (let n = 0; n < 4; n++) {
      const q = i - 1 + n;
      a += w[n] * re[q];
      b += w[n] * im[q];
      da += (d[n] * re[q]) / grid.dx;
      db += (d[n] * im[q]) / grid.dx;
    }
    return (a * db - b * da) / (a * a + b * b);
  };
  let psi = wave.psi(grid.x, 0);
  for (let i = 0; i < steps; i++) {
    const half = stepper.step(psi, 1);
    const next = stepper.step(half, 1);
    const [v0, v1, v2] = [psi, half, next].map(slope);
    at.forEach((y, n) => {
      const a = v0(y);
      const b = v1(y + a * dt);
      const c = v1(y + b * dt);
      at[n] = y + ((a + 2 * b + 2 * c + v2(y + 2 * dt * c)) * dt) / 3;
    });
    psi = next;
  }
  from.forEach((y, n) => near(at[n], wave.path(y).at(-1)[1], 2e-3, `from ${y}`));
});

test("one slit: the paths open like the packet does, y − c in proportion to its width", () => {
  const wave = new SlitWave(settings({ open: "upper" }));
  const [c] = wave.centres;
  const packet = qm.packets.freeGaussian({ sigma0: wave.sigma, x0: c });
  for (const u of [0.02, 0.3, 0.5, 0.9]) {
    const path = wave.path(wave.starts.place(u));
    for (const [t, y] of path) near(y, c + ((path[0][1] - c) * packet.sigma(t)) / wave.sigma, 1e-5);
  }
});

test("no two paths meet, and with both slits open none crosses the middle", () => {
  for (const p of CORNERS) {
    const wave = new SlitWave(settings(p));
    const paths = shares(60).map((u) => wave.path(wave.starts.place(u)));
    const at = (path, t) => {
      const i = Math.max(path.findIndex((q) => q[0] >= t), 1);
      const [a, b] = [path[i - 1], path[i]];
      return a[1] + ((b[1] - a[1]) * (t - a[0])) / (b[0] - a[0]);
    };
    for (let i = 1; i <= 40; i++) {
      const now = paths.map((path) => at(path, (wave.end * i) / 40));
      for (let n = 1; n < now.length; n++) assert.ok(now[n] > now[n - 1], `${JSON.stringify(p)}: ${n} at ${i}/40`);
    }
    for (const path of paths) assert.ok(path.every(([, y]) => y * path[0][1] > 0));
  }
});

test("fringes stand λL/d apart once they are far enough from the slits", () => {
  const wave = new SlitWave(settings({ separation: 7, width: 1, distance: 22 }));
  const y = Float64Array.from({ length: 4801 }, (_, i) => i / 200 - 12);
  const p = wave.density(y, wave.end);
  const peaks = [...y.keys()].filter((i) => i && i < y.length - 1 && p[i] > p[i - 1] && p[i] > p[i + 1]).map((i) => y[i]);
  near((peaks.at(-1) - peaks[0]) / (peaks.length - 1), wave.fringe, 0.04);
});

test("the dots are drawn from |ψ|² on the screen, and the ends of the paths are the dots", () => {
  const run = new Stories(settings({ rate: "1000", paths: 400 }), { random: randomFrom(7) });
  run.advance(8);
  const f = run.frame();
  assert.equal(f.hits, 8000);
  assert.equal(f.bins.reduce((a, b) => a + b, 0), f.hits);
  let chi = 0;
  const { bins, reach } = SCREEN;
  f.bins.forEach((n, i) => {
    const expected = f.hits * run.share(-reach + (2 * reach * i) / bins, -reach + (2 * reach * (i + 1)) / bins);
    chi += (n - expected) ** 2 / expected;
  });
  assert.ok(chi / (bins - 1) < 1.6, `χ² per bin ${chi / (bins - 1)}`);
  near(run.share(-reach, reach), 1, 1e-9);
  // The paths that are kept are those of the first 400 dots, in their order.
  const start = new Stories(settings({ rate: "1000", paths: 400 }), { random: randomFrom(7) });
  start.advance(PASS.last);
  const first = start.frame();
  assert.equal(first.paths.length, 400);
  first.paths.forEach((path, i) => near(path.at(-1)[1], first.dots[2 * i], 1e-5));
  assert.ok(first.off < 1e-5 && first.crossed === 0 && first.met === first.checked);
  // Starts are spread as |ψ|² too, and both slits get their half.
  const upper = first.paths.filter((path) => path[0][1] > 0).length;
  near(upper / 400, 0.5, 0.09);
});

test("all four pictures have the same dots in the same places", () => {
  const seen = VIEWS.map(([show]) => {
    const svg = still(demo, { params: { show }, seed: 4, time: 9.45, width: 900, height: 500 });
    const grain = /fill="(#[0-9a-f]{6})"/.exec(/<rect x="[^"]*" y="[^"]*" width="(2\.\d+|3\.\d+)" height="\1" fill="#[0-9a-f]{6}"/.exec(svg)[0])[1];
    return [...svg.matchAll(/<rect x="([^"]*)" y="([^"]*)" width="([^"]*)" height="\3" fill="(#[0-9a-f]{6})"/g)].filter((m) => m[4] === grain).map((m) => `${m[1]} ${m[2]}`);
  });
  assert.equal(seen[0].length, new Set(seen[0]).size);
  assert.ok(seen[0].length > 40);
  for (const dots of seen) assert.deepEqual(dots, seen[0]);
});

test("a pass starts with one particle and later brings more, and a seed gives the same run however its time is cut up", () => {
  assert.deepEqual([0, 1, 2, 3, 4, 5, 30].map((n) => fired(n, "more")), [1, 1, 1, 2, 3, 5, 400]);
  assert.equal(fired(5, "10"), 10);
  const [once, bits] = [new Run(demo, {}, { seed: 5 }), new Run(demo, {}, { seed: 5 })];
  once.seek(9.7);
  for (let i = 1; i <= 91; i++) bits.seek((9.7 * i) / 91);
  assert.deepEqual(once.frame, bits.frame);
  // What is only looked at in another way starts nothing anew.
  assert.equal(once.set({ show: "qbism", branches: 5 }), "look");
  assert.equal(once.set({ rate: "100" }), "kept");
  assert.equal(once.set({ wave: 0.9 }), "fresh");
});

test("Copenhagen's wave goes with the result, two others keep theirs, and QBism draws none", () => {
  const waves = (time) => VIEWS.map(([show]) => (still(demo, { params: { show }, seed: 4, time, width: 900, height: 500 }).match(/<image/g) ?? []).length);
  assert.deepEqual(waves(3.4), [1, 1, 1, 0]);
  assert.deepEqual(waves(3.65), [0, 1, 1, 0]);
});

test("the branches' weights add up to 1 however many are drawn", () => {
  const { sums } = new Stories(settings(), { random: randomFrom(1) }).frame();
  near(sums[0], 0, 1e-12);
  near(sums.at(-1), 1, 1e-9);
  assert.ok(sums.every((v, i) => !i || v >= sums[i - 1]));
});

test("in many worlds the bright branch ends at the height of the new dot, and the next landing splits it there", () => {
  for (const branches of [3, 9, 25]) {
    let before = null;
    for (const time of [0.95, 1.95, 2.95, 3.95, 4.95]) {
      const svg = still(demo, { params: { show: "many-worlds", branches }, seed: 4, time, width: 900, height: 500 });
      const said = `${branches} branches, t = ${time}:`;
      // The followed dot and the end of its branch are the two discs of this size, and the branch is the line that is drawn last.
      const discs = [...svg.matchAll(/d="M([\d.]+) ([\d.]+)A3\.2 3\.2 /g)].map((m) => m.slice(1).map(Number));
      assert.equal(discs.length, 2, said);
      const [dot, end] = discs;
      assert.ok(end[0] > dot[0] + 50, said);
      near(end[1], dot[1], 0.011, said);
      const [, from, to] = [...svg.matchAll(/d="M[\d.]+ ([\d.]+)L[\d.]+ ([\d.]+)"/g)].at(-1).map(Number);
      near(to, end[1], 0.011, said);
      if (before !== null) near(from, before, 0.011, said);
      before = end[1];
    }
  }
});

test("an agent's bets follow Bayes's rule, worked out here the long way round", () => {
  const wave = new SlitWave(settings());
  const reach = SCREEN.reach;
  const n = 1200;
  const h = (2 * reach) / n;
  const y = Float64Array.from({ length: n }, (_, i) => -reach + (i + 0.5) * h);
  /** The chance per length on the screen when the upper slit's wave is turned by φ, from the library's packets. */
  const turned = (angle) => {
    const [low, high] = wave.centres.map((x0) => qm.packets.freeGaussian({ sigma0: wave.sigma, x0 }).psi(y, wave.end));
    const [c, s] = [Math.cos(angle), Math.sin(angle)];
    const p = y.map((_, i) => (low.re[i] + c * high.re[i] - s * high.im[i]) ** 2 + (low.im[i] + s * high.re[i] + c * high.im[i]) ** 2);
    const all = p.reduce((a, b) => a + b, 0) * h;
    return p.map((v) => v / all);
  };
  const angles = Array.from({ length: 90 }, (_, j) => (2 * Math.PI * (j + 0.3)) / 90);
  const given = angles.map(turned);
  const phases = new Phases(wave, reach);
  const cells = [610, 455, 780, 602, 1010, 433, 590];
  for (const first of [prior({}), prior({ sure: 6 }), prior({ sure: 3, phase: 1 })]) {
    phases.clear();
    for (let seen = 0; seen <= cells.length; seen++) {
      const weights = angles.map((angle, j) => first(angle) * cells.slice(0, seen).reduce((p, i) => p * given[j][i], 1));
      const sum = weights.reduce((a, b) => a + b, 0);
      const bets = phases.chances(phases.bets(first), phases.parts(y));
      for (const i of [3, 300, 555, 600, 700, 1111]) near(bets[i], weights.reduce((s, w, j) => s + w * given[j][i], 0) / sum, 1e-6, `after ${seen} dots`);
      near(bets.reduce((a, b) => a + b, 0) * h, 1, 1e-4);
      if (seen < cells.length) phases.see(y[cells[seen]]);
    }
  }
});

test("bets hang together: what an agent expects to bet after the next dot is what they bet now", () => {
  const phases = new Phases(new SlitWave(settings()), SCREEN.reach);
  const n = 600;
  const h = (2 * SCREEN.reach) / n;
  const places = Float64Array.from({ length: n }, (_, i) => -SCREEN.reach + (i + 0.5) * h);
  const parts = phases.parts(places);
  for (const first of [prior({}), prior({ sure: 6 })]) {
    phases.clear();
    phases.see(1.2);
    const told = phases.told.slice();
    const now = phases.bets(first);
    const later = [0, 0, 0];
    phases.chances(now, parts).forEach((p, i) => {
      phases.told.set(told);
      phases.see(places[i]);
      phases.bets(first).forEach((v, k) => (later[k] += v * p * h));
    });
    now.forEach((v, k) => near(later[k], v, 1e-3));
  }
});

test("two agents with different first bets come together over the same dots, near |ψ|², unless one has ruled the phase out", () => {
  const run = new Stories(settings(), { random: randomFrom(11) });
  const first = run.frame().bets;
  assert.ok(first.apart > 0.2);
  // Alice bets without fringes at first, with one top. Bob has a dark middle.
  const tops = (bars) => bars.filter((v, i) => i && i < bars.length - 1 && v > bars[i - 1] && v >= bars[i + 1]).length;
  assert.equal(tops(first.shown[0]), 1);
  assert.ok(first.shown[1][24] < 0.3 * Math.max(...first.shown[1]));
  run.advance(14);
  const f = run.frame();
  assert.ok(f.hits > 400 && f.bets.apart < 0.01, `${f.hits} dots, ${f.bets.apart} apart`);
  const { bins, reach } = SCREEN;
  const step = (2 * reach) / bins;
  for (const bars of f.bets.shown) {
    near(bars.reduce((a, b) => a + b, 0) * step, 1, 0.01);
    const off = bars.reduce((s, v, i) => s + Math.abs(v * step - run.share(i * step - reach, (i + 1) * step - reach)) / 2, 0);
    assert.ok(off < 0.05, `${off} from |ψ|²`);
  }
  // Someone who gives weight to phases near π only never gets there.
  const some = new Stories(settings({ rate: "10" }), { random: randomFrom(11) });
  some.advance(9);
  const shut = (angle) => (Math.abs(angle - Math.PI) < 0.5 ? 1 : 0);
  const middle = (who) => some.phases.chances(some.phases.bets(who), some.phases.parts(Float64Array.of(0)))[0];
  assert.equal(some.phases.seen, 90);
  assert.ok(middle(shut) < 0.2 * middle(prior({})), `${middle(shut)}, ${middle(prior({}))}`);
  assert.ok(middle(prior({ sure: 6 })) > 0.9 * middle(prior({})));
  // How sure Bob was can be changed on the way, as if it had been so from the start.
  const [a, b] = [6, 2].map((sure) => new Stories(settings({ sure }), { random: randomFrom(5) }));
  a.advance(3.8);
  b.advance(3.8);
  assert.notDeepEqual(a.frame().bets, b.frame().bets);
  assert.equal(a.set({ ...settings(), sure: 2 }, ["sure"]), true);
  assert.deepEqual(a.frame().bets, b.frame().bets);
  // One slit has no phase to be unsure of.
  near(new Stories(settings({ open: "upper" }), { random: randomFrom(1) }).frame().bets.apart, 0, 1e-12);
});

test("a press on a picture shows it alone, and another brings all four back", () => {
  const { hand } = demo.pictures.stage;
  const state = { w: 1200, h: 640, room: 56, params: settings(), keep: {} };
  const sent = [];
  const view = { set: (it) => sent.push(it) };
  const tap = (x, y, to = [x, y]) => {
    hand.down({ x, y }, state, view);
    hand.up({ x: to[0], y: to[1] }, state, view);
  };
  tap(200, 200);
  tap(900, 200);
  tap(200, 480);
  tap(900, 480);
  tap(900, 480, [900, 300]); // a scroll
  state.params = settings({ show: "qbism" });
  tap(300, 300);
  assert.deepEqual(sent.map((it) => it.show), ["copenhagen", "many-worlds", "pilot-wave", "qbism", "all"]);
});
