// The density matrix that can be pulled at: against closed forms, against general solvers that share nothing with it, and through a page.
//
//     node tests/js/demos/density-matrix.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import * as qm from "../../../js/qmkit.js";
import * as rho_ from "../../../demos/density-matrix.js";
import { mount, run } from "../../../demos/index.js";
import { randomFrom } from "../../../demos/kit/run.js";

const near = (a, b, tol, what = "") => assert.ok(Math.abs(a - b) <= tol, `${what} ${a} is not ${b} to ${tol}`);
const apart = (a, b) => a.reduce((most, v, i) => Math.max(most, Math.abs(v - b[i])), 0);
const same = (a, b, tol, what) => assert.ok(Math.max(apart(a.re, b.re), apart(a.im, b.im)) <= tol, `${what ?? ""} apart by ${Math.max(apart(a.re, b.re), apart(a.im, b.im))}`);
const lowest = (rho) => Math.min(...qm.matrix.eigh(rho).values);
const random = randomFrom(5);
const normal = () => Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());
const wave = (n) => {
  const [re, im] = [Array.from({ length: n }, normal), Array.from({ length: n }, normal)];
  const size = Math.hypot(...re, ...im);
  return { re: Float64Array.from(re, (v) => v / size), im: Float64Array.from(im, (v) => v / size) };
};
const mixed = (n, states) => {
  const parts = states.map(([w, psi]) => [w, qm.density.pure(psi)]);
  return { n, re: parts[0][1].re.map((_, q) => parts.reduce((s, [w, r]) => s + w * r.re[q], 0)), im: parts[0][1].im.map((_, q) => parts.reduce((s, [w, r]) => s + w * r.im[q], 0)) };
};
const anyMatrix = (n, rank = n) => {
  const w = Array.from({ length: rank }, () => 0.1 + random());
  const sum = w.reduce((a, b) => a + b);
  return mixed(n, w.map((v) => [v / sum, wave(n)]));
};
const put = (rho, i, j, [x, y]) => {
  const out = { n: rho.n, re: rho.re.slice(), im: rho.im.slice() };
  [out.re[i * rho.n + j], out.re[j * rho.n + i], out.im[i * rho.n + j], out.im[j * rho.n + i]] = [x, x, y, -y];
  return out;
};

// --- the density matrix ------------------------------------------------------------------------------------------------------------------
test("the disc of an entry is just where the matrix stays one: no negative eigenvalue inside, one outside", () => {
  for (const n of [2, 3, 4]) {
    for (let k = 0; k < 8; k++) {
      const rho = anyMatrix(n);
      const [i, j] = [k % (n - 1), n - 1];
      const { at, r } = rho_.room(rho, i, j);
      assert.ok(Math.hypot(rho.re[i * n + j] - at[0], rho.im[i * n + j] - at[1]) < r, "where it is now lies in it");
      for (let a = 0; a < 7; a++) {
        const edge = (s) => [at[0] + s * r * Math.cos(a), at[1] + s * r * Math.sin(a)];
        assert.ok(lowest(put(rho, i, j, edge(0.999))) > 0);
        near(lowest(put(rho, i, j, edge(1))), 0, 1e-12);
        assert.ok(lowest(put(rho, i, j, edge(1.001))) < 0);
      }
      const far = rho_.pullAlone(rho, i, j, [3, -4]);
      near(lowest(far), 0, 1e-12, "pulled too far it stops at the edge");
      const near_ = rho_.pullAlone(rho, i, j, [at[0] + r / 2, at[1]]);
      same(near_, put(rho, i, j, [at[0] + r / 2, at[1]]), 1e-15);
    }
    const pure = { n, ...qm.density.pure(wave(n)) };
    if (n > 2) near(rho_.room(pure, 0, 1).r, 0, 2e-6, "a pure state has no room"); // the root of a rounding error
  }
});

test("when the rest gives way, no density matrix with that entry is nearer", () => {
  for (const n of [2, 3, 4]) {
    for (let k = 0; k < 12; k++) {
      const rho = k % 2 ? anyMatrix(n) : { n, ...qm.density.pure(wave(n)) };
      const [i, j] = [0, 1 + (k % (n - 1))];
      const long = [0.1, 0.3, 0.45][k % 3];
      const z = [long * Math.cos(k), long * Math.sin(k)];
      const X = rho_.pullAll(rho, i, j, z);
      near(X.re[i * n + j], z[0], 1e-6);
      near(X.im[i * n + j], z[1], 1e-6);
      near(rho_.trace(X), 1, 1e-12);
      assert.ok(lowest(X) > -1e-12);
      // X is the nearest of a convex set if every other one, Y, lies beyond the plane through X: Tr (ρ − X)(Y − X) ≤ 0.
      for (let m = 0; m < 40; m++) {
        const parts = [1 + random(), random(), random()].map((w) => { // pure states that all have the entry z: a_i a_j* = z
          const share = long + (0.5 - long) * random(); // |a_i|² + |a_j|² = 1 − left, and |a_i||a_j| = |z|
          const [a, left] = [Math.sqrt(share), 1 - share - long ** 2 / share];
          const b = long / a;
          const psi = { re: new Float64Array(n), im: new Float64Array(n) };
          const rest = wave(n);
          [psi.re[i], psi.re[j], psi.im[j]] = [a, (b * z[0]) / long, (-b * z[1]) / long];
          const others = Array.from({ length: n }, (_, q) => q).filter((q) => q !== i && q !== j);
          const size = Math.hypot(...others.flatMap((q) => [rest.re[q], rest.im[q]]));
          for (const q of others) [psi.re[q], psi.im[q]] = [(rest.re[q] / size) * Math.sqrt(left), (rest.im[q] / size) * Math.sqrt(left)];
          if (n === 2) { // nothing else to hold the rest, so the two chances are what they must be
            const p = (1 + Math.sqrt(1 - 4 * long * long)) / 2;
            [psi.re[0], psi.re[1], psi.im[1]] = [Math.sqrt(p), z[0] / Math.sqrt(p), -z[1] / Math.sqrt(p)];
          }
          return [w, psi];
        });
        const sum = parts.reduce((s, [w]) => s + w, 0);
        const Y = mixed(n, parts.map(([w, psi]) => [w / sum, psi]));
        near(Y.re[i * n + j], z[0], 1e-12);
        let inner = 0;
        for (let q = 0; q < n * n; q++) inner += (rho.re[q] - X.re[q]) * (Y.re[q] - X.re[q]) + (rho.im[q] - X.im[q]) * (Y.im[q] - X.im[q]);
        assert.ok(inner < 2e-6, `${n} levels: ${inner}`);
      }
    }
  }
  // One qubit that is certainly in 0: the bars come together just far enough.
  const X = rho_.pullAll({ n: 2, re: Float64Array.of(1, 0, 0, 0), im: new Float64Array(4) }, 0, 1, [0, 0.4]);
  near(X.re[0], 0.5 + Math.sqrt(0.25 - 0.16), 1e-6);
  const top = rho_.pullAll(anyMatrix(3), 0, 2, [0, 9]);
  near(Math.hypot(top.re[2], top.im[2]), 0.5, 6e-3, "no arrow is longer than ½");
});

test("a bar moved keeps a pure state pure and every arrow in step with its bars", () => {
  for (const n of [2, 3, 4]) {
    const pure = { n, ...qm.density.pure(wave(n)) };
    const it = rho_.weigh(pure, 1, 0.7);
    near(it.re[n + 1], 0.7, 1e-12);
    near(rho_.trace(it), 1, 1e-12);
    near(qm.density.purity(it), 1, 1e-12);
    const some = anyMatrix(n);
    const other = rho_.weigh(some, 0, 0.2);
    const strength = ({ re, im }) => Math.hypot(re[1], im[1]) / Math.sqrt(re[0] * re[n + 1]);
    near(strength(other), strength(some), 1e-12);
    for (const p of [0, 1]) near(rho_.trace(rho_.weigh(rho_.weigh(some, 0, p), 0, 0.4)), 1, 1e-12);
    near(rho_.weigh(rho_.weigh(some, 0, 1), 0, 0.4).re[0], 0.4, 1e-12);
  }
});

test("the entanglement of mixtures: Werner states, pure states and what one qubit does alone", () => {
  const bell = rho_.startOf({ system: "pair", start: "ends" });
  for (const p of [0, 0.2, 0.4, 0.7, 0.95]) {
    const werner = { n: 4, re: bell.re.map((v, q) => p * v + (q % 5 ? 0 : (1 - p) / 4)), im: bell.im };
    near(rho_.concurrence(werner), Math.max(0, (3 * p - 1) / 2), 1e-7);
  }
  for (let k = 0; k < 10; k++) {
    const psi = wave(4);
    near(rho_.concurrence({ n: 4, ...qm.density.pure(psi) }), qm.density.concurrence(psi), 1e-6);
  }
  const [a, b] = [anyMatrix(2), anyMatrix(2)];
  near(rho_.concurrence({ n: 4, ...qm.matrix.kron(a, b) }), 0, 1e-7);
});

/** ρ after a time t by small steps of Runge and Kutta, with every matrix written out. The energies are in turns. */
function slowly(rho, energies, jumps, t) {
  const { n } = rho;
  const { multiply, dagger, sum } = qm.matrix;
  const H = new Float64Array(n * n);
  energies.forEach((e, k) => (H[k * (n + 1)] = 2 * Math.PI * e));
  const rate = (r) => sum([
    [{ re: 0, im: -1 }, multiply(H, r)], [{ re: 0, im: 1 }, multiply(r, H)],
    ...jumps.flatMap((L) => {
      const LL = multiply(dagger(L), L);
      return [[1, multiply(multiply(L, r), dagger(L))], [-0.5, multiply(LL, r)], [-0.5, multiply(r, LL)]];
    }),
  ]);
  const steps = 1500;
  const dt = t / steps;
  let r = { re: rho.re, im: rho.im };
  for (let s = 0; s < steps; s++) {
    const k1 = rate(r);
    const k2 = rate(sum([[1, r], [dt / 2, k1]]));
    const k3 = rate(sum([[1, r], [dt / 2, k2]]));
    const k4 = rate(sum([[1, r], [dt, k3]]));
    r = sum([[1, r], [dt / 6, k1], [dt / 3, k2], [dt / 3, k3], [dt / 6, k4]]);
  }
  return r;
}
const unit = (n, entries, rate) => {
  const L = new Float64Array(n * n);
  for (const [to, from, v = 1] of entries) L[to * n + from] = v * Math.sqrt(rate);
  return L;
};
test("time does to it what the Lindblad equation says", () => {
  const [g, k] = [0.3, 0.2];
  const cases = {
    qubit: [unit(2, [[0, 0, 0.5], [1, 1, -0.5]], 2 * g), unit(2, [[0, 1]], k)], // σz/√2 instead of the two results: the same loss
    three: [...[0, 1, 2].map((s) => unit(3, [[s, s]], g)), unit(3, [[0, 1]], k), unit(3, [[1, 2]], k)],
    pair: [unit(4, [[0, 0, 0.5], [1, 1, 0.5], [2, 2, -0.5], [3, 3, -0.5]], 2 * g), unit(4, [[0, 0, 0.5], [1, 1, -0.5], [2, 2, 0.5], [3, 3, -0.5]], 2 * g),
      unit(4, [[0, 1], [2, 3]], k), unit(4, [[0, 2], [1, 3]], k)],
  };
  for (const [system, jumps] of Object.entries(cases)) {
    const it = run("density-matrix", { system, dephase: g, relax: k }, { seed: 1 });
    // Shaped by hand first, so that it is no special matrix, and then a while.
    it.seek(0.4);
    it.act("grab", 0, 1);
    it.act("pull", 0.1, 0.25, "give");
    it.act("letGo");
    const { n, re, im } = structuredClone(it.frame);
    it.seek(2.1);
    same(it.frame, slowly({ n, re, im }, rho_.SYSTEMS[system].turns, jumps, 1.7), 1e-7, system);
  }
  // Closed forms: the corner of a Bell pair fades twice as fast as one qubit's arrow, and entanglement goes with it.
  const bell = run("density-matrix", { system: "pair", start: "ends", dephase: 0.25 });
  bell.seek(3);
  near(Math.hypot(bell.frame.re[3], bell.frame.im[3]), 0.5 * Math.exp(-2 * 0.25 * 3), 1e-12);
  near(bell.readings.entanglement, Math.exp(-2 * 0.25 * 3), 1e-6);
  near(bell.readings.firstPurity, 0.5, 1e-12);
  const three = run("density-matrix", { dephase: 0.25 });
  three.seek(3);
  near(Math.hypot(three.frame.re[1], three.frame.im[1]), Math.exp(-0.75) / 3, 1e-12);
  // However long it is left alone after a hand was on it, it goes on, and it settles at the lowest state.
  const down = run("density-matrix", { relax: 0.5 });
  assert.equal(down.end, 10);
  down.act("measure", false);
  assert.equal(down.end, Infinity);
  down.seek(5000);
  near(down.frame.re[0], 1, 1e-12);
});

test("a measurement that nobody reads changes nothing for the other qubit, and one that is read does", () => {
  const start = { system: "pair", start: "ends", dephase: 0, energies: "alike" };
  const it = run("density-matrix", start, { seed: 3 });
  it.act("grab", 0, 1);
  it.act("pull", 0.1, 0.15, "give"); // some matrix or other
  const before = it.frame;
  it.act("measure", false);
  same(it.frame.parts[1], before.parts[1], 1e-15);
  near(Math.hypot(it.frame.parts[0].re[1], it.frame.parts[0].im[1]), 0, 1e-15);
  near(it.frame.entangled, 0, 1e-6);
  const found = [0, 0];
  const mean = new Float64Array(4);
  const TRIES = 3000;
  for (let seed = 0; seed < TRIES; seed++) {
    const one = new rho_.Pulled(it.params, { random: randomFrom(seed) });
    one.grab(0, 0);
    one.pull(0.3, 0); // 00 less likely than 11
    one.measure(true);
    const { event, parts, purity } = one.frame();
    found[event.found]++;
    parts[1].re.forEach((v, q) => (mean[q] += v / TRIES));
    if (seed < 5) near(purity, 1, 1e-12);
  }
  near(found[0] / TRIES, 0.3, 0.03);
  near(mean[0], 0.3, 0.03, "on average the second one is as it was");
  const levels = run("density-matrix", {}, { seed: 2 });
  levels.act("measure", true);
  const { re, event } = levels.frame;
  assert.equal(re[event.found * 4], 1);
  near(event.chance, 1 / 3, 1e-12);
});

test("the starts are what they say", () => {
  const { frame } = run("density-matrix", { system: "three", start: "against" });
  for (const [q, v] of frame.re.entries()) near(v, q % 4 ? -1 / 6 : 1 / 3, 1e-12);
  near(run("density-matrix", { system: "pair", start: "mixed" }).readings.entropy, 2, 1e-12);
  const bell = run("density-matrix", { system: "pair", start: "ends" }).readings;
  assert.deepEqual([bell.purity, bell.firstPurity, bell.secondPurity].map((v) => +v.toFixed(9)), [1, 0.5, 0.5]);
  for (const k of [0, 1]) {
    // Which entries of the whole add up to one of a part, as the picture lights them.
    const rho = anyMatrix(4);
    const part = qm.density.partialTrace(rho, { dims: [2, 2], keep: k });
    for (let q = 0; q < 4; q++) near(rho_.summed(k, [q >> 1, q & 1]).reduce((s, [a, b]) => s + rho.re[4 * a + b], 0), part.re[q], 1e-15);
  }
});

// --- in a page ---------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');
const shown = async () => {
  settle([$("a")]);
  await pass(3);
};
const BOX = { w: 300, h: 200 };
const spot = ({ x, y }, more = {}) => ({ clientX: x, clientY: y, pointerId: 1, pointerType: "mouse", button: 0, ...more });

test("arrows and bars are pulled with a pointer or with keys, and time stands still meanwhile", async () => {
  const view = mount($("a"), "density-matrix", { seed: 1, play: true });
  await shown();
  const { canvas } = view.main;
  const middle = (i, j) => {
    const on = rho_.layout(view.shown.frame, BOX);
    return { x: on.x + (j + 0.5) * on.cell, y: on.y + (i + 0.5) * on.cell, half: 0.45 * on.cell };
  };
  const entry = (i, j) => [view.shown.frame.re[3 * i + j], view.shown.frame.im[3 * i + j]];
  const { x, y, half } = middle(0, 1);
  assert.ok(canvas.fire("pointerdown", spot({ x, y })) && !view.playing);
  canvas.fire("pointermove", spot({ x: x - 0.8 * half, y: y - 0.2 * half }));
  await view.settled();
  assert.deepEqual(view.shown.frame.held, [0, 1]);
  near(entry(0, 1)[0], -0.4, 1e-4);
  near(entry(0, 1)[1], 0.1, 1e-4);
  canvas.fire("pointerup", spot({ x, y }));
  await view.settled();
  assert.equal(view.shown.frame.held, null);
  // Below the diagonal everything is upside down.
  const under = middle(2, 0);
  canvas.fire("pointerdown", spot({ x: under.x, y: under.y - 0.3 * half }));
  canvas.fire("pointerup", spot(under));
  await view.settled();
  near(entry(0, 2)[1], -0.15, 1e-4);
  const bar = middle(1, 1);
  canvas.fire("pointerdown", spot(bar));
  canvas.fire("pointerup", spot(bar));
  await view.settled();
  near(entry(1, 1)[0], 0.5, 1e-9);
  // From the bar, one cell up and back down, then taken hold of and pulled up by five steps.
  for (const key of ["ArrowUp", "ArrowDown", "Enter", ...Array(5).fill("ArrowUp"), "Enter"]) assert.ok(canvas.fire("keydown", { key }).stopped, key);
  await view.settled();
  near(entry(1, 1)[0], 0.6, 1e-9);
  assert.equal(view.shown.frame.held, null);
  assert.ok(!canvas.fire("pointerdown", spot({ x: 2, y: 2 })).stopped);
  // Held still, a pure state does not move, and the words say why.
  view.set({ way: "stay", start: "ends" });
  view.reset();
  await view.settled();
  const corner = middle(0, 2);
  canvas.fire("pointerdown", spot({ x: corner.x - half / 2, y: corner.y }));
  canvas.fire("pointerup", spot(corner));
  await view.settled();
  near(entry(0, 2)[0], -0.25, 1e-9); // the middle level is empty, so nothing leans on this one
  view.set({ start: "superposition" });
  await view.settled();
  const all = view.shown.frame.re.slice();
  canvas.fire("pointerdown", spot({ x: x - half / 2, y }));
  canvas.fire("pointerup", spot({ x, y }));
  await view.settled();
  assert.ok(apart(view.shown.frame.re, all) < 1e-5);
  assert.match(view.caption, /does not move/);
  // A cell of a larger matrix that a smaller one does not have.
  view.set({ system: "pair" });
  await view.settled();
  for (const key of Array(6).fill(["ArrowDown", "ArrowRight"]).flat()) canvas.fire("keydown", { key });
  view.set({ system: "qubit", way: "give" });
  await view.settled();
  for (const key of ["Enter", "ArrowUp", "Enter"]) canvas.fire("keydown", { key });
  await view.settled();
  near(view.shown.frame.re[3], 0.52, 1e-9);
  view.destroy();
});
