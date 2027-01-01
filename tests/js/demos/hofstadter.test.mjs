// The Hofstadter lab: the bands, the gaps and their Chern numbers, the strip, the wave on the lattice, and what a hand does to it.
//
//     node tests/js/demos/hofstadter.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import lab, { BESSEL, DT, Hofstadter, NX, NY, SHOWN, SITES, currents, edgeOf, hop, latticeOf, launch, start, step } from "../../../demos/hofstadter.js";
import { bands, butterfly, edges, fraction, gcd, levels, mainGap, tridiagonal } from "../../../demos/parts/harper.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { Run } from "../../../demos/kit/run.js";
import { still } from "../../../demos/index.js";

const { PI, abs, cos, hypot, max, min, sin, sqrt } = Math;
const near = (a, b, tol, words = "") => assert.ok(abs(a - b) <= tol, `${words}: ${a}, not ${b} ± ${tol}`);
const run = (more = {}) => new Hofstadter({ ...defaults(lab), ...more });
const middle = ({ re, im }) => re.reduce(([x, y], v, i) => {
  const w = v * v + im[i] ** 2;
  return [x + w * (i % NX), y + w * Math.floor(i / NX)];
}, [0, 0]);
/** Numbers that look random and are the same every time. */
const any = (seed) => ({ re: Float64Array.from({ length: SITES }, (_, i) => sin(seed + 1.3 * i * i)), im: Float64Array.from({ length: SITES }, (_, i) => cos(seed * 2 + 0.7 * i * i)) });
const blank = () => ({ re: new Float64Array(SITES), im: new Float64Array(SITES) });

test("eigenvalues and vectors of a matrix with three diagonals", () => {
  const n = 24;
  const d = Float64Array.from({ length: n }, (_, i) => sin(5 * i));
  const e = Float64Array.from({ length: n }, (_, i) => (i === 9 ? 0 : cos(3 * i))); // in two pieces
  const { values, z } = tridiagonal(d, e, true);
  const only = tridiagonal(d, e).values;
  for (let k = 0; k < n; k++) {
    const v = z.subarray(k * n, k * n + n);
    near(only[k], values[k], 1e-13, "with and without vectors");
    if (k) assert.ok(values[k] >= values[k - 1]);
    for (let i = 0; i < n; i++) near(d[i] * v[i] + (i ? e[i - 1] * v[i - 1] : 0) + (i < n - 1 ? e[i] * v[i + 1] : 0), values[k] * v[i], 1e-13, "Av = λv");
    for (let l = 0; l <= k; l++) near(v.reduce((s, x, i) => s + x * z[l * n + i], 0), l === k ? 1 : 0, 1e-13, "they stand at right angles");
  }
});

test("bands: known ones, and none reaches past its edges anywhere in the zone", () => {
  assert.deepEqual(bands(0, 1).map((b) => b.map((v) => +v.toFixed(12))), [[-4, 4]]);
  const r8 = 2 * sqrt(2);
  for (const [i, [a, b]] of [[-r8, 0], [0, r8]].entries()) bands(1, 2)[i].forEach((v, k) => near(v, [a, b][k], 1e-14, "1/2"));
  // 1/3: the roots of E³ − 6E ± 4 = 0
  const third = bands(1, 3).flat();
  [-1 - sqrt(3), -2, 1 - sqrt(3), -(1 - sqrt(3)), 2, 1 + sqrt(3)].forEach((v, i) => near(third[i], v, 1e-13, "1/3"));
  // Two known sums: of the energies, which is 0, and of their squares, which is 4 for each row
  for (const [p, q] of [[1, 4], [2, 5], [3, 7], [7, 40], [33, 100]]) {
    for (const k of [0, PI / q]) {
      const e = levels(p, q, k, k);
      near(e.reduce((s, v) => s + v, 0), 0, 1e-11, `trace at ${p}/${q}`);
      near(e.reduce((s, v) => s + v * v, 0), 4 * q, 1e-10, `squares at ${p}/${q}`);
    }
    const b = bands(p, q);
    for (let j = 0; j < 40; j++) { // where q ky is 0 or π the matrix is real, and kx may be anything
      levels(p, q, (2 * PI * j) / 40, j % 2 ? PI / q : 0).forEach((v, i) => assert.ok(v > b[i][0] - 1e-12 && v < b[i][1] + 1e-12, `band ${i + 1} at ${p}/${q}`));
    }
    b.forEach(([low, high], i) => near(low, -b[q - 1 - i][1], 1e-12, "the same upside down") ?? assert.ok(high >= low));
  }
  const a = 1 / 50; // Landau levels
  for (let n = 0; n < 3; n++) near(bands(1, 50)[n][0], -4 + 2 * PI * a * (2 * n + 1) - ((2 * PI * a) ** 2 * (2 * n * n + 2 * n + 1)) / 8, 6e-4 * (n + 1) ** 2, `Landau level ${n}`);
});

test("gaps: each is open where it is drawn, and has the Chern number of Thouless and others", () => {
  const { gaps, outline } = butterfly();
  near(outline[0][1], -4, 1e-12);
  const seen = new Map();
  for (const { chern, edge } of gaps) {
    for (const [i, [a, low, high]] of edge.entries()) {
      if (i) assert.ok(a > edge[i - 1][0]);
      if (i === 0 || i === edge.length - 1) near(low, high, 0, "closed at its ends");
      else {
        assert.ok(high > low, `open at ${a}`);
        const q = [...Array(41).keys()].slice(1).find((it) => abs(a * it - Math.round(a * it)) < 1e-10);
        const [p, all] = [Math.round(a * q), bands(Math.round(a * q), q)];
        const r = all.filter(([, top]) => top <= low + 1e-12).length;
        assert.equal((((r - p * chern) % q) + q) % q, 0, `${r} = ${q}s + ${p}·${chern}`);
        assert.ok(2 * chern < q);
        seen.set(`${p}/${q}`, (seen.get(`${p}/${q}`) ?? 0) + 1);
      }
    }
  }
  // Each open gap is there once: half of them have a positive number, and the rest are their mirror images.
  for (const [p, q] of [[1, 3], [1, 4], [2, 5], [3, 7], [3, 8], [5, 12], [7, 19]]) assert.equal(seen.get(`${p}/${q}`), q % 2 ? (q - 1) / 2 : (q - 2) / 2, `${p}/${q}`);
  for (let n = 1; n < 50; n++) {
    const [p, q] = fraction(n / 100);
    assert.equal(gcd(p, q), 1);
    const [low, high] = mainGap(p, q);
    assert.ok(high - low > 0.1, `the large gap at ${p}/${q}`);
  }
  assert.deepEqual([0.33, -0.33, 1 / 3, 0.17, 0.25, 0.32, -0.4, 0, 0.5].map((v) => fraction(v).join("/")), ["1/3", "-1/3", "1/3", "1/6", "1/4", "8/25", "-2/5", "0/1", "1/2"]);
});

test("the hop: Hermitian, with the phase that the guide gives it, and none where a site is missing", () => {
  const alpha = 0.1;
  const one = blank();
  one.re[2 * NX + 3] = 1;
  const out = blank();
  hop(one, out, latticeOf("clean"), alpha);
  near(out.re[2 * NX + 4], -cos(2 * PI * alpha * 2), 1e-15, "to the right");
  near(out.im[2 * NX + 4], -sin(2 * PI * alpha * 2), 1e-15, "to the right it is −exp(+2πi α y)");
  near(out.im[2 * NX + 2], sin(2 * PI * alpha * 2), 1e-15, "to the left the conjugate");
  assert.deepEqual([out.re[3 * NX + 3], out.im[3 * NX + 3], out.re[NX + 3]], [-1, -0, -1].map((v) => v), "up and down");
  const mask = latticeOf("corner");
  const [f, g, hf, hg] = [any(1), any(2), blank(), blank()];
  for (const it of [f, g]) for (let i = 0; i < SITES; i++) if (!mask[i]) it.re[i] = it.im[i] = 0;
  hop(f, hf, mask, 0.23);
  hop(g, hg, mask, 0.23);
  const dot = (a, b) => [a.re.reduce((s, v, i) => s + v * b.re[i] + a.im[i] * b.im[i], 0), a.re.reduce((s, v, i) => s + v * b.im[i] - a.im[i] * b.re[i], 0)];
  dot(f, hg).forEach((v, k) => near(v, dot(hf, g)[k], 1e-11, "⟨f|Hg⟩ = ⟨Hf|g⟩"));
  assert.ok(hf.re.every((v, i) => mask[i] || v === 0));
});

test("a step: keeps the norm, can be undone, and turns the phase of an energy state at the right rate", () => {
  near(BESSEL[0] + 2 * (BESSEL[2] + BESSEL[4] + BESSEL[6] + BESSEL[8] + BESSEL[10] + BESSEL[12]), 1, 1e-15, "J₀ + 2J₂ + 2J₄ + …");
  const mask = latticeOf("notch");
  const psi = any(3);
  for (let i = 0; i < SITES; i++) if (!mask[i]) psi.re[i] = psi.im[i] = 0;
  const [re, im] = [psi.re.slice(), psi.im.slice()];
  const norm = () => psi.re.reduce((s, v, i) => s + v * v + psi.im[i] ** 2, 0);
  const n = norm();
  for (let k = 0; k < 60; k++) step(psi, mask, 0.3);
  near(norm() / n, 1, 1e-13);
  assert.ok(psi.re.some((v, i) => abs(v - re[i]) > 0.1));
  for (let k = 0; k < 60; k++) step(psi, mask, 0.3, -1);
  psi.re.forEach((v, i) => near(hypot(v - re[i], psi.im[i] - im[i]), 0, 1e-12, "there and back"));
  // With no field the whole lattice has sin(k x) sin(l y) with −2 cos k − 2 cos l
  const [k, l] = [(3 * PI) / (NX + 1), (2 * PI) / (NY + 1)];
  const E = -2 * cos(k) - 2 * cos(l);
  const wave = blank();
  for (let i = 0; i < SITES; i++) wave.re[i] = sin(k * (i % NX + 1)) * sin(l * (Math.floor(i / NX) + 1));
  const first = wave.re.slice();
  for (let j = 0; j < 40; j++) step(wave, latticeOf("clean"), 0);
  first.forEach((v, i) => near(hypot(wave.re[i] - v * cos(40 * DT * E), wave.im[i] + v * sin(40 * DT * E)), 0, 1e-12, "e^{−iEt}"));
});

test("the edge: at every flux shown the wave keeps to it, goes the way of its Chern number, and passes the notch", () => {
  const all = [];
  for (let n = 100 * SHOWN[0]; n <= 100 * SHOWN[1] + 1e-9; n += 1) all.push(n / 100);
  for (const flux of all) {
    const strong = flux >= 0.06 && flux <= 0.47;
    for (const [sign, gap] of [[1, "lower"], [-1, "lower"], [1, "upper"], [-1, "upper"]]) {
      if (gap === "upper" && Math.round(100 * flux) % 6) continue; // the mirror image of a run that is done already
      const it = run({ flux: sign * flux, gap });
      const before = it.frame();
      it.seek(24);
      const f = it.frame();
      const what = `α = ${sign * flux}, ${gap} gap`;
      assert.equal(f.chern, sign * (gap === "lower" ? 1 : -1), what);
      assert.ok(f.speed * f.chern > 0.6 && abs(f.speed) <= 2, `${what}: speed ${f.speed}`);
      assert.ok((middle(f)[0] - middle(before)[0]) * f.chern > 3, `${what} went the wrong way`);
      assert.ok(before.past < 0.03 && f.past > (strong ? 0.8 : 0.6), `${what}: ${f.past} past the notch`);
      assert.ok(f.edge > (strong ? 0.9 : 0.78), `${what}: ${f.edge} on the edge`);
      near(f.norm, 1, 1e-13, what);
      near(f.energy, before.energy, 1e-12, what);
      const [p, q] = fraction(sign * flux);
      const [low, high] = mainGap(p, q).map((E) => (gap === "lower" ? E : -E)).sort((a, b) => a - b);
      assert.ok(f.energy > low && f.energy < high, `${what}: ${f.energy} is not between ${low} and ${high}`);
    }
  }
});

test("where no wave of one gap is made, the lab says so and lets one go that leaves the edge", () => {
  for (const flux of [0, 0.03, -0.02, 0.49, 0.5, -0.5]) {
    const it = run({ flux });
    assert.equal(it.frame().chern, 0);
    it.seek(24);
    const f = it.frame();
    if (abs(flux) < 0.04) assert.ok(f.edge < 0.5, `${flux}: ${f.edge}`);
    const { story, rows } = lab.tell(f, settle(lab, { flux }));
    assert.match(story, flux === 0 ? /^Without a field/ : /needs more energies/);
    assert.ok(rows.some(([name]) => name === `${f.way > 0 ? "Right" : "Left"} of the notch`));
  }
  assert.equal(launch(fraction(0.04)).chern, 1);
  assert.equal(launch(fraction(-0.48)).chern, -1);
});

test("the strip: one line crosses each large gap at the top edge, and its slope is the speed", () => {
  for (const [p, q] of [[1, 4], [1, 10], [2, 5], [-1, 3]]) {
    const { edge, gap } = edges(p, q, NY);
    const way = p < 0 ? -1 : 1;
    const inside = edge.filter(({ E }) => abs(E - (gap[0] + gap[1]) / 2) < 0.4 * (gap[1] - gap[0])); // near its ends states may dip in from a band and go back
    assert.ok(inside.length > 10 && inside.every(({ speed }) => speed * way > 0.15), `${p}/${q}`);
    assert.ok(edge.every(({ E }) => E > gap[0] && E < gap[1]));
    assert.ok(max(...inside.map((s) => s.kx)) - min(...inside.map((s) => s.kx)) < 0.05 * inside.length, "one line");
    const dk = (2 * PI) / 128;
    for (let i = 1; i < edge.length - 1; i++) {
      if (edge[i + 1].kx - edge[i - 1].kx > 2.5 * dk) continue;
      near((edge[i + 1].E - edge[i - 1].E) / (2 * dk), edge[i].speed, 0.02, "∂E/∂kx");
    }
  }
});

test("the current adds up to how fast the middle moves", () => {
  for (const params of [{}, { flux: -0.4, lattice: "corner" }, { packet: "bulk", flux: 0.05, lattice: "clean" }]) {
    const at = (t) => {
      const it = run(params);
      it.seek(t);
      return it.frame();
    };
    const [a, b, c, d, e] = [-2, -1, 0, 1, 2].map((k) => at(6 + k * DT));
    for (const [axis, j] of [[0, "jx"], [1, "jy"]]) {
      const speed = (middle(a)[axis] - 8 * middle(b)[axis] + 8 * middle(d)[axis] - middle(e)[axis]) / (12 * DT);
      near(c[j].reduce((s, v) => s + v, 0), speed, 1e-3, `${j} of ${JSON.stringify(params)}`);
    }
  }
  const still_ = run({ flux: 0 });
  const { jx } = currents({ re: still_.psi.re, im: new Float64Array(SITES) }, latticeOf("clean"), 0);
  assert.ok(jx.every((v) => v === 0), "a real wave stands still");
});

test("the bulk: a weak field turns the wave in circles, whatever the gauge, and a strong one keeps its middle in place", () => {
  const it = run({ packet: "bulk", lattice: "clean", flux: 0.04 });
  it.seek(24);
  const { trail } = it.frame();
  const span = (k) => max(...trail.map((p) => p[k])) - min(...trail.map((p) => p[k]));
  near(span(0), 2 / (2 * PI * 0.04), 0.8, "twice the radius across");
  near(span(1), 2 / (2 * PI * 0.04), 0.8, "and up");
  assert.ok(trail[10][1] > trail[0][1], "a positive charge in a field into the page turns to the left");
  const back = run({ packet: "bulk", lattice: "clean", flux: -0.04 });
  back.seek(3);
  assert.ok(back.trail.at(-1)[1] < back.trail[0][1], "and the other way in a field out of it");
  const strong = run({ packet: "bulk", lattice: "clean", flux: 0.25 });
  const from = middle(strong.frame());
  strong.seek(24);
  near(hypot(...middle(strong.frame()).map((v, k) => v - from[k])), 0, 1.3);
  // A start somewhere else, with the phase that belongs to it there, moves in the same way.
  const rise = (dy) => {
    const p = { packet: "bulk", lattice: "clean", width: 2 };
    const psi = start(p, [1, 20], {});
    const [there, a] = [blank(), 1 / 20];
    for (let i = 0; i < SITES; i++) { // moved up by dy, which in this gauge takes the phase 2π α dy x
      const j = i - dy * NX;
      if (j < 0 || j >= SITES) continue;
      const turn = 2 * PI * a * dy * (i % NX);
      there.re[i] = psi.re[j] * cos(turn) - psi.im[j] * sin(turn);
      there.im[i] = psi.re[j] * sin(turn) + psi.im[j] * cos(turn);
    }
    const before = middle(there);
    for (let k = 0; k < 20; k++) step(there, latticeOf("clean"), a);
    return middle(there).map((v, k) => v - before[k]);
  };
  rise(0).forEach((v, k) => near(v, rise(3)[k], 0.05 * abs(v) + 1e-3, "three rows up"));
});

test("cutting: the wave is off the sites that are gone, cuts outlast a new flux and a new start, and mending takes them away", () => {
  const r = new Run(lab, {}, { seed: 1 });
  r.seek(6);
  r.act("carve", false, 5, 10, 9, 10);
  assert.equal(r.frame.cut, 16 + 5);
  assert.ok(r.frame.byHand);
  near(r.frame.norm, 1, 1e-13);
  assert.ok([5, 6, 7, 8, 9].every((x) => !r.frame.mask[10 * NX + x] && r.frame.re[10 * NX + x] === 0));
  near(r.t, 6, 1e-12, "the clock goes on");
  r.set({ flux: 0.3 });
  assert.deepEqual([r.t, r.frame.cut], [0, 21]);
  r.act("restart");
  assert.equal(r.frame.cut, 21);
  r.set({ view: "current" });
  assert.equal(r.frame.cut, 21);
  r.act("carve", true, 7, 10);
  assert.equal(r.frame.cut, 20);
  r.act("mend");
  assert.deepEqual([r.frame.cut, r.frame.byHand, r.t], [16, false, 0]);
  r.act("carve", false, 0, 0, 3, 3);
  r.set({ lattice: "clean" });
  assert.equal(r.frame.cut, 0);
  // Taking everything away stops while there is still a wave to scale up.
  for (let y = 0; y < NY; y++) r.act("carve", false, 0, y, NX - 1, y);
  near(r.frame.norm, 1, 1e-12);
  assert.ok(r.frame.cut < SITES);
  r.act("carve", false, -5, 3, 40, 90); // off the lattice
  assert.ok(edgeOf(latticeOf("clean")).reduce((s, v) => s + v, 0) === SITES - (NX - 6) * (NY - 6));
});

test("the same however the time is cut, and back again", () => {
  const [a, b] = [new Run(lab, {}, { seed: 3 }), new Run(lab, {}, { seed: 3 })];
  a.seek(6);
  for (const t of [0.4, 1.7, 3.3, 9, 6]) b.seek(t);
  assert.deepEqual(a.frame.re, b.frame.re);
  assert.deepEqual(a.frame.trail, b.frame.trail);
});

test("a hand: a press cuts, a drag goes on cutting, and the butterfly picks a flux and a gap", () => {
  const { hand } = lab.pictures.stage;
  const [w, h] = [900, 520];
  const calls = [];
  const view = { act: (...a) => calls.push(["act", ...a]), set: (p) => calls.push(["set", p]) };
  const state = { frame: new Run(lab).frame, params: defaults(lab), w, h, room: 44, keep: {} };
  const found = { lattice: null, fly: null };
  for (let x = 4; x < w; x += 8) {
    for (let y = 4; y < h; y += 8) {
      calls.length = 0;
      if (hand.down({ x, y }, state, view)) found[calls[0][0] === "act" ? "lattice" : "fly"] ??= [x, y];
      assert.equal(hand.up(null, state), calls.length > 0);
      if (calls[0]?.[0] === "set") {
        const { flux, gap } = calls[0][1];
        assert.ok(abs(flux) <= 0.5 && abs(100 * flux - Math.round(100 * flux)) < 1e-9 && ["lower", "upper"].includes(gap));
        settle(lab, calls[0][1]);
      }
    }
  }
  assert.ok(found.lattice && found.fly);
  calls.length = 0;
  const [x, y] = found.lattice;
  hand.down({ x: x + 100, y: y + 200 }, state, view);
  hand.move({ x: x + 160, y: y + 200 }, state, view);
  hand.up(null, state);
  assert.equal(hand.move({ x: x + 200, y: y + 200 }, state, view), false);
  assert.deepEqual(calls.map(([, name, there]) => [name, there]), [["carve", false], ["carve", false]]);
  assert.deepEqual(calls[1].slice(3, 5), calls[0].slice(3, 5), "from where the last one was");
});

test("keys go from site to site and cut one out, as a press does", () => {
  const { hand } = lab.pictures.stage;
  const calls = [];
  const view = { act: (...a) => calls.push(a) };
  const run = new Run(lab);
  const state = { frame: run.frame, params: defaults(lab), keep: {} };
  assert.equal(hand.key("a", state, view), false);
  hand.key("ArrowDown", state, view);
  const [x, y] = state.keep.keys;
  hand.key("ArrowDown", state, view);
  hand.key("ArrowLeft", state, view);
  assert.deepEqual([state.keep.keys, calls.length], [[x - 1, y - 1], 0]);
  hand.key("Enter", state, view);
  assert.deepEqual(calls, [["carve", !run.frame.mask[(y - 1) * NX + x - 1], x - 1, y - 1]]);
  for (let k = 0; k < NX; k++) hand.key("ArrowLeft", state, view);
  assert.deepEqual(state.keep.keys, [0, y - 1], "and stop at the edge");
  assert.ok(hand.leave(null, state) && !state.keep.keys);
  hand.key(" ", state, view);
  assert.deepEqual(state.keep.keys, [0, y - 1], "where they were before");
});

test("words and pictures in every state", () => {
  for (const params of [...Object.values(lab.presets), { flux: 0.02 }, { flux: 0.5 }, { flux: -1 / 3, lattice: "corner", view: "current" }, { packet: "bulk", flux: 0, view: "density" }]) {
    const r = new Run(lab, params, { seed: 1 });
    r.seek(5);
    assert.doesNotMatch(JSON.stringify(lab.tell(r.frame, r.params)), /NaN|undefined|null/);
    assert.ok(Object.values(r.readings).every(Number.isFinite), JSON.stringify(r.readings));
  }
  for (const theme of ["dark", "light"]) {
    for (const [width, height] of [[900, 520], [440, 260], [360, 520]]) {
      for (const picture of ["stage", "chart"]) {
        const svg = still(lab, { theme, time: 8, width, height, picture, params: { view: "current" } });
        assert.match(svg, /^<svg /);
        assert.doesNotMatch(svg, /NaN|undefined/);
      }
    }
  }
});
