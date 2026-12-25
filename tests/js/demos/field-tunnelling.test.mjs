// Tunnelling by diagrams: the sums against closed forms, where the series fails, what the first diagrams say, and the loop.
//
//     node tests/js/demos/field-tunnelling.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import lab, { Meetings, corrected } from "../../../demos/field-tunnelling.js";
import { continued, edge, exact, growth, over, series, size2, slices, sums } from "../../../demos/parts/wall-sums.js";
import { amplitudes, forms, gauss, phases, round, stronger, table, turns } from "../../../demos/parts/wall-loop.js";
import { defaults } from "../../../demos/kit/define.js";

const { abs, cos, cosh, hypot, sin, sinh, sqrt } = Math;
const near = (a, b, tol, words = "") => assert.ok(abs(a - b) <= tol, `${words}: ${a}, not ${b} ± ${tol}`);
const same = (u, v, tol, words) => u.forEach((x, i) => near(x, v[i], tol, words));
const over1 = ([x, y]) => [x / (x * x + y * y), -y / (x * x + y * y)];

test("thin walls: the closed forms of Zielinski, Simenel and McGlynn", () => {
  for (const [strength, p] of [[0.3, 2], [1.6, 0.6], [9, 0.2]]) {
    const T = over1([1, strength / (2 * p)]);
    const wall = slices({ wall: "thin", strength });
    same(exact(wall, p).T, T, 1e-14, "one wall");
    same(continued(sums(series(wall, p, { most: 2 }).T)), T, 1e-9, "three diagrams are enough");
    near(growth(wall, p), strength / (2 * p), 1e-14);
    for (const gap of [0.4, 3]) {
      const c = [strength * cos(gap * p), strength * sin(gap * p)];
      const d = [4 * p, strength];
      const bottom = [c[0] ** 2 - c[1] ** 2 + d[0] ** 2 - d[1] ** 2, 2 * c[0] * c[1] + 2 * d[0] * d[1]];
      const two = slices({ wall: "two", strength, gap });
      const T2 = over1(bottom).map((v) => 16 * p * p * v);
      same(exact(two, p).T, T2, 1e-13, "two walls");
      same(continued(sums(series(two, p, { most: 4 }).T)), T2, 1e-7, "five diagrams are enough");
    }
  }
});

test("a block, for both spins, and nothing is lost", () => {
  for (const [height, width, p] of [[1, 1, 0.8], [0.4, 2, 1.5], [1.8, 0.5, 0.3]]) {
    const E = hypot(1, p);
    const U = (1 + height) ** 2 - 1;
    for (const [spin, k2, lean] of [["zero", p * p - U, (2 * p * p - U) / (2 * p)], ["half", (E - height) ** 2 - 1, p - (height * E) / p]]) {
      const k = sqrt(abs(k2));
      const [c, s] = k2 > 0 ? [cos(k * width), sin(k * width) / k] : [cosh(k * width), sinh(k * width) / k];
      const wall = slices({ wall: "block", spin, height, width });
      const { T, R } = exact(wall, p, { spin });
      near(size2(T), 1 / (c * c + lean * lean * s * s), 1e-5, spin);
      near(size2(T) + size2(R), 1, 1e-12);
      if (growth(wall, p, { spin }) < 0.9) same(sums(series(wall, p, { spin, most: 300 }).T).at(-1), T, 1e-9, "the plain sum");
      same(continued(sums(series(wall, p, { spin, most: 12 }).T)), T, 1e-6, "continued");
    }
  }
  near(edge({ wall: "block", spin: "half", height: 1, width: 1 }), 1.118, 1e-3, "where the series fails, as Fleming and Simenel have it");
  near(over(1), sqrt(3), 1e-15);
});

/** The textbook vertex on the mass shell with momentum transfer q², by Feynman parameters. */
const triangle = (q2, M) => gauss(60).reduce((s, [y, w]) => s + gauss(60).reduce((t, [v, u]) => t + (w * u * y) / (y * y - v * (1 - v) * y * y * q2 + (1 - y) * M * M), 0), 0) / (16 * Math.PI ** 2);

test("the loop round a weak wall is the triangle diagram", () => {
  for (const [p, M] of [[0.3, 1], [1.2, 1], [0.3, 0.4], [2, 2.5]]) {
    const g = 1e-5; // each half of the wall
    const t = turns({ p, g, a: 0, M }, forms({ p, g, a: 0, M }));
    const all = [0, 1].map((i) => t.stronger[i] + t.spread[i]);
    // a wall of strength λ turns the even wave by −λ/2p; forward is even + odd, backward even − odd
    near((-(all[0] + all[1]) * p) / g, triangle(0, M), 2e-6, "forward");
    near((-(all[0] - all[1]) * p) / g, triangle(-4 * p * p, M), 2e-6, "backward");
    near(stronger(M), triangle(0, M), 1e-9, "stronger");
  }
});

test("loops: nothing depends on how the energy is shared, one wall is two that touch, and nothing is lost", () => {
  const it = { p: 0.8, g: 2, a: 1.5, M: 1 };
  const [x, y] = [0.4, 0.6].map((split) => round({ ...it, split, shells: gauss(48), turns: gauss(32) }));
  x.forEach((form, odd) => form.forEach((v, k) => near(v, y[odd][k], 1e-11)));
  const values = (setting, which = "all") => corrected({ ...setting, mu: 1 }, forms(setting, which), which);
  // from lattice.py, where φ's Green function comes from a matrix
  near(values({ p: 0.3, g: 1.5, a: 0, M: 1 }).parts.wall, -0.00902, 1e-5);
  near(values({ p: 0.8, g: 3, a: 1.5, M: 1 }).parts.wall, -0.02625, 1e-5);
  near(values({ p: 0.3, g: 1.5, a: 0, M: 1 }).parts.cloud, 0.02666, 2e-5);
  near(values({ p: 0.8, g: 3, a: 1.5, M: 1 }).parts.cloud, 0.06769, 2e-5);
  const [one, touching] = [0, 1e-6].map((a) => values({ p: 0.5, g: 1, a, M: 0.7 }).parts);
  for (const k of ["stronger", "spread", "lines", "cloud"]) near(one[k], touching[k], 1e-5, k);
  const { T, R } = values(it);
  near(size2(T) + size2(R), 1, 1e-14);
  near(values({ ...it, M: 40 }).parts.wall, 0, 2e-4, "a very heavy Φ does nothing");
});

test("phases give the amplitudes, and the table the forms", () => {
  for (const [g, a, p] of [[1, 0, 0.4], [2, 1.5, 0.85], [6, 0.3, 1.6]]) {
    const wall = a ? slices({ wall: "two", strength: 2 * g, gap: 2 * a }) : slices({ wall: "thin", strength: 2 * g });
    const { T, R } = amplitudes(phases(p, g, a).map((v) => v.delta));
    same(T, exact(wall, p).T, 1e-13);
    same(R, exact(wall, p).R, 1e-13);
    const from = table({ g, a, M: 1, top: 1.68 }, "all");
    for (const q of [0.03, p, 1.6]) {
      const [u, v] = [forms({ p: q, g, a, M: 1 }, "all"), from(q)].map((form) => corrected({ p: q, g, a, M: 1, mu: 1 }, form, "all").parts);
      for (const k of ["spread", "cloud"]) near(u[k], v[k], (k === "cloud" ? 1e-3 : 5e-4) * (abs(u[k]) + 1e-3), `${k} at ${q}`);
    }
  }
});

test("the lab: loops grow from none to all, and a wave stays between its walls", () => {
  const run = new Meetings({ ...defaults(lab), show: "loop" });
  const total = () => run.frame().loop.halo.now.reduce((s, v) => s + v, 0);
  assert.equal(total(), 0);
  let last = 0;
  for (let t = 1; t <= 24; t++) {
    run.seek(t);
    assert.ok(total() >= last);
    last = total();
  }
  near(last, run.frame().loop.halo.all.reduce((s, v) => s + v, 0), 1e-12 * last);
  const two = new Meetings({ ...defaults(lab), ...lab.presets["Two walls, on resonance"] });
  assert.ok(two.frame().T2 > 0.99);
});
