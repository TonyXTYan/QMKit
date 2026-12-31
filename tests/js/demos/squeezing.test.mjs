// Spin squeezing: every way of it, the pictures from Husimi to P, and what is said about both.
//
//     node tests/js/demos/squeezing.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { find } from "../../../demos/all.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { mount, run } from "../../../demos/index.js";
import { panel } from "../../../demos/kit/panel.js";
import { SpinMap, finely, magnified } from "../../../demos/parts/phase-space.js";
import { bestTwist, measuring, results, surely } from "../../../demos/squeezing.js";
import * as qm from "../../../js/qmkit.js";

const demo = find("squeezing");
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const start = (params, seed = 1) => run("squeezing", params, { seed });
const at = (params, t, seed) => {
  const r = start(params, seed);
  r.seek(t);
  return r.frame;
};
const total = (list) => list.reduce((a, b) => a + b, 0);
const average = (list) => list.reduce((a, b) => a + b, 0) / list.length;

// --- pictures --------------------------------------------------------------------------------------------------------------------------
/** The mean over the ball of f at each place, by Clenshaw and Curtis's rule from pole to pole. */
function mean({ rows, columns }, f) {
  let sum = 0;
  for (let i = 1; i < rows - 1; i++) {
    const a = (Math.PI * i) / (rows - 1);
    let w = 0;
    for (let k = 1; k < rows - 1; k += 2) w += Math.sin(k * a) / k;
    for (let j = 0; j < columns; j++) sum += ((4 * w * Math.sin(a)) / (rows - 1)) * f(i * columns + j);
  }
  return sum / (2 * columns);
}
/** The same for a map as SpinMap gives it, where f also has the two angles of each place. */
const overMap = (map, f) => mean({ rows: 65, columns: 128 }, (q) => f(map[q], (Math.PI * Math.floor(q / 128)) / 64, (2 * Math.PI * (q % 128)) / 128));
test("the picture on the ball is the state: its norm, its purity and its mean, from the picture alone", () => {
  for (const [n, angle] of [[12, 0.4], [40, 0.08], [30, Math.PI / 2]]) {
    const state = qm.spin.twisted({ n, angle });
    const map = new SpinMap(n);
    const w = map.wigner(state);
    near(overMap(w, (v) => v) * (n + 1), 1, 1e-6);
    near(overMap(w, (v) => v * v) * (n + 1), 1, 1e-6, "a pure state,");
    const j = n / 2;
    near(overMap(w, (v, a, b) => v * Math.sin(a) * Math.cos(b)) * (n + 1) * Math.sqrt((j + 1) / j), qm.spin.twist({ n, angle }).mean, 1e-6);
    const q = map.husimi(state);
    near(overMap(q, (v) => v) * (n + 1), 1, 1e-6);
    assert.ok(Math.min(...q) >= 0 && Math.min(...w) < -0.02);
  }
});
test("a sharp arrow looks as its multipoles say, at every s", () => {
  const n = 20;
  const up = { re: Float64Array.from({ length: n + 1 }, (_, k) => (k ? 0 : 1)), im: new Float64Array(n + 1) };
  for (const s of [-1, -0.4, 0, 0.5, 1]) {
    const map = new SpinMap(n, { s, ...finely(n) });
    const seen = map.of(up);
    for (const i of [0, 7, 30, 64]) {
      const x = Math.cos((Math.PI * i) / (map.rows - 1));
      let [before, now, share, want] = [0, 1, 1, 0]; // Legendre's polynomials, and how much of each an arrow has
      for (let k = 0; k <= n; k++) {
        want += ((2 * k + 1) / (n + 1)) * share ** (1 - s) * now;
        [before, now] = [now, ((2 * k + 1) * x * now - k * before) / (k + 1)];
        share *= Math.sqrt((n - k) / (n + k + 2));
      }
      near(seen[i * map.columns + 5], want, 2e-6 * (1 + Math.abs(want)), `s = ${s}, row ${i}:`);
    }
  }
});
test("a picture at s and one at −s together give overlaps, so each holds the whole state", () => {
  const n = 24;
  const [a, b] = [0.03, 0.4].map((angle) => qm.spin.twisted({ n, angle }));
  const overlap = a.re.reduce((sum, v, k) => sum + v * b.re[k] + a.im[k] * b.im[k], 0) ** 2 + a.re.reduce((sum, v, k) => sum + v * b.im[k] - a.im[k] * b.re[k], 0) ** 2;
  for (const s of [0, 0.3, 0.7]) {
    const [p, q] = [new SpinMap(n, { s, ...finely(n) }), new SpinMap(n, { s: -s, ...finely(n) })];
    const [pa, qa, qb] = [p.of(a), q.of(a), q.of(b)];
    near(mean(p, (i) => pa[i]) * (n + 1), 1, 1e-6 * magnified(n, s));
    near(mean(p, (i) => pa[i] * qa[i]) * (n + 1), 1, 1e-5, `s = ${s}, with itself:`);
    near(mean(p, (i) => pa[i] * qb[i]) * (n + 1), overlap, 1e-5, `s = ${s}, with the other:`);
  }
});
test("the settings there were look as they did, and the slider passes through both", () => {
  const n = 30;
  for (const [show, s, method, gain] of [["wigner", 0, "wigner", 1.1], ["husimi", -1, "husimi", 3.2]]) {
    const [old, slid] = [at({ atoms: n, show }, 0.1), at({ atoms: n, show: "order", s }, 0.1)];
    assert.deepEqual(old.map, new SpinMap(n)[method](qm.spin.twisted({ n, angle: 0.1 })));
    old.map.forEach((v, i) => near(slid.map[i], v, 1e-6));
    assert.equal(old.gain, gain);
    near(slid.gain, gain, 1e-12);
  }
  // No jump in brightness where the scale starts to follow the tallest place.
  const [below, above] = [0, 0.02].map((s) => at({ atoms: n, show: "order", s }, 0.03));
  near(above.gain / below.gain, 1, 0.08);
  near(above.gain * above.height, 1.1 * above.usual, 1e-9);
});
test("a squeezed spot stays a spot until s reaches its quiet variance, and is stripes beyond", () => {
  const n = 40;
  const t = 0.03;
  const { least } = at({ atoms: n }, t);
  near(least, 0.33, 0.01);
  const deepest = (s) => {
    const { map } = at({ atoms: n, show: "order", s }, t);
    return -Math.min(...map) / Math.max(...map);
  };
  assert.ok(deepest(least - 0.12) < 0.15, `below: ${deepest(least - 0.12)}`);
  assert.ok(deepest(least + 0.25) > 0.7, `above: ${deepest(least + 0.25)}`);
});
test("where doubles run out the picture stops short and says so", () => {
  near(magnified(40, 1), Math.sqrt(212392290424395860814420), 1e-3 * 4.6e11);
  assert.equal(surely(46, 1), 1);
  near(surely(60, 1), 0.79, 0.005);
  const held = at({ atoms: 60, show: "order", s: 1 }, 0);
  near(held.s, 0.79, 0.005);
  assert.ok(demo.tell(held, { way: "twist", show: "order", s: 1 }).rows.some(([name, text]) => name === "Drawn at" && text.includes("0.79")));
  // Once squeezed, the picture is so tall that the same digits do not show in it.
  assert.equal(at({ atoms: 60, show: "order", s: 1 }, 0.05).s, 1);
  assert.equal(at({ atoms: 40, show: "order", s: 1 }, 0).s, 1);
});

// --- ways to squeeze ---------------------------------------------------------------------------------------------------------------------
test("each way's best is its best, and two axes beat one for the same atoms", () => {
  for (const atoms of [10, 40]) {
    const top = {};
    for (const way of ["twist", "twoaxis", "turn"]) {
      const { best } = start({ way, atoms }).frame;
      const w = [0.9, 1, 1.1].map((x) => at({ way, atoms }, x * best).wineland);
      assert.ok(w[1] < w[0] && w[1] < w[2], way);
      top[way] = w[1];
      // The number is the variance over the arrow squared, straight from the bars that are drawn.
      const f = at({ way, atoms }, best);
      const spread = f.chances.reduce((sum, p, k) => sum + p * (atoms / 2 - k) ** 2, 0) - f.chances.reduce((sum, p, k) => sum + p * (atoms / 2 - k), 0) ** 2;
      near((atoms * spread) / ((f.mean * atoms) / 2) ** 2, f.wineland, 1e-9, way);
    }
    assert.ok(top.twoaxis < top.twist && top.twist < top.turn);
  }
  assert.equal(start({ atoms: 40 }).frame.best, bestTwist(40));
});
test("twist and turn: at first no other speed of turning squeezes as fast", () => {
  const n = 40;
  const from = qm.spin.twisted({ n, angle: 0 });
  const least = (speed) => qm.spin.squeezing(qm.spin.evolve(from, { t: 0.03, field: [speed * n, 0, 0], twist: [[0, 0, 0], [0, 0, 0], [0, 0, 1]] })).least;
  assert.ok(least(0.5) < least(0.35) && least(0.5) < least(0.7) && least(0.5) < least(0));
});
test("measuring: results come up as often as they should, and what is learnt is what the spot loses", () => {
  const atoms = 20;
  for (const u of [0.5, 1.5, 8]) {
    const runs = Array.from({ length: 1500 }, (_, seed) => measuring(atoms, randomFrom(seed + 1)).figures(u));
    // The total variance never changes: that of the means over many runs, and what is left in each.
    near(average(runs.map((f) => f.found)), 0, 0.25);
    near(average(runs.map((f) => f.found ** 2 + (f.least * atoms) / 4)), atoms / 4, 0.45, `u = ${u}:`);
    // Neighbouring results lose their phase as e^{−u²/8}, averaged over the runs.
    near(average(runs.map((f) => f.mean)), Math.exp((-u * u) / 8), 0.012, `u = ${u}, the arrow:`);
  }
  // Hammerer, Sørensen and Polzik, Reviews of Modern Physics 82, 1041 (2010): 1/(1 + κ²) while the results are close together.
  const n = 60;
  for (const u of [0.1, 0.3]) near(average([1, 2, 3, 4].map((seed) => at({ way: "measure", atoms: n }, u, seed).least)) * (1 + (n / 4) * u * u), 1, 0.05);
});
test("measuring: about e/n at half an atom's flip, then one ring and no arrow, and the same again for the same seed", () => {
  for (const atoms of [20, 60]) {
    near(average(Array.from({ length: 60 }, (_, seed) => at({ way: "measure", atoms }, 2, seed).wineland)) * atoms, Math.E, 0.25);
    const last = at({ way: "measure", atoms }, 8, 3);
    near(last.found, Math.round(last.found), 1e-3);
    near(Math.max(...last.chances), 1, 1e-3);
    assert.equal(last.wineland, null);
    const m = Math.round(last.found);
    near(last.fisher * atoms, 2 * ((atoms / 2) * (atoms / 2 + 1) - m * m), 0.02 * atoms); // n²/2 + n − 2m²
  }
  const [a, b] = [start({ way: "measure" }, 7), start({ way: "measure" }, 7)];
  a.seek(3);
  for (let i = 0; i < 30; i++) b.advance(0.1);
  near(a.frame.found, b.frame.found, 1e-9);
  assert.notEqual(a.frame.found, at({ way: "measure" }, 3, 8).found);
});
test("results along the quiet and the loud direction have the variances of the closed form", () => {
  for (const n of [10, 40]) {
    const angle = bestTwist(n);
    const { tilt, least, most, wineland } = qm.spin.twist({ n, angle });
    for (const [a, want] of [[tilt + Math.PI / 2, least], [tilt, most]]) {
      const p = results(qm.spin.twisted({ n, angle }), n, a);
      near(total(p), 1, 1e-12);
      near(total(p.map((v, k) => v * (n / 2 - k))), 0, 1e-10);
      near(total(p.map((v, k) => v * (n / 2 - k) ** 2)) / (n / 4), want, 1e-10);
    }
    for (const off of [0.9, 1.1]) assert.ok(qm.spin.twist({ n, angle: off * angle }).wineland > wineland, "it is the best");
  }
});
test("twisted all the way it is a cat: only the first and the last result along x, half and half", () => {
  const n = 20;
  const { re, im } = qm.spin.twisted({ n, angle: Math.PI / 2 });
  const d = qm.spin.rotation({ j: n / 2, angle: Math.PI / 2 });
  const p = Array.from({ length: n + 1 }, (_, k) => {
    const [a, b] = [re, im].map((part) => total(Array.from(part, (v, m) => v * d[m * (n + 1) + k])));
    return a * a + b * b;
  });
  near(p[0], 0.5, 1e-10);
  near(p[n], 0.5, 1e-10);
});
test("a noise below or above the limit is given as a size, since the words say which way", () => {
  const run = start({ reach: "cat" });
  const said = [0.5, 4].map((share) => {
    run.seek(share * bestTwist(run.params.atoms));
    const { frame, params } = run;
    const [value, words] = demo.tell(frame, params).figure;
    near(Number(value.replace(" dB", "")), Math.abs(10 * Math.log10(frame.wineland)), 0.051);
    return words.split(" ")[0];
  });
  assert.deepEqual(said, ["below", "above"]);
});
test("everything said is a sentence without a hole in it", () => {
  for (const way of ["twist", "twoaxis", "turn", "measure"]) {
    for (const show of ["wigner", "order"]) {
      const r = start({ way, show, s: 0.4, atoms: 16 });
      for (let i = 0; i <= 12; i++) {
        r.seek((i / 12) * r.end);
        const told = demo.tell(r.frame, r.params);
        for (const text of [told.story, told.key, ...told.figure, ...told.rows.flat(), demo.scrub.text(r.t, r.params)]) assert.ok(text.length && !/NaN|undefined|Infinity/.test(text), `${way}: ${text}`);
      }
    }
  }
});

test("on its page: each way and each picture can be picked, and only the controls that count are there", async () => {
  parse('<body><div id="a"></div><div id="b"></div></body>');
  const view = mount($("a"), demo, { seed: 1, params: { atoms: 12 } });
  panel(view, $("b"));
  const shown = async () => {
    settle([$("a")]);
    await pass(3);
  };
  await shown();
  const all = (name) => $("b").querySelectorAll(`[data-param="${name}"]`);
  const pick = async (name, value) => {
    all(name).find((e) => e.value === value).fire("input");
    await shown();
  };
  assert.ok(!all("reach")[0].parent.parent.hidden && all("s")[0].parent.hidden);
  await pick("way", "measure");
  assert.equal(view.params.way, "measure");
  assert.ok(all("reach")[0].parent.parent.hidden, "how far to twist means nothing to a measurement");
  await pick("show", "order");
  assert.ok(!all("s")[0].parent.hidden);
  view.pause();
  await view.seek(2);
  all("s")[0].value = "0.5";
  all("s")[0].fire("input");
  await shown();
  assert.equal(view.params.s, 0.5);
  assert.equal(view.t, 2, "the picture changes and the run stays where it is");
  assert.ok($("b").querySelectorAll("output").some((e) => e.textContent === "Jz to ±0.50" && e.querySelectorAll("msub").length === 1), "with the z set as an index");
  view.destroy();
});
test("another measurement is another picture, also when it stands at the same time", async () => {
  parse('<body><div id="a"></div></body>');
  const view = mount($("a"), demo, { params: { way: "measure" }, play: false });
  const shown = async () => {
    settle([$("a")]);
    await pass(3);
  };
  await shown();
  const keys = [];
  for (let i = 0; i < 2; i++) {
    view.reset();
    view.pause();
    await view.seek(1.5);
    await shown();
    keys.push(view.main.keep.key);
  }
  assert.ok(keys[0]);
  assert.notEqual(keys[0], keys[1]);
  view.destroy();
});
