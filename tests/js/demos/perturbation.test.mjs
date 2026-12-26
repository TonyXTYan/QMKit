// Perturbation theory: the table of states against textbook series and a second method, where the series stops, and what the picture and a hand on it do.
//
//     node tests/js/demos/perturbation.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { qm } from "../../../demos/kit/qm.js";
import { settle } from "../../../demos/kit/define.js";
import { still } from "../../../demos/kit/still.js";
import { bestOf, layout, short } from "../../../demos/perturbation.js";
import { fixed, hamiltonian, ket, linesOf } from "../../../demos/parts/perturbed-equations.js";
import { MOST, Perturbed, cells, levelsOf, strongest } from "../../../demos/parts/perturbed.js";

const { PI, abs, max, sqrt } = Math;
const demo = find("perturbation");
const near = (a, b, tolerance, words = "") => assert.ok(abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const runOf = (more, t = 0.6) => {
  const run = new Perturbed(settle(demo, more));
  run.seek(t);
  return run;
};

test("a tilted box has the second order of the textbooks, and no odd one", () => {
  const { coefficients: c } = runOf({}).frame();
  near(c[0], 1, 1e-12);
  near(c[1], 0, 1e-12);
  near(c[2], -(15 - PI * PI) / (12 * PI * PI), 1e-7); // −(15 − π²)/(24π⁴) mF²L⁴/ħ², with mL² = π²ħ²/2E₁ and F = 2/L
  near(c[3], 0, 1e-12);
});

test("an oscillator: a tilt is over after two orders, and x⁴ has the numbers of Bender and Wu", () => {
  for (const level of [1, 2, 5]) {
    const f = runOf({ system: "oscillator", change: "tilt", level }, 1).frame();
    near(f.coefficients[2], -0.5, 1e-9);
    near(f.energy, level - 0.5 - f.strength ** 2 / 2, 1e-8);
    near(f.errors[2], 0, 1e-8);
    assert.equal(f.reach.kind, "always");
  }
  const { coefficients: c, reach } = runOf({ system: "oscillator", change: "quartic" }).frame();
  [1 / 2, 3 / 4, -21 / 8, 333 / 16, -30885 / 128, 916731 / 256].forEach((v, k) => near(c[k] / v, 1, 1e-9, `order ${k}`));
  assert.equal(reach.kind, "never");
  // At a weak change the orders come closer to the exact level, and then run away.
  const weak = runOf({ system: "oscillator", change: "quartic" }, 0.05).frame();
  const best = bestOf(weak);
  assert.ok(best > 5 && best < 20, `best ${best}`);
  assert.ok(weak.errors[best] < 1e-7 && weak.errors[MOST] > 50 * weak.errors[best]);
});

test("two levels: the exact answer, and where the series stops", () => {
  for (const [coupling, lean] of [[0.5, 0], [0.3, -0.6], [0.8, 0.4]]) {
    const { strength: s, energy, reach, coefficients } = runOf({ system: "two", coupling, lean }).frame();
    near(energy, (1 + lean * s - sqrt((1 + lean * s) ** 2 + 4 * (coupling * s) ** 2)) / 2, 1e-12);
    near(reach.radius, 1 / sqrt(lean ** 2 + 4 * coupling ** 2), 1e-12);
    // What the other systems have to go by, an estimate from the coefficients, agrees.
    const guess = qm.perturb.radius(coefficients);
    near(guess.radius, reach.radius, 0.02 * reach.radius);
    near(abs(guess.angle), reach.angles[0], 0.03);
  }
});

test("a square box: two equal levels are taken together, and go apart in the first order", () => {
  const { group, coefficients: c, energies, now, reach, pairs } = runOf({ system: "square", level: 2 }, 0.02).frame();
  assert.deepEqual(group, [1, 2]);
  assert.deepEqual(pairs.slice(1, 3), [[1, 2], [2, 1]]);
  near(c[0], 10, 1e-12); // the two together
  near(now.at(-1), energies[0], 1e-7);
  assert.ok(energies[1] - energies[0] > 0.01);
  assert.ok(reach.radius > 5);
  // Nearly equal, the series stops early unless they are taken together.
  const alone = runOf({ system: "square", level: 2, stretch: 1.03 }).frame();
  const both = runOf({ system: "square", level: 2, stretch: 1.03, within: 0.4 }).frame();
  assert.equal(alone.group.length, 1);
  assert.equal(both.group.length, 2);
  assert.ok(both.reach.radius > 4 * alone.reach.radius, `${both.reach.radius} and ${alone.reach.radius}`);
});

test("the exact levels agree with a method that uses no table of states", () => {
  const most = { box: { tilt: 1e-6, bump: 1e-6, dip: 1e-6, quartic: 1e-5, drawn: 1e-3 }, oscillator: { tilt: 5e-6, bump: 5e-6, dip: 1e-5, quartic: 3e-5, drawn: 1e-3 } };
  for (const [system, changes] of Object.entries(most)) {
    for (const [change, tolerance] of Object.entries(changes)) {
      const { checked } = runOf({ system, change });
      assert.ok(checked < tolerance, `${system}, ${change}: ${checked}`);
    }
  }
  for (const change2 of ["bump", "dip", "tilt", "saddle"]) assert.ok(runOf({ system: "square", change2 }).checked < 0.01, change2);
});

test("levels taken together: each entry of their matrix tells how far the series reaches, not the sum of the energies", () => {
  // Two pairs of levels that mirror each other: every order of the sum cancels, and each pair on its own stops at ±0.75i.
  const mirror = { system: "matrix", size: 4, e1: -2, e2: -0.5, e3: 0.5, e4: 2, v11: 0, v12: 1, v13: 0, v14: 0, v22: 0, v23: 0, v24: 0, v33: 0, v34: 1, v44: 0, level: 2, far: 1 };
  const [alone, both] = [0, 1.05].map((within) => runOf({ ...mirror, within }, 1).frame());
  assert.deepEqual(both.group, [1, 2]);
  assert.ok(both.coefficients.every((v) => abs(v) < 1e-12));
  for (const { reach } of [alone, both]) {
    assert.equal(reach.kind, "found");
    near(reach.radius, 0.75, 0.002);
    near(abs(reach.angles[0]), PI / 2, 0.01);
  }
  assert.ok(both.errors[MOST] > 1e6);
  // A tilt moves an oscillator's levels by exactly the second order, but two of them together keep their Hermitian form only up to |s| = 2.
  near(runOf({ system: "oscillator", change: "tilt", within: 1 }).reach.radius, 2, 0.1);
});

test("with every level taken together the first order is exact, and there is a chart of it", () => {
  for (const more of [{ system: "two", within: 1 }, { system: "matrix", within: 3 }]) {
    const f = runOf(more).frame();
    assert.equal(f.group.length, f.count);
    assert.equal(f.reach.kind, "always");
    near(f.errors[1], 0, 1e-12);
    assert.ok(Number.isFinite(f.next) && f.next > 0);
    for (const show of ["levels", "mixing", "reach"]) assert.doesNotMatch(still(demo, { params: { ...more, show } }), /NaN|Infinity/);
  }
});

test("the series works inside its radius and not outside", () => {
  for (const more of [{ system: "two" }, {}, { level: 2 }, { change: "bump" }, { change: "dip", level: 3 }, { change: "drawn" }, { system: "oscillator", change: "bump" }, { system: "square", level: 1 }, { system: "matrix" }]) {
    const run = runOf(more);
    const { radius } = run.reach;
    const at = (share) => {
      run.seek((share * radius) / run.most);
      return run.frame().errors;
    };
    const [inside, outside] = [at(0.6), at(1.5)];
    assert.ok(inside[MOST] < 1e-5 && inside[MOST] < 0.02 * inside[2], `${JSON.stringify(more)}: ${inside[MOST]} at 0.6 of ${radius}`);
    assert.ok(outside[MOST] > 10 * Math.min(...outside), `${JSON.stringify(more)}: ${outside[MOST]} at 1.5 of ${radius}`);
  }
});

test("what mixes in: the first order of the state, and parts that add up to the second of the energy", () => {
  for (const more of [{}, { change: "bump", level: 3 }, { system: "matrix", level: 2 }]) {
    const { mixing, coefficients, shares, strength, at } = runOf(more, 0.001).frame();
    near(mixing.all, coefficients[2], 1e-10);
    const others = Array.from(shares.exact.keys()).filter((i) => i !== at && i < shares.exact.length);
    const turn = Math.sign(shares.exact[at]);
    others.slice(0, 5).forEach((i, k) => near(shares.exact[i] * turn, strength * mixing.amplitudes[k], 3e-5));
  }
});

test("your own matrix keeps its rows apart from the order of its levels", () => {
  assert.deepEqual(cells(3), [[1, 1], [1, 2], [1, 3], [2, 2], [2, 3], [3, 3]]);
  const given = { system: "matrix", size: 3, e1: 2, e2: -1, e3: 0.5, v11: 0.3, v12: 0.4, v13: -0.2, v22: 0, v23: 0.7, v33: 0.1 };
  const f = runOf({ ...given, level: 1 }, 0.5).frame();
  assert.deepEqual(Array.from(f.order), [1, 2, 0]);
  const s = f.strength;
  const trace = [0, 1, 2].reduce((sum, i) => sum + f.matrix[4 * i], 0);
  near(trace, 1.5 + 0.4 * s, 1e-12);
  near(f.matrix[1], 0.7 * s, 1e-12);
  assert.equal(levelsOf(settle(demo, given)), 3);
  assert.equal(settle(demo, { ...given, level: 8 }).level, 3);
});

test("a change drawn by hand starts from the one that was there", () => {
  const run = runOf({ change: "bump", place: 0.2 });
  const was = run.frame();
  run.take();
  run.set({ ...run.params, change: "drawn" }, ["change"]);
  near(run.frame().energy, was.energy, 0.02);
  run.draw(0, 0, 1, 0); // flat: no change at all
  assert.ok(run.frame().sketching);
  run.settle();
  const flat = run.frame();
  assert.ok(!flat.sketching);
  near(flat.energy, 1, 1e-10);
  near(max(...flat.shape.map(abs)), 0, 0);
  assert.equal(flat.reach.kind, "always");
});

test("what is said and shown fits the state", () => {
  const says = (more, t) => {
    const p = settle(demo, more);
    const run = new Perturbed(p);
    run.seek(t);
    return demo.tell(run.frame(), p);
  };
  assert.match(says({ system: "oscillator", change: "quartic" }, 0.5).story, /No strength is small enough/);
  assert.match(says({ system: "oscillator", change: "tilt" }, 0.5).story, /Two orders/);
  assert.match(says({}, 0.95).story, /^Past about 4\.99|^Past 4\.99/);
  assert.match(says({ system: "square" }, 0).story, /Levels \(1, 2\) and \(2, 1\) are equal/);
  for (const more of [...Object.values(demo.presets)]) {
    for (const t of [0, 0.01, 0.5, 1]) {
      const { story, figure, rows } = says(more, t);
      assert.doesNotMatch(JSON.stringify([story, figure, rows]), /NaN|undefined|Infinity|null/);
    }
  }
  assert.equal(short(0), "0");
  assert.equal(short(-1.26e-7), "−1.3 × 10⁻⁷");
  assert.equal(short(12.345), "12.35");
  assert.ok(strongest(settle(demo, { far: 2 })) === 2 * strongest(settle(demo, {})));
});

test("the equations have the numbers of the state that is shown", () => {
  const f = runOf({ order: 6 }, 0.5).frame();
  const told = linesOf(f, settle(demo, { order: 6 }), (i) => i + 1);
  near(told.terms.slice(0, 7).reduce((s, v) => s + v, 0), f.now.at(-1), 1e-10);
  near(f.block.h[0], 1, 1e-12);
  for (let q = 0; q < 25; q++) near(f.block.h[q], f.block.h0[q] + f.strength * f.block.V[q], 1e-12);
  near(f.block.V[1], -32 / (9 * PI * PI), 1e-4); // ⟨1|2x/L − 1|2⟩
  assert.match(told.state.exact, /^0\.\d{3} \|1⟩ \+ 0\.\d{3} \|2⟩/);
  assert.equal(ket([0.6, 0, -0.8], ["a", "b", "c"]), "0.600 |a⟩ − 0.800 |c⟩");
  assert.match(ket([0.6, 0.1, -0.7], ["a", "b", "c"], 2), /…$/);
  assert.equal(fixed(-1234567), "−1.2 × 10⁶");
  assert.equal(hamiltonian(settle(demo, { system: "oscillator", change: "dip", place: -0.5, width: 0.2 })).V, "−exp(−(x + 1.50a)²/2(0.60a)²)");
  // Levels taken together: their energies are the eigenvalues of the matrix that is written out.
  const both = runOf({ system: "square", level: 2 }).frame();
  assert.equal(both.terms, null);
  const found = qm.matrix.eigh(both.effective.values).values;
  near(found[both.mine], both.now.at(-1), 1e-10);
  // The table of numbers has the group in it, wherever the group is.
  for (const more of [{ level: 8 }, { system: "square", level: 5 }, { system: "two" }, { system: "matrix", size: 4, level: 4 }]) {
    const { block, group } = runOf(more).frame();
    assert.ok(group.every((g) => block.rows.includes(g)), JSON.stringify(more));
  }
});

test("the equations stand under a picture with room for them, and on a sheet of their own", () => {
  const params = settle(demo, {});
  const { left, strip } = layout({ w: 900, h: 600, params });
  assert.ok(strip && left[1] + left[3] <= strip[1]);
  assert.equal(layout({ w: 390, h: 600, params }).strip, null);
  assert.equal(layout({ w: 900, h: 600, params: { ...params, show: "equations" } }).strip, null);
  for (const [name, more] of Object.entries(demo.presets)) {
    for (const show of ["levels", "equations"]) {
      for (const [width, height] of [[900, 600], [390, 560], [320, 240]]) {
        const svg = still(demo, { params: { ...more, show }, width, height });
        assert.doesNotMatch(svg, /NaN|undefined|Infinity/, name);
        if (show === "equations") assert.match(svg, /The Hamiltonian/);
      }
    }
  }
});

test("a hand picks a strength on the chart, draws the change and drags the bump", () => {
  const { hand } = demo.pictures.stage;
  const [w, h] = [900, 560];
  const calls = [];
  const view = { act: (...a) => calls.push(["act", ...a]), set: (p) => calls.push(["set", p]), seek: (t) => calls.push(["seek", t]) };
  const stateOf = (more) => {
    const params = settle(demo, more);
    return { frame: new Perturbed(params).frame(), params, w, h, head: 0, room: 0, keep: {} };
  };
  let state = stateOf({});
  const { left, right } = layout(state);
  assert.ok(hand.down({ x: right[0] + right[2] / 2, y: right[1] + right[3] / 2 }, state, view));
  assert.equal(calls.at(-1)[0], "seek");
  near(calls.at(-1)[1], 0.46, 0.05);
  assert.ok(hand.up(null, state, view));
  assert.ok(hand.down({ x: left[0] + 50, y: left[1] + left[3] - 20 }, state, view));
  assert.deepEqual(calls.slice(-3).map(([a, b]) => (a === "act" ? b : a)), ["take", "set", "draw"]);
  hand.move({ x: left[0] + 90, y: left[1] + left[3] - 40 }, state, view);
  hand.up(null, state, view);
  assert.deepEqual(calls.at(-1), ["act", "settle"]);
  state = stateOf({ system: "square" });
  assert.ok(hand.down({ x: left[0] + 0.75 * left[2], y: left[1] + 0.75 * left[3] }, state, view));
  assert.equal(calls.at(-1)[0], "set");
  assert.ok(abs(calls.at(-1)[1].place) < 0.2);
  assert.equal(hand.down({ x: left[0] + 5, y: left[1] + 40 }, state, view), false);
});
