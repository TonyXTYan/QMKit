// The measurement lab: pulses against closed forms and against each other, the current against the stochastic master equation, and the lab itself. What dense matrices say
// of whole pulses is in tests/symbolic/measurement.py.
//
//     node tests/js/demos/quantum-measurement.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import demo, { ket, observed, optimise } from "../../../demos/quantum-measurement.js";
import { settle } from "../../../demos/kit/define.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { Meter, atoms, chances, lightOf, matrixFromX, matrixOf, matrixToX, momentsOf, pointing, prepared, purity, strongest, toX } from "../../../demos/parts/meter.js";
import { Current, Pulses, optimised, pickFor, scales, unpicked } from "../../../demos/parts/meter-run.js";
import { SpinFilter, carry, carryBoth, moments, moved } from "../../../demos/parts/two-mode.js";
import { ticks } from "../../../demos/parts/meter-axes.js";
import { SpinMap, spinState } from "../../../demos/parts/phase-space.js";
import { splits } from "../../../demos/parts/meter-view.js";
import { ENOUGH, Telling, ceiling, missing, told } from "../../../demos/parts/telling.js";
import { ballOf } from "../../../demos/parts/spin-wigner.js";

const { PI, abs, cos, exp, max, min, sin, sqrt } = Math;
const near = (a, b, by, words = "") => assert.ok(abs(a - b) <= by, `${words} got ${a}, wanted ${b} to ${by}`);
const apart = (a, b) => a.reduce((most, v, i) => max(most, abs(v - b[i])), 0);
const TEN = { count: 10, left: 5, amplitude: 2, phase: 0.15, pulses: 1000 }; // few atoms and bright enough pulses, for quick checks against closed forms
const START = settle(demo, TEN);
const given = (more) => settle(demo, { ...START, ...more });
const COUPLINGS = ["phase", "push", "across", "swap"];

test("the ball from multipoles is the one from the spin's kernel, up to a hundred atoms", () => {
  for (const n of [1, 2, 7, 20, 100]) {
    const ball = ballOf(n);
    const v = spinState.coherent(n, 1.1, 0.7);
    const bent = { re: v.re.map((x, k) => x * cos(0.13 * k * k) - v.im[k] * sin(0.13 * k * k)), im: v.im.map((x, k) => x * cos(0.13 * k * k) + v.re[k] * sin(0.13 * k * k)) };
    const rho = matrixOf(bent);
    const map = ball.of(rho);
    near(apart(map, new SpinMap(n, { rows: ball.rows, columns: ball.columns }).of(rho)), 0, 3e-6, `${n} atoms`);
    let [sum, all] = [0, 0]; // the mean over the ball, by the area of each row
    for (let i = 0; i < ball.rows; i++) {
      const w = sin((PI * i) / (ball.rows - 1));
      for (let j = 0; j < ball.columns; j++) sum += w * map[i * ball.columns + j];
      all += w * ball.columns;
    }
    near(sum / all, 1 / (n + 1), 3e-4, "mean");
  }
});

test("coherent light reads a Gaussian about √2 α sin(φm), at any brightness and for any number of atoms", () => {
  for (const p of [{ count: 6, amplitude: 1.5, phase: 0.4 }, { count: 100, amplitude: 6, phase: 1.6 }]) {
    const meter = new Meter(given({ ...p, preparation: "number", left: p.count }));
    const pulse = meter.send(atoms(meter.p));
    const middle = Math.SQRT2 * p.amplitude * sin((p.phase * p.count) / 2);
    meter.outcomes.forEach((y, i) => near(pulse.density[i], exp(-((y - middle) ** 2)) / sqrt(PI), 1e-10));
  }
});

test("nothing is lost at the ends of the settings: every reading's chances add up to 1", () => {
  for (const coupling of COUPLINGS) for (const count of [1, 100]) {
    for (const light of [{ probe: "coherent", amplitude: 6 }, { probe: "squeezed", amplitude: 6, squeeze: -1.2 }, { probe: "squeezed", amplitude: 0, squeeze: 1.2 }, { probe: "cat", amplitude: 6, sign: "split" }, { probe: "fock", photons: 20 }]) {
      for (const detector of ["quadrature", "count"]) {
        const p = given({ coupling, count, detector, angle: 40, ...light, phase: 1.6 });
        near(p.phase, strongest(p), 1e-12);
        const pulse = new Meter(p).send(atoms(p));
        near(pulse.density.reduce((a, b) => a + b, 0) * pulse.meter.step, 1, 2e-5, `${coupling} ${count} ${detector} ${JSON.stringify(light)}`);
      }
    }
  }
});

test("the states after all readings, by their chances, make up the atoms with the light left out", () => {
  for (const coupling of COUPLINGS) for (const shift of ["keep", "cancel"]) for (const detector of ["quadrature", "count"]) {
    const p = given({ coupling, shift, detector, count: 4, preparation: "cat", tilt: 50, relative: 60, azimuth: 20, amplitude: 1.2, phase: 0.5 });
    const pulse = new Meter(p).send(atoms(p));
    const sum = { re: new Float64Array(25), im: new Float64Array(25) };
    pulse.density.forEach((w, i) => {
      if (w < 1e-12) return;
      const rho = matrixOf(pulse.after(i));
      for (let k = 0; k < 25; k++) {
        sum.re[k] += w * pulse.meter.step * rho.re[k];
        sum.im[k] += w * pulse.meter.step * rho.im[k];
      }
    });
    const rho = pulse.atoms();
    near(max(apart(sum.re, rho.re), apart(sum.im, rho.im)), 0, 2e-6, `${coupling} ${shift} ${detector}`);
  }
});

test("three couplings leave what they read alone, and an exchange keeps Jz plus the photons", () => {
  const more = { count: 8, tilt: 70, azimuth: 30, amplitude: 1.5, phase: 0.3 };
  for (const coupling of ["phase", "push", "across"]) {
    const p = given({ coupling, ...more });
    const rho = new Meter(p).send(atoms(p)).atoms();
    const kept = coupling === "across" ? 0 : 2;
    near(pointing(rho)[kept], pointing(matrixOf(atoms(p)))[kept], 1e-9, coupling);
  }
  const p = given({ coupling: "swap", ...more, detector: "count" });
  const pulse = new Meter(p).send(atoms(p));
  const [before, after] = [momentsOf(chances(atoms(p))).mean + 1.5 ** 2, pointing(pulse.atoms()) && momentsOf(sums(pulse)).mean + pulse.density.reduce((s, w, n) => s + w * n, 0)];
  near(after, before, 1e-6);
  assert.ok(abs(momentsOf(sums(pulse)).mean - momentsOf(chances(atoms(p))).mean) > 0.1, "atoms do move");
});
const sums = (pulse) => {
  const long = pulse.density.length;
  return Float64Array.from({ length: pulse.meter.size }, (_, m) => pulse.both.slice(m * long, (m + 1) * long).reduce((a, b) => a + b, 0));
};

test("a photon that is alone turns the atoms by φ, says nothing, and can be undone", () => {
  const p = given({ probe: "fock", photons: 1, phase: 0.7, shift: "keep", count: 5, tilt: 90 });
  const meter = new Meter(p);
  const pulse = meter.send(atoms(p));
  near(purity(pulse.atoms()), 1, 1e-9);
  const [x, y] = pointing(pulse.atoms());
  near(x, cos(0.7), 1e-9);
  near(y, -sin(0.7), 1e-9); // e^{+iφJz} turns the other way round than e^{−iφJz}
  assert.equal(meter.weak.slope, 0);
  const [a, , c] = pointing(new Meter({ ...p, shift: "cancel" }).send(atoms(p)).atoms());
  near(a, 1, 1e-9);
  near(c, 0, 1e-9);
  const all = pulse.after(meter.outcomes.findIndex((q) => abs(q - 0.8) < 1e-9));
  near(apart(chances(all), chances(atoms(p))), 0, 1e-12);
});

test("Jx is read by its own values, there and back", () => {
  const v = spinState.coherent(9, 1.2, 0.4);
  near(momentsOf(chances(toX(v))).mean, 4.5 * pointing(matrixOf(v))[0], 1e-9);
  const back = matrixFromX(matrixOf(toX(v)));
  const rho = matrixOf(v);
  near(max(apart(back.re, rho.re), apart(back.im, rho.im)), 0, 1e-12);
});

test("the light's map has the reading's chances as its shadow", () => {
  for (const light of [{ probe: "coherent" }, { probe: "cat", sign: "split", amplitude: 1.4 }, { probe: "squeezed", squeeze: 0.6 }, { probe: "fock", photons: 3 }]) for (const coupling of ["phase", "swap"]) {
    const p = given({ count: 4, coupling, phase: 0.4, ...light });
    const pulse = new Meter(p).send(atoms(p));
    const map = pulse.lightMap(9, 181); // steps of 0.1
    for (const y of [-1.5, 0, 0.8]) {
      const row = map.slice(Math.round((y + 9) * 10) * 181, (Math.round((y + 9) * 10) + 1) * 181);
      near(row.reduce((a, b) => a + b, 0) * 0.1, pulse.density[pulse.meter.outcomes.findIndex((v) => abs(v - y) < 1e-9)], 1e-6, `${coupling} ${light.probe}`);
    }
  }
});

const flowing = (more, seed = 1) => {
  const run = new Current(given({ runMode: "continuous", ...more }), { random: randomFrom(seed) });
  run.advance(1);
  run.frame();
  return run;
};
const mean = (n, f) => Array.from({ length: n }, (_, i) => f(i + 1)).reduce((a, b) => a + b, 0) / n;

test("more and weaker pulses come to the continuous limit, and what is off falls as one over their number", () => {
  for (const more of [{}, { efficiency: 0.5 }, { angle: 45 }, { interaction: "across", tilt: 40 }]) {
    const off = [50, 1000].map((pulses) => mean(16, (seed) => 1 - flowing({ ...more, pulses }, seed).frame().like));
    assert.ok(off[1] < 5e-3, `${JSON.stringify(more)} ${off}`);
    assert.ok(off[0] / off[1] > 8 && off[0] / off[1] < 50, `${JSON.stringify(more)} ${off}`);
  }
  near(flowing({ interaction: "push", pulses: 4, rate: 1 }).frame().like, 1, 1e-9, "a push with Gaussian light is in the limit at any strength");
});

test("strong pulses and light that is not Gaussian do not come to it", () => {
  assert.ok(mean(8, (seed) => flowing({ rate: 6, pulses: 12 }, seed).frame().like) < 0.9);
  const never = [100, 1000].map((pulses) => mean(8, (seed) => flowing({ interaction: "push", probe: "fock", photons: 2, pulses }, seed).frame().like));
  assert.ok(max(...never) < 0.9, `${never}`);
});

test("exact pulses are the limit times the error that is proved, record by record", () => { // lean/QMKitChecks/MeterLimit.lean: turned_run and push_run
  for (const [pulses, amplitude] of [[4, 0.7], [30, 1.5], [200, 3]]) {
    const run = new Current(given({ runMode: "continuous", interaction: "phase", probe: "coherent", angle: 90, efficiency: 1, count: 6, rate: 1.5, pulses, amplitude }), { random: randomFrom(8) });
    run.t = 1;
    run.frame();
    const [K, a, Y] = [run.k, amplitude, run.sum * sqrt(0.5)];
    const off = Array.from({ length: 7 }, (_, s) => {
      const x = run.own.phase * (3 - s);
      return [sqrt(2) * a * Y * (sin(x) - x) - K * a * a * (sin(x) ** 2 - x * x), K * a * a * (sin(x) * cos(x) - x) + sqrt(2) * a * Y * (1 - cos(x)) + K * a * a * x];
    });
    const limit = run.limitAt(K);
    const told = { re: [], im: [] };
    for (let m = 0; m < 7; m++) for (let n = 0; n < 7; n++) {
      const [r, w] = [exp(off[m][0] + off[n][0]), off[m][1] - off[n][1]];
      const [x, y] = [limit.re[m * 7 + n], limit.im[m * 7 + n]];
      told.re.push(r * (x * cos(w) - y * sin(w)));
      told.im.push(r * (x * sin(w) + y * cos(w)));
    }
    const all = [0, 1, 2, 3, 4, 5, 6].reduce((sum, m) => sum + told.re[m * 8], 0);
    const exact = matrixOf(run.psi);
    near(max(apart(exact.re, told.re.map((v) => v / all)), apart(exact.im, told.im.map((v) => v / all))), 0, 1e-7, `${pulses} pulses`); // the lab has the slope of a weak pulse from a difference
  }
  for (const probe of ["coherent", "squeezed"]) { // a push that is read with Gaussian light has no error, however strong
    const run = new Current(given({ runMode: "continuous", interaction: "push", probe, squeeze: 0.6, angle: 90, efficiency: 1, count: 6, rate: 3, pulses: 3 }), { random: randomFrom(5) });
    run.t = 1;
    near(run.frame().like, 1, 1e-9, probe);
  }
});

test("the limit is the solution of the stochastic master equation, taken step by step", () => {
  // dρ = Σ D[L]ρ dt + H[L]ρ dW for L = (u₁ + iu₂)J, and the part of the back-action that nobody reads as dephasing: Milstein's scheme for the current of a run.
  const run = flowing({ count: 3, tilt: 70, azimuth: 40, efficiency: 0.7, angle: 60, rate: 0.5, pulses: 2000 });
  const { u, back, k } = run;
  const start = matrixOf(run.first);
  let [re, im] = [start.re.slice(), start.im.slice()];
  const m = [1.5, 0.5, -0.5, -1.5];
  for (let s = 0; s < k; s++) {
    const z = run.lines.current[s] / sqrt(run.p.pulses);
    const [nr, ni] = [new Float64Array(16), new Float64Array(16)];
    for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) { // entries fade by the back-action and grow by the current: (La + Lb*)z + (La + Lb*)²(z² − 1)/2
      const [x, y] = [u[0] * (m[a] + m[b]), u[1] * (m[a] - m[b])];
      const f = 1 - (back * (m[a] - m[b]) ** 2) / 2 + x * z + ((x * x - y * y) * (z * z - 1)) / 2;
      const g = y * z + x * y * (z * z - 1);
      const i = 4 * a + b;
      nr[i] = re[i] * f - im[i] * g;
      ni[i] = re[i] * g + im[i] * f;
    }
    const sum = nr[0] + nr[5] + nr[10] + nr[15];
    [re, im] = [nr.map((v) => v / sum), ni.map((v) => v / sum)];
  }
  const limit = run.limitAt(k);
  near(max(apart(limit.re, re), apart(limit.im, im)), 0, 2e-3);
});

test("light lost on the way is the closed form for coherent light, and spares the chances", () => {
  const run = flowing({ count: 5, efficiency: 0.4, rate: 3, pulses: 6 });
  const { alpha = run.p.amplitude, own: { phase } } = run;
  // Each pulse parts into two coherent ones, of √η α that is read and √(1 − η) α that is not.
  let rho = matrixOf(run.first);
  const eta = run.p.efficiency;
  for (let s = 0; s < 6; s++) {
    const q = (run.lines.current[s] / sqrt(6)) * sqrt(run.variance);
    const seen = lightOf({ probe: "coherent", amplitude: sqrt(eta) * alpha });
    const at = [0, 1, 2, 3, 4, 5].map((i) => {
      const v = [0, 0];
      seen.wave(phase * (2.5 - i) - PI / 2)(q, v);
      return v;
    });
    const out = { n: 6, re: new Float64Array(36), im: new Float64Array(36) };
    for (let a = 0; a < 6; a++) for (let b = 0; b < 6; b++) {
      const d = phase * (b - a);
      const r = exp((1 - eta) * alpha ** 2 * (cos(d) - 1));
      const w = (1 - eta) * alpha ** 2 * sin(d);
      const [x, y] = [at[a][0] * at[b][0] + at[a][1] * at[b][1], at[a][1] * at[b][0] - at[a][0] * at[b][1]];
      const [g, h] = [r * (x * cos(w) - y * sin(w)), r * (x * sin(w) + y * cos(w))];
      const i = 6 * a + b;
      out.re[i] = rho.re[i] * g - rho.im[i] * h;
      out.im[i] = rho.re[i] * h + rho.im[i] * g;
    }
    const sum = [0, 7, 14, 21, 28, 35].reduce((t, i) => t + out.re[i], 0);
    rho = { n: 6, re: out.re.map((v) => v / sum), im: out.im.map((v) => v / sum) };
  }
  near(max(apart(rho.re, run.rho.re), apart(rho.im, run.rho.im)), 0, 1e-7);
});

test("over many runs the atoms keep their chances, the fit has the spread 1/(2√(ηκt)) and Kalman knows his own", () => {
  const runs = Array.from({ length: 500 }, (_, i) => flowing({ count: 4, rate: 0.5, pulses: 40, efficiency: 0.8 }, i + 1));
  const start = chances(runs[0].first);
  start.forEach((w, m) => near(mean(500, (i) => runs[i - 1].now[m]), w, 0.05, `P(${2 - m})`));
  const fits = runs.map((r) => r.lines.fit.at(-1));
  const middle = mean(500, (i) => fits[i - 1]);
  near(middle, 0, 0.2);
  near(sqrt(mean(500, (i) => (fits[i - 1] - middle) ** 2)), sqrt(1 + 1 / (4 * 0.8 * 0.5)), 0.13, "Var(Jz) = N/4 and the noise");
  near(runs[0].lines.kalmanSpread.at(-1), 1 / sqrt(1 + 4 * 0.8 * scaleOf(runs[0])), 0.01);
});
/** κt that is read for each unit of η, for coherent light: the whole of its back-action. */
const scaleOf = (run) => run.p.rate * (scales(run.p).share / run.p.efficiency);

test("a setting changes what the same pulses do, and back again gives the same record", () => {
  const run = new Run(demo, { ...TEN, sending: "single" }, { seed: 4 });
  for (let i = 0; i < 3; i++) {
    run.act("send");
    run.advance(5); // no further than the pulse that was sent
  }
  assert.equal(run.t, 3);
  assert.equal(run.frame.record.length, 3);
  const before = run.frame.record.map((r) => r.reading);
  run.set({ phase: 0.6 });
  assert.equal(run.t, 3, "the record stays");
  assert.notDeepEqual(run.frame.record.map((r) => r.reading), before);
  run.set({ phase: START.phase });
  assert.deepEqual(run.frame.record.map((r) => r.reading), before);
  run.act("send");
  run.advance(0.3);
  assert.equal(run.frame.read, false, "on its way");
  assert.equal(run.frame.record.length, 3);
  run.advance(0.3);
  assert.equal(run.frame.read, true);
  assert.equal(run.frame.record.length, 4);
  const cut = new Run(demo, { ...TEN, runMode: "continuous", pulses: 300 }, { seed: 4 });
  const whole = new Run(demo, { ...TEN, runMode: "continuous", pulses: 300 }, { seed: 4 });
  whole.seek(0.7);
  for (const t of [0.2, 0.5, 1, 0.7]) cut.seek(t);
  assert.deepEqual(cut.readings, whole.readings);
});

test("ticks lie on round numbers, and an axis over time starts at the first sample", () => {
  assert.deepEqual(ticks(-4, 4, 3).major, [-4, -2, 0, 2, 4]);
  assert.deepEqual(ticks(0, 1, 5).major.map((v) => +v.toFixed(3)), [0, 0.2, 0.4, 0.6, 0.8, 1]);
  assert.deepEqual(ticks(1, 7, 4, true).major, [2, 4, 6]);
});

test("every preset runs, tells what it shows, and draws in both layouts and both styles", () => {
  for (const [name, preset] of Object.entries(demo.presets)) {
    const run = new Run(demo, { ...TEN, ...preset, sending: "train" }, { seed: 2 });
    for (const t of preset.runMode === "pulses" ? [0, 0.3, 2] : [0, 0.4, 1]) {
      run.seek(t);
      const { story, figure, rows } = demo.tell(run.frame, run.params);
      assert.ok(story.length > 40, name);
      assert.ok(![...figure, ...rows.flat()].some((v) => /NaN|undefined|Infinity/.test(v)), `${name} at ${t}: ${JSON.stringify([figure, rows])}`);
      for (const [w, h, theme] of [[980, 680, "dark"], [390, 590, "light"], [480, 300, "light"]]) {
        const c = new Recorder("m-");
        demo.pictures.stage.still(c, { frame: run.frame, params: run.params, t: run.t, w, h, theme: themes[theme], keep: {}, still: true, room: 0, head: 0, ratio: 1, angle: demo.pictures.stage.home() });
        assert.ok(!/NaN|undefined|Infinity/.test(c.svg(w, h, { title: "", paper: themes[theme].paper }).replace(/href="data:[^"]*"/g, "")), `${name} at ${t}, ${w} × ${h}`);
      }
    }
  }
});

/** A picture of a run, as SVG, and what it has kept for a hand. */
function drawn(params, { t = 2, w = 980, h = 680 } = {}) {
  const run = new Run(demo, { ...TEN, count: 40, left: 20, sending: "train", ...params }, { seed: 2 });
  run.seek(t);
  const [c, keep] = [new Recorder("m-"), {}];
  demo.pictures.stage.still(c, { frame: run.frame, params: run.params, t: run.t, w, h, theme: themes.light, keep, still: true, room: 0, head: 0, ratio: 1, angle: demo.pictures.stage.home() });
  return { run, keep, svg: c.svg(w, h, { title: "", paper: "#fff" }) };
}
const { hand } = demo.pictures.stage;
/** Drags from one point to another as a page does, drawing anew after each step, and gives the settings at the end, or null where there was nothing to take hold of. */
function dragged(params, from, steps, more) {
  let p = settle(demo, { ...TEN, count: 40, left: 20, sending: "train", ...params });
  const keep = drawn(p, more).keep;
  const view = { get params() { return p; }, set: (v) => { p = settle(demo, v, p); } };
  if (hand.down({ x: from[0], y: from[1] }, { keep }, view) === false) return null;
  for (const [x, y] of steps) {
    hand.move({ x, y }, { keep }, view);
    keep.graph = drawn(p, more).keep.graph;
  }
  hand.up({ x: 0, y: 0 }, { keep }, view);
  return { p, graph: keep.graph };
}

test("a drag on the map of readings takes what is under the pointer along, and each shadow moves its own axis only", () => {
  for (const [params, more] of [[{}, {}], [{}, { w: 390, h: 590 }], [{ axes: "fixed", jLow: -5, jHigh: 9 }, {}], [{ count: 7 }, {}], [{ runMode: "continuous", pulses: 200 }, { t: 0.5 }]]) {
    const { graph } = drawn(params, more).keep;
    const [x, y, w, h] = graph.parts[0].at;
    const mid = [x + w / 2, y + h / 2];
    const { p, graph: after } = dragged(params, mid, [[mid[0] + 9, mid[1] - 4], [mid[0] + 20, mid[1] - 15]], more);
    near(p.moveJ, -20 * graph.scale.x, 0.006, "along the spin");
    near(p.moveY, -15 * graph.scale.y, 0.006, "along the readings");
    near(after.by.x, p.moveJ, 1e-12);
    near(after.scale.x, graph.scale.x, 1e-9, "nothing is stretched");
    for (const part of graph.parts.slice(1)) {
      const [a, b] = [part.at[0] + 8, part.at[1] + 8];
      const { p: one } = dragged(params, [a, b], [[a + 12, b + 12]], more);
      assert.deepEqual([one.moveJ !== 0, one.moveY !== 0], [Boolean(part.x), Boolean(part.y)]);
    }
  }
});

test("the map can't be dragged out of sight, photons move in whole steps, and a press alone or one on a ball moves nothing", () => {
  const { graph } = drawn({}).keep;
  const [x, y] = [graph.parts[0].at[0] + 30, graph.parts[0].at[1] + 30];
  const { p, graph: after } = dragged({}, [x, y], [[x + 9000, y - 9000]]);
  const { frame } = drawn(p).run;
  near((frame.window.low + frame.window.high) / 2 + after.by.x, -20, 0.006, "its middle stays among the atoms");
  near((frame.window.from + frame.window.to) / 2 + after.by.y, frame.outcomes[0], 0.006, "and among the readings");
  assert.deepEqual(drawn({ moveJ: -400, moveY: -400 }).keep.graph.by, { x: after.ends.x[0], y: after.ends.y[0] }, "nor by a slider");
  const counted = dragged({ detector: "count" }, [x, y], [[x, y + 31]]);
  assert.ok(counted.p.moveY > 0 && Number.isInteger(counted.graph.by.y));
  for (const moveY of [-90, 90]) assert.ok(Number.isInteger(drawn({ detector: "count", moveY }).keep.graph.by.y));
  const still = dragged({}, [x, y], [[x + 2, y + 1]]);
  assert.deepEqual([still.p.moveJ, still.p.moveY], [0, 0]);
  assert.equal(dragged({}, [200, 200], [[260, 200]]), null, "the balls turn there");
});

test("the map's columns stand over their own m, wherever the map has been moved", () => {
  // Moved by whole atoms, the columns that are still in sight are the same pixels at another place; by a part of one, they are cut by the frame.
  const map = (params) => {
    const { svg, keep } = drawn(params);
    const [x, y, w, h] = keep.graph.parts[0].at;
    const at = [...svg.matchAll(/<image\b[^>]*>/g)].map(([tag]) => Object.fromEntries([...tag.matchAll(/\b(x|y|width|height)="([^"]*)"/g)].map(([, name, v]) => [name, Number(v)])));
    return { graph: keep.graph, main: [x, y, w, h], image: at.find((one) => Math.abs(one.y - y) < 0.1 && Math.abs(one.height - h) < 0.1 && one.x <= x + 0.1 && one.x + one.width >= x + w - 0.1) };
  };
  for (const count of [40, 7]) {
    const home = drawn({ count }).run.frame.window;
    for (const moveJ of [0, 1, 0.3, -2.7]) {
      const { image, main, graph } = map({ count, moveJ });
      const low = home.low + graph.by.x; // the value of Jz at the left edge of the frame
      const first = low - (main[0] - image.x) * graph.scale.x; // and at the left edge of the first column, which is half an atom below some m
      near((((first + 0.5 + count / 2) % 1) + 1.5) % 1, 0.5, 0.01, `${count} atoms, moved by ${moveJ}`);
      near(((image.width * graph.scale.x) % 1 + 0.5) % 1, 0.5, 0.01, "whole columns");
    }
  }
});

test("moving the map leaves the run, the readings and every other chart as they are, and the button puts it back", () => {
  const [a, b] = [drawn({}), drawn({ moveJ: 6, moveY: 1.5 })];
  assert.deepEqual(demo.readings(a.run.frame, a.run.params), demo.readings(b.run.frame, b.run.params));
  const back = demo.buttons.find(({ label }) => label === "Centre the map");
  assert.ok(!back.when(a.run.params) && back.when(b.run.params));
  const home = { ...b.run.params, ...back.set(b.run.params) };
  assert.deepEqual(settle(demo, home), a.run.params);
  for (const preset of Object.values(demo.presets)) assert.deepEqual([preset.moveJ, preset.moveY], [0, 0], "a preset starts with the map where it was");
});

test("light that is lost wears the coherences by all it should, however hard each pulse pushes", () => {
  // Waves that are pushed far apart turn fast against each other. Read across the push the light tells nothing, and with Gaussian light the limit is exact.
  for (const more of [{ count: 20, preparation: "noon", rate: 15.4 }, { count: 12, rate: 20 }, { count: 12, rate: 20, probe: "squeezed", squeeze: 1.2 }]) {
    const run = new Current(given({ runMode: "continuous", interaction: "push", angle: 0, efficiency: 0.5, pulses: 4, ...more }), { random: randomFrom(3) });
    run.seek(0.25);
    const f = run.frame();
    near(f.like, 1, 1e-9, "overlap with the limit");
    if (more.preparation) near(f.purity, 0.5, 1e-9, "a NOON state is a mixture of its two halves");
  }
});

test("the continuous limit is a state at every step, and has no atoms where there were none", () => {
  const starts = [{ count: 20, preparation: "noon" }, { count: 100, preparation: "noon" }, { count: 9, preparation: "number", left: 4 }, { count: 100, preparation: "cat", tilt: 5 }, { count: 100, tilt: 0 }, { count: 60, tilt: 3 }, { count: 20 }];
  for (const start of starts) for (const more of [{ rate: 25.266 }, { rate: 30, efficiency: 0.4 }, { rate: 30, angle: 30 }, { rate: 30, interaction: "push" }]) {
    for (const luck of [() => 0.5, randomFrom(5)]) {
      const run = new Current(given({ runMode: "continuous", amplitude: 2, pulses: 4, ...start, ...more }), { random: luck });
      const size = start.count + 1;
      for (let n = 0; n <= 4; n++) {
        run.seek(n / 4);
        const f = run.frame();
        const rho = run.limitAt(n);
        const p = Array.from({ length: size }, (_, s) => rho.re[s * (size + 1)]);
        const words = JSON.stringify({ ...start, ...more, n });
        near(p.reduce((a, b) => a + b, 0), 1, 1e-12, `trace ${words}`);
        assert.ok(rho.re.every(Number.isFinite) && rho.im.every(Number.isFinite), words);
        p.forEach((v, s) => assert.ok(v >= 0 && (v === 0 || f.prior[s] > 0), `support ${words}`));
        for (let a = 0; a < size; a++) for (let b = 0; b < a; b++) assert.ok(rho.re[a * size + b] ** 2 + rho.im[a * size + b] ** 2 <= p[a] * p[b] * (1 + 1e-9) + 1e-300, `minors ${words}`);
        assert.ok(f.like >= 0 && f.like <= 1 + 1e-9, `overlap ${words}`);
        if (!n) continue;
        const mean = p.reduce((sum, v, s) => sum + v * (start.count / 2 - s), 0);
        near(f.lines.limit[n - 1], mean, 1e-9 * size, `mean ${words}`);
        near(f.lines.limitSpread[n - 1], sqrt(max(p.reduce((sum, v, s) => sum + v * (start.count / 2 - s - mean) ** 2, 0), 0)), 1e-6 * size, `spread ${words}`);
      }
    }
  }
});

test("what was read is saved as it was: one line for each pulse, and nothing made up", () => {
  const p = given({ sending: "train" });
  const run = demo.simulate(p, { random: randomFrom(7) });
  run.seek(5);
  const f = run.frame();
  const lines = observed(f).trim().split("\n");
  assert.equal(lines.length, 6);
  lines.slice(1).forEach((line, i) => near(Number(line.split(",")[1]), f.record[i].reading, 1e-8));
  const q = given({ runMode: "continuous", pulses: 50 });
  const flow = demo.simulate(q, { random: randomFrom(7) });
  flow.seek(20);
  const g = flow.frame();
  const table = observed(g).trim().split("\n").map((line) => line.split(","));
  assert.equal(table.length, g.k + 1);
  assert.ok(table.every((row) => row.length === 9));
  near(Number(table[g.k][3]), g.lines.exact[g.k - 1], 1e-8);
});

// --- a second round: mixtures, atoms that move, and settings that count from the next pulse -----------------------------------------------
const MOVES = { motion: "on", tunnel: 1.3, repulsion: -2.4 };
/** exp(−iH) for H = χ Jz² + Ω Jx from the Bose–Hubbard terms on |n_L, n_R⟩, by its power series after halving: another way than the lab's. */
function expH(n, omega, chi) {
  const size = n + 1;
  const [h, k] = [new Float64Array(size * size), 6 + Math.ceil(Math.log2(1 + (abs(chi) * n * n) / 4 + (abs(omega) * n) / 2))];
  for (let i = 0; i < size; i++) { // i atoms on the right
    h[i * size + i] = (chi * ((n - i) ** 2 + i ** 2)) / 2 - (chi * n * n) / 4;
    if (i) h[i * size + i - 1] = h[(i - 1) * size + i] = (omega / 2) * sqrt((n - i + 1) * i); // K a_R†a_L, K = Ω/2
  }
  const times = (a, b) => {
    const out = { re: new Float64Array(size * size), im: new Float64Array(size * size) };
    for (let i = 0; i < size; i++) for (let l = 0; l < size; l++) for (let j = 0; j < size; j++) {
      const [x, y, u, v] = [a.re[i * size + l], a.im[i * size + l], b.re[l * size + j], b.im[l * size + j]];
      out.re[i * size + j] += x * u - y * v;
      out.im[i * size + j] += x * v + y * u;
    }
    return out;
  };
  const one = { re: Float64Array.from(h, (_, i) => +(i % (size + 1) === 0)), im: new Float64Array(size * size) };
  const step = { re: new Float64Array(size * size), im: h.map((v) => -v / 2 ** k) };
  let [sum, term] = [one, one];
  for (let i = 1; i < 14; i++) {
    term = times(term, step);
    term = { re: term.re.map((v) => v / i), im: term.im.map((v) => v / i) };
    sum = { re: sum.re.map((v, s) => v + term.re[s]), im: sum.im.map((v, s) => v + term.im[s]) };
  }
  for (let i = 0; i < k; i++) sum = times(sum, sum);
  return sum;
}
const applied = (U, v) => {
  const size = v.re.length;
  const out = { re: new Float64Array(size), im: new Float64Array(size) };
  for (let a = 0; a < size; a++) for (let b = 0; b < size; b++) {
    out.re[a] += U.re[a * size + b] * v.re[b] - U.im[a * size + b] * v.im[b];
    out.im[a] += U.re[a * size + b] * v.im[b] + U.im[a * size + b] * v.re[b];
  }
  return out;
};
const same = (a, b, by, words) => near(max(apart(a.re, b.re), apart(a.im, b.im)), 0, by, words);

test("atoms that tunnel and repel move by the Bose–Hubbard model of two modes, in either basis, as states and as mixtures", () => {
  for (const [n, omega, chi] of [[1, 0.7, 0.4], [6, 1.3, -0.6], [21, 0.4, 0.05]]) {
    const U = moved(n, omega, chi);
    const v = spinState.coherent(n, 1.1, 0.7);
    const on = carry(U, v);
    same(matrixOf(on), matrixOf(applied(expH(n, omega, chi), v)), 1e-10, `${n} atoms`); // the phase that all share is left out
    same(matrixOf(on), carryBoth(U, matrixOf(v)), 1e-11);
    same(matrixOf(toX(on)), matrixOf(carry(moved(n, omega, chi, "x"), toX(v))), 1e-10, "by Jx");
    same(matrixToX(matrixFromX(matrixOf(v))), matrixOf(v), 1e-12);
  }
  // Tunnelling alone turns the spin about x by Ωt: from the top, z goes as cos and y as −sin
  const [x, y, z] = pointing(matrixOf(carry(moved(30, 0.6, 0), spinState.coherent(30, 0, 0))));
  near(x, 0, 1e-12);
  near(y, -sin(0.6), 1e-10);
  near(z, cos(0.6), 1e-10);
});

test("a run of pulses with motion and mixtures is one Kraus operator after the other", () => {
  for (const start of [{}, { preparation: "mixed", mixed: 40, tilt: 60, azimuth: 35 }]) for (const shift of ["keep", "cancel"]) {
    const p = given({ count: 4, amplitude: 1.5, phase: 0.4, sending: "train", shift, ...MOVES, ...start });
    const run = new Pulses(p, { random: randomFrom(3) });
    run.seek(5);
    const f = run.frame();
    let all = prepared(p);
    const U = expH(4, p.tunnel, p.repulsion / 4);
    f.record.forEach((r, k) => {
      if (k) all = all.map((v) => applied(U, v));
      const mean = momentsOf(chances(all)).mean;
      near(r.before.mean, mean, 1e-7, `before pulse ${k + 1}`);
      const K = [2, 1, 0, -1, -2].map((m) => { // ⟨y|α e^{iφm}⟩, with the mean light shift taken out if asked for
        const [a, b] = [1.5 * cos(0.4 * m), 1.5 * sin(0.4 * m)];
        const w = -sqrt(2) * a * r.reading + a * b - (shift === "cancel" ? 1.5 ** 2 * 0.4 * m : 0);
        const size = PI ** -0.25 * exp(-((r.reading - sqrt(2) * b) ** 2) / 2);
        return [size * cos(w), size * sin(w)];
      });
      all = all.map((v) => ({ re: v.re.map((x, i) => x * K[i][0] - v.im[i] * K[i][1]), im: v.re.map((x, i) => x * K[i][1] + v.im[i] * K[i][0]) }));
      const by = 1 / sqrt(chances(all).reduce((a, b) => a + b, 0));
      all = all.map((v) => ({ re: v.re.map((x) => x * by), im: v.im.map((x) => x * by) }));
      near(r.mean, momentsOf(chances(all)).mean, 1e-7, `after pulse ${k + 1}`);
      near(r.is.purity, purity(matrixOf(all)), 1e-7);
    });
  }
});

const middle = (n, f) => Array.from({ length: n }, (_, i) => f(i + 1)).sort((a, b) => a - b)[n >> 1];
test("with motion, exact pulses still come to the limit", () => {
  for (const more of [{}, { efficiency: 0.6, preparation: "mixed", mixed: 50 }, { interaction: "across" }]) {
    const off = [60, 960].map((pulses) => middle(9, (seed) => 1 - flowing({ rate: 1, tunnel: 6, repulsion: 3, motion: "on", ...more, pulses }, seed).frame().like));
    assert.ok(off[1] < 2e-3 && off[0] / off[1] > 4, `${JSON.stringify(more)} ${off}`);
  }
});

test("the limit with motion is the stochastic master equation with −i[H, ρ], step by step", () => {
  const p = { count: 3, tilt: 70, azimuth: 40, efficiency: 0.7, angle: 60, rate: 0.5, pulses: 2000, ...MOVES };
  const run = flowing(p);
  const [u, back] = [run.u, run.back];
  let { re, im } = matrixOf(run.first);
  const m = [1.5, 0.5, -0.5, -1.5];
  const H = Array.from({ length: 16 }, (_, i) => (i % 5 === 0 ? (p.repulsion / 3) * m[i / 5] ** 2 : abs(((i / 4) | 0) - (i % 4)) === 1 ? (p.tunnel / 2) * [0, sqrt(3), 2, sqrt(3)][max((i / 4) | 0, i % 4)] : 0) / 2000);
  for (let s = 0; s < run.k; s++) {
    const z = run.lines.current[s] / sqrt(2000);
    const [nr, ni] = [new Float64Array(16), new Float64Array(16)];
    for (let a = 0; a < 4; a++) for (let b = 0; b < 4; b++) {
      const [x, y] = [u[0] * (m[a] + m[b]), u[1] * (m[a] - m[b])];
      const f = 1 - (back * (m[a] - m[b]) ** 2) / 2 + x * z + ((x * x - y * y) * (z * z - 1)) / 2;
      const g = y * z + x * y * (z * z - 1);
      const i = 4 * a + b;
      nr[i] += re[i] * f - im[i] * g;
      ni[i] += re[i] * g + im[i] * f;
      for (let k = 0; k < 4; k++) { // −i(Hρ − ρH)
        nr[i] += H[4 * a + k] * im[4 * k + b] - im[4 * a + k] * H[4 * k + b];
        ni[i] -= H[4 * a + k] * re[4 * k + b] - re[4 * a + k] * H[4 * k + b];
      }
    }
    const sum = nr[0] + nr[5] + nr[10] + nr[15];
    [re, im] = [nr.map((v) => v / sum), ni.map((v) => v / sum)];
  }
  const z = re[0] * 1.5 + re[5] * 0.5 - re[10] * 0.5 - re[15] * 1.5;
  near(run.lines.limit.at(-1), z, 4e-3);
  near(purity(run.limit.rho), re.reduce((s, v, i) => s + v * v + im[i] ** 2, 0), 6e-3, "purity");
});

test("Kalman's filter for the whole spin is the one for a number while nothing moves, and follows many atoms that do", () => {
  const still = flowing({ count: 30, rate: 1, pulses: 200, tilt: 60 });
  const g = 2 * still.u[0];
  let [middle, variance] = [15 * cos(PI / 3), (30 / 4) * sin(PI / 3) ** 2];
  still.lines.current.forEach((c, k) => {
    const v = 1 / (1 / variance + g * g);
    middle = v * (middle / variance + (g * c) / sqrt(200));
    variance = v;
    near(still.lines.kalman[k], middle, 1e-8);
    near(still.lines.kalmanSpread[k], sqrt(variance), 1e-8);
  });
  const run = flowing({ count: 100, tilt: 60, azimuth: 40, amplitude: 6, interaction: "push", angle: 45, rate: 0.02, pulses: 300, motion: "on", tunnel: 3, repulsion: 1 });
  const told = pointing(run.frame() && matrixOf(run.limit.v)).map((v) => 50 * v);
  const guess = new SpinFilter(matrixOf(run.limit.v), "z").mean; // the moments of a state are its own
  told.forEach((v, i) => near(guess[i], v, 1e-9));
  near(run.lines.kalman.at(-1), run.lines.limit.at(-1), 0.5);
  near(run.lines.kalmanSpread.at(-1), run.lines.limitSpread.at(-1), 0.3);
  const { mean: m, spread } = moments(matrixOf(spinState.coherent(8, 0, 0)));
  near(m[2], 4, 1e-12);
  near(spread[0][0], 2, 1e-12);
  near(spread[1][1], 2, 1e-12);
});

test("estimates are as wide as the atoms and the light together, and their correlation with the atoms says how far a reading moves them", () => {
  const p = given({ count: 40, amplitude: 1, phase: 0.05, sending: "train" });
  const run = new Pulses(p, { random: randomFrom(1) });
  run.seek(40);
  const { record } = run.frame();
  for (const [i, r] of record.entries()) {
    const [V, s] = [r.before.spread ** 2, r.noise ** 2];
    near(r.noise, 1 / (2 * 1 * 0.05), 1e-4);
    near(r.width, sqrt(V + s), 0.03, "the variances add");
    near(r.correlation, sqrt(V / (V + s)), 0.006, "correlation");
    near(r.mean - r.before.mean, (V / (V + s)) * (r.guess - r.before.mean), 0.06, `pulse ${i + 1} moves the state by r²`);
    near(r.spread ** 2, (1 - V / (V + s)) * V, 0.35, "and narrows it by as much");
  }
  assert.ok(record.at(-1).before.spread < 0.5 * record[0].before.spread, "the atoms get sharper");
  assert.ok(record.at(-1).width > 0.95 * record[0].width, "the estimates hardly do");
  assert.ok(record.at(-1).correlation < 0.55 * record[0].correlation);
});

test("the mean reading is √2 α sin φm, and past a quarter turn one reading fits several splits", () => {
  const f = (more) => {
    const run = new Pulses(given({ sending: "train", ...more }), { random: randomFrom(2) });
    run.seek(1);
    return run.frame();
  };
  const { curve, both, step, outcomes, chances: [law] } = f({ count: 16, phase: 0.4, amplitude: 2 });
  for (const [m, v] of curve.line) near(v, 2 * sqrt(2) * sin(0.4 * m), 1e-9);
  for (let i = 4; i < 13; i++) { // and it is the mean of the chances
    let sum = 0;
    outcomes.forEach((q, k) => (sum += q * both[i * outcomes.length + k]));
    near((sum * step) / law[i], 2 * sqrt(2) * sin(0.4 * (8 - i)), 1e-4);
  }
  const fits = curve.solve(1.9).sort((a, b) => a - b);
  assert.equal(fits.length, 2);
  near(fits[0], Math.asin(1.9 / (2 * sqrt(2))) / 0.4, 1e-3);
  near(fits[1], PI / 0.4 - fits[0], 1e-3);
  assert.equal(curve.solve(3).length, 0);
  assert.equal(f({ count: 16, phase: PI / 16 - 1e-3 }).curve.solve(1).length, 1, "none folds while φN < π");
  const push = f({ count: 6, coupling: "push", angle: 60, phase: 0.3 });
  for (const [m, v] of push.curve.line) near(v, push.line.mean + push.line.slope * m, 1e-6, "a push never bends");
});

test("a new strength can count from the next pulse on, and leaves the rest as it was", () => {
  for (const runMode of ["pulses", "continuous"]) {
    const [t, end, change] = runMode === "pulses" ? [3, 6, { phase: 0.5 }] : [0.4, 1, { rate: 12 }];
    const start = { ...TEN, runMode, sending: "train", pulses: 200, applies: "next" };
    const [a, b] = [start, start].map((p) => new Run(demo, p, { seed: 6 }));
    const past = (run) => (runMode === "pulses" ? run.frame.record.slice(0, 3).flatMap((r) => [r.reading, r.mean, r.spread]) : ["current", "exact", "limit", "fit", "kalman"].flatMap((name) => [...run.frame.lines[name].slice(0, 80)]));
    a.seek(t);
    b.seek(t);
    const was = past(a);
    a.set(change);
    assert.deepEqual(past(a), was, "nothing that is there changes");
    if (runMode === "pulses") assert.ok(a.frame.ahead, "the next pulse is shown as it would be");
    a.seek(end);
    b.seek(end);
    assert.deepEqual(past(a), was, "nor later on");
    assert.notDeepEqual(a.readings, b.readings);
    const there = a.readings;
    a.seek(t);
    a.seek(end);
    near(apart(Object.values(there).map(Number), Object.values(a.readings).map(Number)), 0, 1e-9, "the way back and forth finds the same");
    a.set({ applies: "replay" });
    const all = new Run(demo, { ...TEN, ...start, ...change, applies: "replay" }, { seed: 6 });
    all.seek(end);
    assert.deepEqual(a.readings, all.readings, "and all pulses can go by it after all");
  }
  // Readings of two strengths count by how sharp they are
  const run = new Run(demo, { ...TEN, sending: "train", applies: "next" }, { seed: 3 });
  run.seek(2);
  run.set({ phase: 0.45 });
  run.seek(3);
  const { record, fits } = run.frame;
  const w = record.map((r) => r.noise ** -2);
  near(w[2] / w[0], 9, 1e-5);
  near(fits[2], record.reduce((s, r, i) => s + r.guess * w[i], 0) / (w[0] + w[1] + w[2]), 1e-12);
  // The atoms' start is another run
  run.set({ count: 20 });
  assert.equal(run.frame.record.length, 3);
  assert.ok(run.frame.record.every((r) => abs(r.noise - record[2].noise) < 1e-9));
});

test("a change of what is read halfway goes on from the same state", () => {
  const run = new Run(demo, { ...TEN, runMode: "continuous", pulses: 200, applies: "next", rate: 1, tilt: 60 }, { seed: 2 });
  run.seek(0.5);
  const before = run.frame.spins.map((v) => [...v]);
  run.set({ interaction: "across" });
  run.frame.spins.forEach((v, i) => near(apart(v, before[i]), 0, 1e-9));
  assert.equal(run.frame.axis, "x");
  run.set({ motion: "on", tunnel: 5 });
  run.frame.spins.forEach((v, i) => near(apart(v, before[i]), 0, 1e-9));
  run.seek(1);
  assert.ok(run.frame.like > 0.97, `${run.frame.like}`);
});

test("a pulse can be read at once", () => {
  const run = new Run(demo, { ...TEN, flight: "instant" }, { seed: 4 });
  const slow = new Run(demo, TEN, { seed: 4 });
  for (let i = 1; i < 4; i++) {
    run.act("send");
    assert.equal(run.frame.read, true);
    assert.equal(run.frame.record.length, i);
    assert.equal(run.t, run.end, "nothing is left to play");
    slow.act("send");
    slow.advance(1);
  }
  assert.deepEqual(run.frame.record.map((r) => r.reading), slow.frame.record.map((r) => r.reading));
});

test("a reading purifies on average, by what is learnt less what is lost", () => {
  // E dTr ρ²/dt = 4ηκ Tr(ρ δJ ρ δJ) − (1 − η)κ Σ(m − m′)²|ρ|², over the two signs of dW for one short step
  for (const efficiency of [1, 0.6, 0.2]) {
    const p = given({ runMode: "continuous", count: 5, preparation: "mixed", mixed: 30, tilt: 70, rate: 1e-4, pulses: 4, efficiency, amplitude: 3 });
    const run = new Current(p, { random: () => 0.5 });
    const rho = matrixOf(prepared(p));
    const m = [2.5, 1.5, 0.5, -0.5, -1.5, -2.5];
    const { mean: middle } = momentsOf(chances(prepared(p)));
    const kappa = run.back; // of one pulse
    let told = 0;
    const learnt = 4 * efficiency * kappa * m.reduce((t, x, a) => t + m.reduce((v, y, b) => v + (rho.re[6 * a + b] ** 2 + rho.im[6 * a + b] ** 2) * (x - middle) * (y - middle), 0), 0);
    for (let a = 0; a < 6; a++) for (let b = 0; b < 6; b++) told += (rho.re[6 * a + b] ** 2 + rho.im[6 * a + b] ** 2) * kappa * (4 * efficiency * (m[a] - middle) * (m[b] - middle) - (1 - efficiency) * (m[a] - m[b]) ** 2);
    let sum = 0;
    for (const s of [-1, 1]) {
      const g = run.u[0];
      const z = 2 * g * middle + s;
      const next = rho.re.map((_, i) => { // the map of one step, by hand
        const [a, b] = [(i / 6) | 0, i % 6];
        return exp(g * (m[a] + m[b]) * z - g * g * (m[a] ** 2 + m[b] ** 2) - ((kappa - g * g) * (m[a] - m[b]) ** 2) / 2);
      });
      const tr = m.reduce((t, _, a) => t + rho.re[7 * a] * next[7 * a], 0);
      sum += next.reduce((t, w, i) => t + (w / tr) ** 2 * (rho.re[i] ** 2 + rho.im[i] ** 2), 0) / 2;
    }
    near((sum - purity(rho)) / learnt, told / learnt, 2e-3 * max(1, abs(told / learnt)), `η = ${efficiency}`);
  }
  assert.ok(mean(12, (seed) => flowing({ preparation: "mixed", rate: 4, pulses: 60 }, seed).lines.purity.at(-1)) > 0.75);
  assert.ok(flowing({ rate: 4, pulses: 60 }).lines.purity.every((v) => v === 1), "a pure state stays pure while all light is read");
});

test("nothing drawn over time leaves its box, unless the limits are fixed", () => {
  for (const [name, preset] of Object.entries(demo.presets)) {
    if (preset.runMode !== "continuous") continue;
    for (const seed of [1, 2]) {
      const run = new Run(demo, { ...TEN, ...preset, pulses: Math.min(preset.pulses, 400) }, { seed });
      let last = null;
      for (const t of [0.1, 0.5, 1]) {
        run.seek(t);
        const { course: [low, high], lines, k, most } = run.frame;
        for (const line of ["exact", "limit", "kalman"]) assert.ok(lines[line].slice(0, k).every((v) => v >= low && v <= high), `${name}: ${line}`);
        assert.ok(lines.fit[k - 1] >= low && lines.fit[k - 1] <= high || !Number.isFinite(lines.fit[k - 1]) || t < 1, `${name}: fit`);
        assert.ok(lines.current.slice(0, k).every((v) => abs(v) <= most));
        if (last) assert.ok(low <= last[0] + 1 && high >= last[1] - 1, "it only grows, up to a round number");
        last = [low, high];
      }
    }
  }
});

test("whatever was set before, a run that goes over all pulses again is a fresh one", () => {
  const same_ = (a, b, words) => {
    const [x, y] = [a, b].map((run) => Object.values(run.readings).concat(run.frame.record?.flatMap((r) => [r.reading, r.mean, r.is.purity]) ?? [...run.frame.lines.exact, ...run.frame.lines.kalman]));
    assert.deepEqual(x, y, words);
    assert.ok(x.every((v) => v === null || Number.isFinite(v)), words);
  };
  for (const preparation of ["spin", "mixed"]) for (const [from, to] of [[10, 20], [20, 10]]) { // the motion between pulses is kept for the next gap, but not for another number of atoms
    const p = { sending: "train", motion: "on", tunnel: 0.3, preparation, applies: "replay" };
    const [run, fresh] = [from, to].map((count) => new Run(demo, { ...TEN, ...p, count }, { seed: 5 }));
    run.seek(2);
    void run.frame;
    run.set({ count: to });
    fresh.seek(2);
    same_(run, fresh, `${from} to ${to} atoms, ${preparation}`);
  }
  const luck = randomFrom(12);
  const pick = (all) => all[Math.floor(luck() * all.length)];
  const some = {
    count: [3, 6, 9], preparation: ["spin", "mixed", "noon"], mixed: [40, 100], tilt: [40, 90], motion: ["on", "off"], tunnel: [0, 0.3, 1.1], repulsion: [0, -0.8, 2], course: ["held", "ramp"], tunnelEnd: [0, 1],
    phase: [0.1, 0.4], rate: [0.5, 3], pulses: [20, 50], probe: ["coherent", "squeezed"], coupling: ["phase", "push", "across"], interaction: ["phase", "push", "across"], shift: ["keep", "cancel"], angle: [45, 90], efficiency: [0.6, 1],
    applies: ["replay", "next"],
  };
  for (const runMode of ["pulses", "continuous"]) {
    const run = new Run(demo, { ...TEN, runMode, sending: "train", count: 6, pulses: 20 }, { seed: 9 });
    for (let i = 0; i < 40; i++) {
      run.set(Object.fromEntries(Array.from({ length: 2 }, () => pick(Object.keys(some))).map((name) => [name, pick(some[name])])));
      run.seek(runMode === "pulses" ? pick([1, 3, 5]) : pick([0.3, 0.7, 1]));
      void run.frame;
      if (i % 4 !== 3) continue;
      run.set({ applies: "replay" });
      const fresh = new Run(demo, run.params, { seed: 9 });
      fresh.seek(run.t);
      same_(run, fresh, `after ${i + 1} changes: ${JSON.stringify(run.params)}`);
    }
  }
});

test("the words of a current: atoms that repulsion keeps on one side stay there, and a change after the end waits for the next run", () => {
  const base = { runMode: "continuous", count: 60, amplitude: 4, rate: 0.001, pulses: 400, motion: "on" };
  for (const [tilt, azimuth, tunnel, repulsion, stays] of [[45, 0, 12.5, 50, true], [45, 0, 12.5, 0, false], [45, 0, 12.5, 10, false], [45, 180, 6, 60, true], [45, 180, 12.5, 40, false], [60, 0, -12.5, -50, true], [90, 0, 12.5, 50, false], [45, 180, -12.5, 50, true]]) {
    const run = new Run(demo, { ...TEN, ...base, tilt, azimuth, tunnel, repulsion }, { seed: 3 });
    run.seek(1);
    const { lines } = run.frame;
    const words = `${tilt}°, ${azimuth}°, Ω ${tunnel}, Nχ ${repulsion}`;
    assert.equal(/one side/.test(demo.tell(run.frame, run.params).story), stays, words);
    const least = Math.min(...lines.exact);
    assert.ok(stays ? least > 0 : least < 1.5, `${words}: down to ${least}`);
  }
  const run = new Run(demo, { ...TEN, ...base, applies: "next", preparation: "mixed", tunnel: 5, repulsion: 40, pulses: 50, rate: 1 }, { seed: 3 });
  run.seek(0.5);
  assert.doesNotMatch(demo.tell(run.frame, run.params).story, /one side/, "a mixture starts on no side");
  run.set({ tunnel: 10 });
  assert.equal(run.frame.waiting, false);
  run.seek(1);
  run.set({ tunnel: 20 });
  assert.match(demo.tell(run.frame, run.params).story, /Start again/);
  run.set({ tunnel: 10 });
  assert.equal(run.frame.waiting, false, "taken back");
});

test("only a spin that the motion changes is said to change: Jz by tunnelling, Jx by repulsion", () => {
  for (const runMode of ["pulses", "continuous"]) for (const [reads, coupling, word] of [["Jz", "phase", "tunnel"], ["Jx", "across", "repel"]]) for (const [tunnel, repulsion] of [[0.3, 0], [0, 0.65]]) {
    const run = new Run(demo, { ...TEN, ...START, runMode, sending: "train", coupling, interaction: coupling, tilt: 60, amplitude: 4, rate: 0.5, pulses: 400, motion: "on", tunnel, repulsion }, { seed: 5 });
    run.seek(runMode === "pulses" ? 3 : 1);
    const { frame, params } = run;
    const { story, rows } = demo.tell(frame, params);
    const changes = Boolean(reads === "Jz" ? tunnel : repulsion);
    const words = `${runMode}, ${reads}, Ω ${tunnel}, Nχ ${repulsion}: ${story}`;
    assert.equal(frame.axis, reads === "Jx" ? "x" : "z", words);
    assert.equal(frame.moves, changes, words);
    assert.equal(rows.some(([name]) => name === "Linear fit"), !changes, words);
    if (changes) assert.match(story, new RegExp(`atoms ${word}.*${reads}`), words);
    else assert.doesNotMatch(story, /atoms (tunnel|repel)/, words);
  }
});

test("atoms are said to stay on one side only under one H from the start on, and where the run did", () => {
  const base = { runMode: "continuous", preparation: "spin", count: 20, tilt: 45, azimuth: 0, amplitude: 4, rate: 0.001, pulses: 400, motion: "on", tunnel: 12.5, repulsion: 50 };
  const said = (run) => demo.tell(run.frame, run.params).story;
  const held = new Run(demo, base, { seed: 3 });
  held.seek(1);
  assert.ok(Math.min(...held.frame.lines.exact) > 0);
  assert.match(said(held), /one side/, "held");
  const ramp = new Run(demo, { ...TEN, ...base, repulsion: 0, course: "ramp", tunnelEnd: 12.5, repulsionEnd: 50 }, { seed: 3 });
  ramp.seek(1);
  assert.ok(Math.min(...ramp.frame.lines.exact) < 0, "the ramp lets them over");
  assert.doesNotMatch(said(ramp), /one side/, "ramp");
  const turned = new Run(demo, { ...TEN, ...base, repulsion: 0, applies: "next" }, { seed: 3 });
  turned.seek(0.5);
  turned.set({ repulsion: 50 });
  turned.seek(1);
  assert.equal(turned.frame.motion.chi * 20, 50);
  assert.doesNotMatch(said(turned), /one side/, "switched on later");
  let crossed = 0;
  for (let seed = 1; seed <= 10; seed++) {
    const watched = new Run(demo, { ...TEN, ...base, count: 10, rate: 1, pulses: 1000 }, { seed });
    watched.seek(1);
    if (Math.min(...watched.frame.lines.exact) > 0) continue;
    crossed++;
    assert.doesNotMatch(said(watched), /one side/, `watched closely, seed ${seed}`);
  }
  assert.ok(crossed, "watching closely lets some over");
});

test("the next pulse is shown as it will be when it is sent, and showing it leaves the run alone", () => {
  for (const change of [{ phase: 0.5 }, { angle: 50, amplitude: 3 }, { probe: "squeezed", squeeze: -0.5 }, { coupling: "push", phase: 0.3 }, { coupling: "across" }]) {
    const run = new Run(demo, { ...TEN, applies: "next", flight: "instant", panel: "widths" }, { seed: 5 });
    run.act("send");
    run.act("send");
    const read = () => JSON.stringify(run.frame.record.slice(0, 2).map(({ reading, z, noise, guess, correlation, is }) => [reading, z, noise, guess, correlation, is])); // the rest is told of what is read now
    const was = read();
    assert.equal(run.frame.ahead, false);
    run.set(change);
    const { ahead, next, density, chances: at, last } = run.frame;
    assert.equal(ahead, true);
    assert.equal(last, null, "nothing is read yet");
    assert.equal(run.frame.record.length, 2);
    assert.equal(read(), was);
    const [p, P] = [[...density], [...at[0]]];
    run.act("send");
    const { here } = run.frame;
    near(apart(p, [...run.frame.density]), 0, 1e-12, "p(q)");
    near(apart(P, [...run.frame.chances[0]]), 0, 1e-12, "P(Jz)");
    for (const name of ["correlation", "width", "noise", "error"]) near(here[name], next[name], 1e-9 * max(1, abs(here[name])), `${name} ${JSON.stringify(change)}`);
    assert.equal(read(), was);
  }
  // and turned back, what is shown is the last reading again
  const run = new Run(demo, { ...TEN, applies: "next", flight: "instant" }, { seed: 5 });
  run.act("send");
  const { last } = run.frame;
  run.set({ phase: 0.5 });
  run.set({ phase: TEN.phase });
  assert.equal(run.frame.ahead, false);
  assert.deepEqual(run.frame.last, last);
});

test("the error of an estimate, its width and its correlation belong together, and the error is the light's for a straight line", () => {
  for (const [more, straight] of [[{ phase: 0.02 }, true], [{ coupling: "push", phase: 0.4 }, true], [{ phase: 0.6 }, false], [{ phase: 0.3, angle: 60 }, false]]) {
    const run = new Pulses(given({ ...more, count: 20, sending: "train" }), { random: randomFrom(3) });
    run.seek(6);
    for (const { before, width, correlation, error, noise, line } of run.frame().record) {
      near(error ** 2, before.spread ** 2 + width ** 2 - 2 * Math.sign(line.slope) * correlation * before.spread * width, 1e-8 * width ** 2, JSON.stringify(more));
      if (straight) near(error / noise, 1, 5e-3);
    }
    if (more.phase === 0.6) assert.ok(run.frame().record[0].error > 1.5 * run.frame().record[0].noise, "a fold makes it larger");
  }
});

test("what a pulse tells is what the doubt about the split falls by on average, for any light, and never more than its limit", () => {
  for (const more of [{}, { phase: 0.9, angle: 20 }, { probe: "fock", photons: 2, coupling: "push", phase: 0.4 }, { probe: "cat", amplitude: 1.5, phase: 0.7 }, { probe: "squeezed", phase: 0.05 }]) {
    const p = given({ ...more, count: 12 });
    const P = chances(prepared(p));
    const bits = new Telling(lightOf(p)).bits(P, { phase: p.phase, angle: (p.angle * PI) / 180, push: p.coupling === "push" });
    const pulse = new Meter(p).send(atoms(p));
    const step = pulse.meter.step;
    let left = 0; // the doubt that is left, over all readings
    for (let i = 0; i < pulse.density.length; i++) if (pulse.density[i] > 1e-12) left += pulse.density[i] * step * missing(chances(pulse.after(i)));
    near(bits, missing(P) - left, 4e-4, JSON.stringify(more));
    if (p.probe === "coherent") assert.ok(bits < ceiling(p.amplitude));
  }
  // Gaussian shapes: ½ log₂(1 + V/σ²)
  const p = given({ count: 100, amplitude: 3, phase: 0.01 });
  near(new Telling(lightOf(p)).bits(chances(prepared(p)), { phase: 0.01, angle: PI / 2 }), 0.5 * Math.log2(1 + 25 * 4 * 9 * 1e-4), 1e-3);
});

test("a pulse tells nothing about atoms of which everything is known, and next to nothing where nearly everything is", () => {
  const lights = [{}, { probe: "cat", amplitude: 1.5 }, { probe: "fock", photons: 2 }, { probe: "squeezed" }].map((more) => new Telling(lightOf(given({ amplitude: 3, ...more }))));
  const P = new Float64Array(101);
  for (const of of lights) for (const push of [false, true]) {
    for (const m of [0, 37, 50]) {
      P.fill(0)[m] = 1;
      for (const phase of [0.004, 0.05, 0.051, 0.7]) assert.ok(of.bits(P, { phase, angle: 1.3, push }) < 1e-12);
      assert.equal(of.best(P, { top: 1.6, push }), null);
    }
    P[50] = 1 - 1e-4; // and one neighbour that is not quite out: never more than what is missing
    P[51] = 1e-4;
    for (const phase of [0.004, 0.051, 0.7]) assert.ok(of.bits(P, { phase, angle: 1.3, push }) <= missing(P));
  }
  // Against the sum over two Gaussians, on a grid of its own
  const e = 1e-3;
  P.fill(0)[37] = 1 - e;
  P[38] = e;
  const bell = (x) => exp(-(x ** 2)) / sqrt(PI);
  for (const push of [false, true]) for (const phase of [0.05, 0.4]) {
    const [a, b] = [13, 12].map((m) => (push ? phase * m : 3 * Math.SQRT2 * sin(phase * m))); // a push moves any light by φ for each atom
    let sum = 0;
    for (let x = min(a, b) - 8; x < max(a, b) + 8; x += 0.004) {
      const [f, g] = [bell(x - a), bell(x - b)];
      const q = (1 - e) * f + e * g;
      sum += 0.004 * ((1 - e) * f * Math.log2(f / q) + e * g * Math.log2(g / q));
    }
    const bits = lights[0].bits(P, { phase, angle: PI / 2, push });
    assert.ok(abs(bits / sum - 1) < 0.02, `${push} ${phase}: ${bits}, wanted ${sum}`);
  }
});

test("what the next pulse tells is about the atoms as it finds them, after they have moved", () => {
  // Ten atoms, all on the left at first: a reading tells nothing, and tunnelling then leaves them in doubt
  const run = new Pulses(given({ ...TEN, preparation: "number", left: 10, motion: "on", tunnel: 1.55 }), { random: randomFrom(3) });
  run.seek(1);
  const { next, chances: [, after] } = run.frame();
  const of = new Telling(lightOf(run.p));
  assert.ok(of.bits(after, next) < 1e-9);
  assert.ok(next.bits > 0.4);
  near(of.bits(next.law, next), next.bits, 2e-3);
});

test("a picture in Dicke states goes over the splits that are filled, whichever spin is read", () => {
  for (const count of [9, 10, 100]) for (const coupling of ["phase", "across"]) for (const preparation of ["spin", "noon", "number"]) {
    const run = new Pulses(given({ count, coupling, preparation, left: 4, phase: 0.05 }), { random: randomFrom(5) });
    run.seek(2);
    const f = run.frame();
    const [low, high] = splits(f);
    f.dicke.forEach(({ n, re }) => {
      let seen = 0;
      for (let k = 0; k < n; k++) if ((n - 1) / 2 - k > low && (n - 1) / 2 - k < high) seen += re[k * (n + 1)];
      assert.ok(seen > 0.999, `${count} ${coupling} ${preparation}: ${seen} in ${low} to ${high}`);
    });
  }
});

test("picked pulses tell nearly the most each time, and get to one split where equal ones do not", () => {
  const spreads = { best: [], hand: [] };
  for (const tune of ["best", "hand"]) for (let seed = 1; seed <= 8; seed++) {
    const run = new Pulses(given({ count: 100, amplitude: 3, preparation: "mixed", phase: 0.031, tune, sending: "train" }), { random: randomFrom(seed) });
    run.seek(8);
    const { record } = run.frame();
    spreads[tune].push(record.at(-1).spread);
    if (tune === "hand") continue;
    const of = new Telling(lightOf(run.p));
    record.slice(0, 3).forEach((r, i) => {
      const P = run.chancesAt(i);
      const [here, most] = [of.bits(P, { phase: r.phase, angle: r.angle }), of.best(P, { top: 1.6 }).bits];
      assert.ok(here >= 0.97 * most, "what was sent is what is picked");
      let more = 0; // of a search that shares nothing with the one of the lab but the sum
      for (let a = 0; a < 40; a++) for (let b = 0; b < 12; b++) more = max(more, of.bits(P, { phase: 0.004 * 400 ** (a / 39), angle: (b * PI) / 12 }));
      assert.ok(here >= (ENOUGH - 0.03) * more, `${here} of ${more}`);
    });
  }
  assert.ok(max(...spreads.best) < 0.1, `${spreads.best}`);
  assert.ok(Math.min(...spreads.hand) > 1.5, `${spreads.hand}`);
});

test("Optimise gives the next pulse what the lab would pick by itself, and leaves what has been sent as it was", () => {
  const cases = [{}, { tilt: 50 }, { preparation: "mixed", phase: 0.03 }, { preparation: "cat", tilt: 40 }, { coupling: "across", azimuth: 90 }, { coupling: "push", phase: 0.02 }, { probe: "squeezed", squeeze: -0.7 }, { probe: "cat", amplitude: 2 }, { motion: "on", tunnel: 0.4 }];
  for (const more of cases) for (const applies of ["replay", "next"]) for (const sent of [0, 2]) {
    const name = `${JSON.stringify(more)} ${applies} ${sent}`;
    const start = { ...TEN, count: 30, amplitude: 3, flight: "instant", ...more, applies };
    const [run, by] = [start, { ...start, applies: "next" }].map((p) => new Run(demo, p, { seed: 7 }));
    for (let i = 0; i < sent; i++) for (const one of [run, by]) one.act("send");
    const read = ({ frame }) => JSON.stringify(frame.record.slice(0, sent).map((r) => [r.reading, r.phase, r.angle, r.mean, r.spread]));
    const was = read(run);
    assert.equal(unpicked(run.frame, run.params), null, name);
    const { settings, bits } = optimised(run.frame, run.params);
    run.set(settings);
    assert.equal(run.frame.record.length, sent, `${name}: nothing is sent`);
    assert.equal(read(run), was, name);
    near(run.frame.next.bits, bits, 3e-3, name);
    run.act("send");
    by.set({ tune: "best" });
    by.act("send");
    const [a, b] = [run, by].map(({ frame }) => frame.record[sent]);
    assert.equal(read(run), was, `${name}, once it has been sent`);
    assert.ok(!(abs(a.guess - b.guess) > 0.3 * b.noise), `${name}: ${a.guess} ± ${a.noise}, ${b.guess} ± ${b.noise}`); // about 0 or about the mean, where the two hardly differ
    for (const it of ["phase", "angle", "reading", "spread"]) assert.ok(Object.is(a[it], b[it]) || abs(a[it] - b[it]) < 1e-9, `${name}: ${it}`);
    const again = { ...run.params, applies: "next" };
    assert.deepEqual([again.phase, again.angle], [settings.phase, settings.angle], "and the sliders stay there");
  }
});

test("a pulse on its way is waited for: what is picked then is for the atoms as it will leave them", () => {
  const [on, at] = [0.2, 1].map((t) => {
    const run = new Run(demo, { ...TEN, count: 50, sending: "train", train: 5 }, { seed: 9 });
    run.seek(t + 1);
    return run;
  });
  assert.equal(on.frame.read, false);
  assert.deepEqual([...on.frame.finds], [...at.frame.finds]);
  assert.deepEqual(optimised(on.frame, on.params), optimised(at.frame, at.params));
  on.seek(5);
  assert.match(unpicked(on.frame, on.params), /all of its pulses/);
});

test("in a run of pulses that are read at once too, what is picked is for the pulse that gets it", () => {
  for (const flight of ["instant", "shown"]) for (const t of [1, 1.2, 1.5, 1.9, 2]) {
    const start = { ...TEN, count: 30, amplitude: 3, sending: "train", train: 8, flight, applies: "next" };
    const [run, by] = [0, 1].map(() => new Run(demo, start, { seed: 7 }));
    for (const one of [run, by]) one.seek(t);
    const sent = flight === "instant" ? Math.floor(t) : Math.ceil(t);
    const { settings } = optimised(run.frame, run.params);
    run.set(settings);
    by.set({ tune: "best" });
    for (const one of [run, by]) one.seek(sent + 1);
    const [a, b] = [run, by].map(({ frame }) => frame.record);
    assert.equal(a[sent - 1].phase, TEN.phase, `${flight} ${t}: what was there stays`);
    assert.equal(a[sent].phase, settings.phase, `${flight} ${t}: the next pulse gets it`);
    assert.deepEqual([a[sent].phase, a[sent].angle], [b[sent].phase, b[sent].angle], `${flight} ${t}`);
  }
});

test("the bits that are said are those of the strength and the angle that are set", () => {
  const P = new Float64Array(31);
  P[0] = P[2] = 0.5;
  for (const more of [{ coupling: "push", probe: "cat", sign: "odd", amplitude: 6 }, { coupling: "push", probe: "cat", amplitude: 6 }, { coupling: "push" }, {}, { probe: "cat", amplitude: 5 }, { probe: "squeezed", squeeze: -1 }]) {
    const p = given({ count: 30, ...more });
    const of = new Telling(lightOf(p));
    for (const law of [P, chances(prepared(p))]) {
      const { phase, angle, bits } = pickFor(of, law, p);
      near(of.bits(law, { phase, angle: (angle * PI) / 180, push: p.coupling === "push" }), bits, 1e-12, JSON.stringify(more));
    }
  }
});

test("where there is nothing to pick the button says why", () => {
  for (const [more, words] of [[{ coupling: "swap" }, /exchange/], [{ detector: "count" }, /quadrature/], [{ coupling: "push", detector: "count" }, /quadrature/], [{ tune: "best" }, /already picks/], [{ preparation: "number", left: 4 }, /one split/]]) {
    const run = new Run(demo, { ...TEN, ...more }, { seed: 1 });
    assert.match(unpicked(run.frame, run.params), words);
  }
  for (const more of [{ probe: "fock", photons: 3 }, { amplitude: 0 }]) { // light with no phase to turn
    const run = new Run(demo, { ...TEN, ...more }, { seed: 1 });
    assert.equal(optimise({ shown: run, set: () => assert.fail("nothing to set") }), "No pulse of this light tells anything about the atoms, whatever its strength and its angle.");
  }
});

test("what is picked tells nearly the most of all strengths and angles, by a sum that shares nothing with the lab's", () => {
  const Q = Array.from({ length: 561 }, (_, i) => (i - 280) * 0.05);
  const entropy = (p) => p.reduce((sum, v) => (v > 1e-300 ? sum - 0.05 * v * Math.log2(v) : sum), 0);
  /** The bits of coherent light, whose readings are Gaussians of variance ½ about √2 α cos(φm − ϑ). */
  const bits = (P, alpha, phase, angle) => {
    const j = (P.length - 1) / 2;
    const all = Q.map(() => 0);
    P.forEach((w, i) => {
      if (w < 1e-9) return;
      const mid = Math.SQRT2 * alpha * cos(phase * (j - i) - angle);
      Q.forEach((q, k) => (all[k] += (w * exp(-((q - mid) ** 2))) / sqrt(PI)));
    });
    return entropy(all) - 0.5 * Math.log2(PI * Math.E);
  };
  const bell = (count, mid, wide) => {
    const P = Array.from({ length: count + 1 }, (_, i) => exp(-((count / 2 - i - mid) ** 2) / (2 * wide ** 2)));
    const all = P.reduce((a, b) => a + b);
    return P.map((v) => v / all);
  };
  const two = (a, b) => a.map((v, i) => 0.6 * v + 0.4 * b[i]);
  for (const [P, alpha] of [[bell(100, 0, 5), 3], [bell(100, 31, 3.8), 3], [bell(60, -8, 1), 2], [bell(60, 0, 40), 2], [two(bell(60, 12, 2), bell(60, -15, 1)), 3]]) {
    const p = given({ count: P.length - 1, amplitude: alpha });
    const picked = pickFor(new Telling(lightOf(p)), P, p);
    near(picked.bits, bits(P, alpha, picked.phase, (picked.angle * PI) / 180), 2e-3, "the bits");
    let most = 0;
    for (let a = 0; a < 30; a++) for (let b = 0; b < 12; b++) most = max(most, bits(P, alpha, 0.005 * 320 ** (a / 29), (b * PI) / 12));
    assert.ok(picked.bits > 0.83 * most, `${picked.bits} of ${most}`);
  }
  // For one Gaussian crowd it is also the pulse whose readings go with Jz the closest: r² = 4α²u e^(−u)/(1 + 2α²(1 − e^(−2u))), u = (φ ΔJz)²
  for (const alpha of [1, 2, 3, 6]) {
    const P = bell(100, 0, 5);
    const r2 = (phase) => ((u) => (4 * alpha ** 2 * u * exp(-u)) / (1 + 2 * alpha ** 2 * (1 - exp(-2 * u))))((5 * phase) ** 2);
    const top = max(...Array.from({ length: 400 }, (_, i) => r2(0.001 * (i + 1))));
    const p = given({ count: 100, amplitude: alpha });
    const { phase, angle } = pickFor(new Telling(lightOf(p)), P, p);
    assert.equal(angle, 90);
    assert.ok(r2(phase) > 0.99 * top, `α = ${alpha}: ${r2(phase)} of ${top}`);
  }
});

test("the strongest push is picked, but for light with fringes that it would only move by one of them", () => {
  const P = new Float64Array(101);
  P[50] = P[52] = 0.5;
  for (const more of [{}, { probe: "squeezed", squeeze: -1 }, { probe: "cat", amplitude: 6 }, { probe: "fock", photons: 20 }]) {
    const p = given({ count: 100, coupling: "push", ...more });
    const of = new Telling(lightOf(p));
    const { phase, angle, bits } = pickFor(of, P, p);
    assert.equal(angle, 90);
    assert.equal(phase === strongest(p), !["cat", "fock"].includes(p.probe), JSON.stringify(more));
    for (let i = 1; i <= 50; i++) for (const ϑ of [60, 90, 120]) assert.ok(of.bits(P, { phase: (strongest(p) * i) / 50, angle: (ϑ * PI) / 180, push: true }) < 1.02 * bits, JSON.stringify(more));
  }
});

test("a detector that has been turned to follow the atoms has its straight line there, and one at 90° at m = 0", () => {
  const start = { ...TEN, count: 100, amplitude: 3, tilt: 50, flight: "instant" };
  const estimate = (more) => {
    const run = new Run(demo, { ...start, ...more }, { seed: 4 });
    run.act("send");
    return run.frame.here;
  };
  assert.equal(estimate({ phase: 0.05 }).about, 0);
  const { about, guess, mean, noise } = estimate({ phase: 0.16, angle: 25 });
  near(about, 50 * cos((50 * PI) / 180), 1e-6);
  assert.ok(abs(guess - mean) < 4 * noise, `${guess} against ${mean}`);
  // Strong pulses go round many times. The estimate has to stay on the branch that the atoms are on, picked by the lab or by the button
  for (const by of ["lab", "button"]) for (let seed = 1; seed <= 6; seed++) {
    const run = new Run(demo, { ...start, applies: "next", tune: by === "lab" ? "best" : "hand" }, { seed });
    for (let i = 0; i < 5; i++) {
      if (by === "button" && !unpicked(run.frame, run.params)) run.set(optimised(run.frame, run.params).settings);
      run.act("send");
      const { here } = run.frame;
      assert.ok(abs(here.guess - here.before.mean) < 5 * max(here.width, here.noise), `${by} ${seed}, pulse ${i + 1}: ${here.guess} ± ${here.noise}, atoms at ${here.before.mean}`);
    }
  }
});

test("a pure state is written as a sum of Dicke states, with its phases, and a mixture is not", () => {
  const of = (more) => ket(matrixOf(prepared(given(more))));
  assert.equal(of({ preparation: "number", count: 100, left: 77 }), "1.00 |27⟩");
  assert.equal(of({ preparation: "noon", count: 100 }), "0.71 |50⟩ + 0.71 |−50⟩");
  assert.match(of({ preparation: "noon", count: 3, relative: 90 }), /^0\.71 \|1\.5⟩ \+ 0\.71 e\^\(90°i\) \|−1\.5⟩$/);
  assert.match(of({}), /\+ …$/);
  assert.equal(of({ preparation: "mixed" }), null);
});
