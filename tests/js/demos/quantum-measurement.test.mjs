// The measurement lab: pulses against closed forms and against each other, the current against the stochastic master equation, and the lab itself. What dense matrices say
// of whole pulses is in tests/symbolic/measurement.py.
//
//     node tests/js/demos/quantum-measurement.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import demo, { observed } from "../../../demos/quantum-measurement.js";
import { settle } from "../../../demos/kit/define.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { Meter, atoms, chances, lightOf, matrixFromX, matrixOf, momentsOf, pointing, purity, strongest, toX } from "../../../demos/parts/meter.js";
import { Current, Pulses, scales } from "../../../demos/parts/meter-run.js";
import { ticks } from "../../../demos/parts/meter-axes.js";
import { SpinMap, spinState } from "../../../demos/parts/phase-space.js";
import { ballOf } from "../../../demos/parts/spin-wigner.js";

const { PI, abs, cos, exp, max, sin, sqrt } = Math;
const near = (a, b, by, words = "") => assert.ok(abs(a - b) <= by, `${words} got ${a}, wanted ${b} to ${by}`);
const apart = (a, b) => a.reduce((most, v, i) => max(most, abs(v - b[i])), 0);
const START = settle(demo, {});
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
  const run = new Run(demo, { sending: "single" }, { seed: 4 });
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
  const cut = new Run(demo, { runMode: "continuous", pulses: 300 }, { seed: 4 });
  const whole = new Run(demo, { runMode: "continuous", pulses: 300 }, { seed: 4 });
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
    const run = new Run(demo, { ...preset, sending: "train" }, { seed: 2 });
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
  assert.ok(table.every((row) => row.length === 8));
  near(Number(table[g.k][3]), g.lines.exact[g.k - 1], 1e-8);
});
