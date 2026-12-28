import test from "node:test";
import assert from "node:assert/strict";
import { run } from "../../../demos/index.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { matrix } from "../../../js/qmkit.js";
import { SpinMap, PlaneMap, oscillator, meanOver, spinState } from "../../../demos/parts/phase-space.js";
import { atoms, condition, DY, EDGE, DT, filter, increment, instrument, light, mean, pick, pure } from "../../../demos/parts/probes.js";
import { diagnostic } from "../../../demos/quantum-measurement.js";

const near = (a, b, tol = 1e-10) => assert.ok(Math.abs(a - b) < tol, `${a} vs ${b} (tol ${tol})`);
const sum = (a) => a.reduce((s, x) => s + x, 0);
const state = spinState.coherent(4, 1.2, 0.4);
const y = (i) => (i - EDGE / DY) * DY;
const laser = (a = 1.5, n = 32) => light({ probe: "coherent", levels: n, amplitude: a }).pulse;
function valid(r) {
  const n = r.n;
  near(sum(r.re.filter((_, i) => i % (n + 1) === 0)), 1);
  for (let i = 0; i < n; i++)
    for (let j = 0; j < n; j++) {
      near(r.re[i * n + j], r.re[j * n + i]);
      near(r.im[i * n + j], -r.im[j * n + i]);
    }
  assert.ok(Math.min(...matrix.eigh(r).values) > -1e-9);
}
test("Born density, signs and optical marginal for an all-left sample", () => {
  const m = instrument(laser(), 4, 0.45);
  const left = atoms({ count: 4, preparation: "number", left: 4 });
  const p = m.distribution(left),
    mu = Math.SQRT2 * 1.5 * Math.sin(0.9);
  near(sum(p) * DY, 1);
  near(sum(p.map((v, i) => v * y(i))) * DY, mu);
  const plane = new PlaneMap({ reach: 6, points: 121 });
  const W = plane.wigner(m.reduce(left).optical);
  near((sum(W) * 0.01) / Math.PI, 1, 2e-5);
  for (let i = 0; i <= 120; i++) {
    const v = p[120 + 2 * i];
    near(v, Math.exp(-((i / 10 - 6 - mu) ** 2)) / Math.sqrt(Math.PI), 1e-9);
    near((sum(W.filter((_, q) => q % 121 === i)) * 0.1) / Math.PI, v, 1e-5);
  }
});
test("spin kernel has unit integral in spin measure and the right pole", () => {
  const sphere = new SpinMap(1);
  const w = sphere.of(pure(spinState.dicke(1, 0)));
  near(w[0], (1 + Math.sqrt(3)) / 2, 1e-6);
  near(w.at(-1), (1 - Math.sqrt(3)) / 2, 1e-6);
  const map = new SpinMap(4).of(instrument(laser(), 4, 0.5).reduce(state).atom);
  near(meanOver(map, (x) => x) * 5, 1, 1e-6);
});
test("all preparations give positive reductions and the conditional ensemble gives the partial trace", () => {
  for (const probe of ["coherent", "fock", "cat", "squeezed"]) {
    const { pulse } = light({ levels: 24, probe, amplitude: 1.6, photons: 1, squeeze: 0.9 });
    const meter = instrument(pulse, 4, 0.61);
    const { atom, optical } = meter.reduce(state);
    valid(atom);
    valid(optical);
    const p = meter.distribution(state);
    near(sum(p) * DY, 1);
    const avg = { re: new Float64Array(25), im: new Float64Array(25) };
    p.forEach((v, k) => {
      if (v < 1e-17) return;
      const r = pure(condition(state, meter.grid[k]));
      if (k % 30 === 0) valid(r);
      for (const part of ["re", "im"]) r[part].forEach((x, i) => (avg[part][i] += v * DY * x));
    });
    for (const part of ["re", "im"]) atom[part].forEach((x, i) => near(x, avg[part][i]));
    for (let i = 0; i < 25; i += 6) near(atom.re[i], pure(state).re[i]);
  }
});
test("zero coupling, one photon, phase wrapping and optical convergence", () => {
  const initial = pure(state);
  for (const phi of [0, 0.4, 1.6]) {
    const m = instrument(oscillator.fock(12, 1), 4, phi);
    const r = pure(condition(state, m.kraus(0.4)));
    m.distribution(state).forEach((v, i) => near(v, (2 * y(i) ** 2 * Math.exp(-(y(i) ** 2))) / Math.sqrt(Math.PI)));
    near(r.im[1], initial.re[1] * Math.sin(phi) + initial.im[1] * Math.cos(phi));
  }
  const strong = instrument(laser(), 4, Math.PI / 2);
  const a = strong.distribution(spinState.dicke(4, 0)),
    b = strong.distribution(spinState.dicke(4, 4));
  a.forEach((v, i) => near(v, b[i]));
  assert.match(diagnostic({ phase: 1, count: 4, probe: "coherent" }), /Ambiguous/);
  const error = (n) => {
    const p = instrument(laser(2.5, n), 4, 0).distribution(state);
    return sum(p.map((v, i) => Math.abs(v - Math.exp(-(y(i) ** 2)) / Math.sqrt(Math.PI)))) * DY;
  };
  assert.ok(error(12) > 0.01 && error(32) < 1e-6 && error(48) < 1e-11);
  assert.ok(light({ probe: "squeezed", levels: 12, squeeze: 1.2 }).tail > 0.02);
});
test("compensated coherent pulse tends to the Gaussian filter, including the conditional ensemble", () => {
  const alpha = 1.5,
    k = 0.8;
  function errors(dt) {
    const phi = Math.sqrt(k * dt) / alpha;
    const m = instrument(laser(alpha), 4, phi),
      p = m.distribution(state);
    const r = pure(state);
    let mass = 0,
      conditional = 0,
      coherence = 0;
    p.forEach((v, i) => {
      if (v < 1e-15) return;
      const dy = Math.sqrt(2 * dt) * y(i);
      const exact = pure(condition(state, m.grid[i]));
      const weak = filter(r, k, 1, dy, dt);
      const predicted = sum(
        state.re.map((x, j) => ((x * x + state.im[j] ** 2) * Math.exp(-((y(i) - Math.sqrt(2 * k * dt) * (2 - j)) ** 2))) / Math.sqrt(Math.PI)),
      );
      mass += Math.abs(v - predicted) * DY;
      coherence += weak.re[1] * predicted * DY;
      for (let q = 0; q < 25; q++) {
        const angle = alpha ** 2 * phi * ((q % 5) - Math.floor(q / 5));
        const x = exact.re[q] * Math.cos(angle) + exact.im[q] * Math.sin(angle);
        const z = exact.im[q] * Math.cos(angle) - exact.re[q] * Math.sin(angle);
        conditional += v * DY * Math.hypot(x - weak.re[q], z - weak.im[q]);
      }
    });
    near(coherence, r.re[1] * Math.exp((-k * dt) / 2));
    return [mass, conditional];
  }
  const coarse = errors(0.1),
    fine = errors(0.001);
  assert.ok(fine[0] < 1e-5 && fine[1] < 0.004);
  coarse.forEach((v, i) => assert.ok(v > 50 * fine[i]));
});
test("seeded current and samples, inefficient monitoring, dephasing and collapse", () => {
  const random = randomFrom(124),
    r = pure(state);
  const p = instrument(laser(), 4, 0).distribution(state);
  let bins = 0,
    current = 0,
    square = 0;
  for (let i = 0; i < 20000; i++) {
    bins += Math.abs(y(pick(p, random))) <= 0.5;
    const d = increment(r, 1, 0.6, random);
    current += d;
    square += d * d;
  }
  near(bins / 20000, sum(p.slice(230, 251)) * DY, 0.012);
  near(current / 20000, 2 * Math.sqrt(0.6) * mean(r) * DT, 0.004);
  near(square / 20000, DT + 4 * 0.6 * DT ** 2 * (1 + 3 * Math.cos(1.2) ** 2), 0.001);
  const unseen = filter(r, 1, 0, 0.3);
  near(unseen.re[2], r.re[2] * Math.exp(-2 * DT));
  near(mean(unseen), mean(r));
  let reached = r;
  for (let i = 0; i < 500; i++) {
    reached = filter(reached, 2, 0.6, increment(reached, 2, 0.6, random));
    if (i % 50 === 0) valid(reached);
  }
  assert.ok(Math.max(...reached.re) > 0.99);
});
test("changing views preserves outcomes and rewinding replays the same draws", () => {
  for (const runMode of ["single", "train", "continuous"]) {
    const r = run("quantum-measurement", { runMode }, { seed: 42 });
    const play = () => {
      if (runMode === "single") for (let i = 0; i < 4; i++) r.act("sample");
      else r.advance(4);
    };
    play();
    const before = r.frame.record;
    assert.equal(before.length, 4);
    r.set({ view: "before" });
    assert.deepEqual(r.frame.record, before);
    r.act("replay");
    play();
    assert.deepEqual(r.frame.record, before);
  }
});

test("analytic coherent overlap, NOON contrast and strong single-shot localisation", () => {
  const noon = atoms({ count: 4, preparation: "noon" });
  const alpha = 2;
  for (const phase of [0, 0.17, Math.PI / 4]) {
    const meter = instrument(laser(alpha, 48), 4, phase);
    const { atom } = meter.reduce(noon);
    const contrast = 0.5 * Math.exp(alpha ** 2 * (Math.cos(4 * phase) - 1));
    const angle = alpha ** 2 * Math.sin(4 * phase);
    near(atom.re[4], contrast * Math.cos(angle));
    near(atom.im[4], contrast * Math.sin(angle));
    near(mean(atom), 0);
    const detected = pure(condition(noon, meter.kraus(Math.SQRT2 * alpha)));
    if (!phase) near(detected.re[4], 0.5);
    if (phase === Math.PI / 4) near(mean(detected), 2, 1e-9);
  }
  const cat = atoms({ count: 4, preparation: "cat", tilt: 0 });
  assert.deepEqual(
    Array.from(cat.re, (x) => +x.toFixed(12)),
    Array.from(noon.re, (x) => +x.toFixed(12)),
  );
});

test("a commuting filter composes over intervals and the clock does not change the random stream", () => {
  const a = filter(filter(pure(state), 0.4, 0.65, 0.13), 0.4, 0.65, -0.04);
  const b = filter(pure(state), 0.4, 0.65, 0.09, 2 * DT);
  for (const part of ["re", "im"]) a[part].forEach((x, i) => near(x, b[part][i]));
  for (const runMode of ["train", "continuous"]) {
    const start = () => run("quantum-measurement", { runMode, count: 3, preparation: "cat", tilt: 35 }, { seed: 132 });
    const whole = start(),
      pieces = start();
    whole.advance(7);
    for (let i = 0; i < 70; i++) pieces.advance(0.1);
    assert.deepEqual(pieces.frame.record, whole.frame.record);
    assert.deepEqual(pieces.readings, whole.readings);
  }
});
