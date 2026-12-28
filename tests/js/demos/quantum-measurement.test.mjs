import test from "node:test";
import assert from "node:assert/strict";
import { run, mount, panel, still } from "../../../demos/index.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { matrix } from "../../../js/qmkit.js";
import { SpinMap, PlaneMap, oscillator, meanOver, spinState } from "../../../demos/parts/phase-space.js";
import { atoms, condition, DY, EDGE, DT, filter, increment, instrument, light, mean, pick, pure } from "../../../demos/parts/probes.js";
import { $, parse, run as pass, settle } from "../page.mjs";
import { times, extent } from "../../../demos/parts/probe-axes.js";
import { diagnostic, recordCSV } from "../../../demos/quantum-measurement.js";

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
    const v = p[(EDGE - 6) / DY + 2 * i];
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
  near(bins / 20000, sum(p.slice((EDGE - 0.5) / DY, (EDGE + 0.5) / DY + 1)) * DY, 0.012);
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

test("the continuous comparison slider preserves the state, record and future draws through the panel", async () => {
  parse('<body><div id="stage"></div><div id="settings"></div></body>');
  const name = "quantum-measurement";
  const params = { runMode: "continuous", kappa: 0.9, efficiency: 0.6 };
  const seed = 137;
  const view = mount($("stage"), name, { params, seed, buttons: true });
  panel(view, $("settings"));
  settle([$("stage")]);
  await pass(6);
  view.pause();
  await view.seek(23);
  view.play(); // Release the pinned time, so a restart cannot quietly seek back to it.
  const baseline = run(name, params, { seed });
  baseline.advance(23);
  const change = async (param, value) => {
    const input = $("settings").querySelector(`[data-param="${param}"]`);
    input.value = String(value);
    input.fire("input");
    await view.settled();
  };
  const before = view.readings.noonDistance;
  await change("amplitude", 0.4);
  assert.equal(view.params.amplitude, 0.4);
  assert.notEqual(view.readings.noonDistance, before);
  assert.equal(view.t, 23);
  assert.deepEqual(view.shown.frame, baseline.frame);
  await view.seek(39);
  view.play();
  baseline.advance(16);
  assert.deepEqual(view.shown.frame, baseline.frame);
  await change("kappa", 0.45);
  assert.equal(view.t, 0);
  assert.equal(view.readings.observations, 0);
  view.destroy();
  const pulse = run(name, { runMode: "train" }, { seed });
  pulse.advance(4);
  pulse.set({ amplitude: 0.4 });
  assert.equal(pulse.frame.record.length, 0);
});

test("small pole calibration error can coexist with a larger NOON state difference", () => {
  const params = { runMode: "continuous", preparation: "noon", count: 12, amplitude: 1.5, kappa: 0.9, efficiency: 1 };
  const r = run("quantum-measurement", params);
  const phi = Math.sqrt(params.kappa * DT) / params.amplitude;
  near(1 - Math.sin(6 * phi) / (6 * phi), 0.04731352075);
  const initial = atoms(params);
  const { atom } = instrument(laser(1.5, 48), 12, phi).reduce(initial);
  const angle = 12 * phi * 1.5 ** 2;
  const x = atom.re[12] * Math.cos(angle) + atom.im[12] * Math.sin(angle);
  const y = atom.im[12] * Math.cos(angle) - atom.re[12] * Math.sin(angle);
  const weak = filter(pure(initial), 0.9, 0, 0);
  near(x, 0.13967741369);
  near(y, -0.06536274004);
  near(weak.re[12], 0.13681205169);
  near(r.readings.noonDistance, Math.hypot(x - weak.re[12], y));
  near(r.readings.noonDistance, 0.06542551555);
  r.set({ efficiency: 0 });
  near(r.readings.noonDistance, 0.06542551555);
  r.set({ kappa: 0 });
  near(r.readings.noonDistance, 0);
});
test("presets fix the probe amplitude and expose ambiguous pole decisions", () => {
  const r = run("quantum-measurement");
  r.set(r.demo.presets["Resolve two wells"]);
  near(r.readings.poleSuccess, 0.9999035, 2e-6);
  r.set(r.demo.presets["Fold the phase"]);
  near(r.readings.poleSuccess, 0.522018, 1e-5);
  r.set({ probe: "fock", photons: 1 });
  near(r.readings.poleSuccess, 0.5);
});

test("100 atoms and bright pulses resolve NOON fringes and retain the optical peak", () => {
  const lab = run("quantum-measurement", { count: 100, preparation: "noon", amplitude: 6, runMode: "train" }, { seed: 7 });
  const { count, amplitude, zoom, levels } = lab.params;
  assert.equal(count, 100);
  assert.equal(amplitude, 6);
  assert.ok(zoom >= Math.SQRT2 * amplitude + 2);
  assert.ok(levels <= 96 && lab.readings.tail < 1e-10);
  assert.ok(light({ probe: "cat", levels, amplitude }).tail < 1e-10);
  const { maps, density, input } = lab.frame;
  near(sum(density) * DY, 1);
  near(sum(input) * 0.01 / Math.PI, 1, 1e-5);
  // Across the equator W alternates at half-periods of π/100.
  const equator = 100 * 400;
  assert.ok(maps[0][equator] > 0.3);
  near(maps[0][equator + 2], -maps[0][equator], 1e-6);
  lab.advance(1);
  assert.ok(Number.isFinite(lab.readings.y));
  assert.ok(Math.abs(lab.readings.mean) <= 50 + 1e-10);
  const monitor = run("quantum-measurement", { count, amplitude, preparation: "number", left: 100, runMode: "continuous", kappa: 4 }, { seed: 8 });
  monitor.advance(10);
  near(monitor.readings.mean, 50);
});

test("displacement follows squeezing, including both vacuum and coherent limits", () => {
  const prepare = (amplitude, squeeze) => light({ probe: "squeezed", levels: 96, amplitude, squeeze });
  const alpha = 1.4;
  for (const r of [-0.55, 0, 0.55]) {
    const { pulse, photonsMean, tail } = prepare(alpha, r);
    near(tail, 0);
    near(photonsMean, alpha ** 2 + Math.sinh(r) ** 2);
    const vacuum = prepare(0, r).pulse;
    oscillator.squeezed(96, r).re.forEach((x, i) => near(vacuum.re[i], x));
    if (!r) laser(alpha, 96).re.forEach((x, i) => near(pulse.re[i], x));
    // Measure y directly, then rotate x into y with m=1.
    for (const phase of [0, Math.PI / 2]) {
      const law = instrument(pulse, 2, phase).distribution(spinState.dicke(2, 0));
      const centre = Math.SQRT2 * alpha * Math.sin(phase);
      near(sum(law) * DY, 1);
      near(sum(law.map((p, i) => p * y(i))) * DY, centre);
      near(sum(law.map((p, i) => p * (y(i) - centre) ** 2)) * DY, Math.exp(phase ? -2 * r : 2 * r) / 2);
    }
  }
  near(prepare(6, -1.2).tail, 0.01105641049, 1e-9);
});

test("mean shift removal cancels every Fock pulse and preserves the record in either frame", () => {
  for (const runMode of ["single", "train"]) {
    const runPulse = () => run("quantum-measurement", { runMode, probe: "fock", photons: 3, phase: 0.41 }, { seed: 71 });
    const lab = runPulse(), original = runPulse();
    const step = (r) => runMode === "single" ? r.act("sample") : r.advance(1);
    const initial = lab.frame.maps[0];
    assert.notDeepEqual(lab.frame.maps[1], initial);
    lab.set({ shift: "remove" });
    const unchanged = () => lab.frame.maps.forEach((map) => map.forEach((v, i) => near(v, initial[i], 1e-6)));
    unchanged();
    for (let k = 0; k < 3; k++) {
      step(lab);
      step(original);
      unchanged();
      lab.set({ shift: "keep" });
      assert.deepEqual(lab.frame, original.frame);
      lab.set({ shift: "remove" });
      unchanged();
      assert.deepEqual(lab.frame.record, original.frame.record);
    }
  }
});

test("squeezed light keeps its fluctuations after the mean light shift is removed", () => {
  const params = { probe: "squeezed", amplitude: 1.3, squeeze: 0.5, levels: 96, count: 2, phase: 0.42 };
  const lab = run("quantum-measurement", params, { seed: 4 });
  lab.act("sample");
  const raw = lab.frame;
  lab.set({ shift: "remove" });
  assert.deepEqual(lab.frame.output, raw.output);
  assert.deepEqual(lab.frame.density, raw.density);
  assert.deepEqual(lab.frame.record, raw.record);
  assert.ok(lab.frame.purity < 0.99);
  // Independent centred optical overlap for the coupled spin.
  const { pulse } = light(params);
  const shift = params.amplitude ** 2 + Math.sinh(params.squeeze) ** 2;
  const rho = pure(spinState.coherent(2, Math.PI / 2));
  for (let k = 0; k < 9; k++) {
    const angle = ((k % 3) - Math.floor(k / 3)) * params.phase;
    const element = rho.re[k];
    rho.re[k] = element * sum(pulse.re.map((v, n) => v * v * Math.cos((n - shift) * angle)));
    rho.im[k] = element * sum(pulse.re.map((v, n) => v * v * Math.sin((n - shift) * angle)));
  }
  new SpinMap(2).of(rho).forEach((v, i) => near(lab.frame.maps[1][i], v, 1e-6));
});

test("the pulse histogram pushes Born weights to the measured conditional mean", () => {
  for (const preparation of ["number", "noon", "spin", "cat"]) {
    const r = run("quantum-measurement", { preparation, count: 6, left: 5 }, { seed: 17 });
    for (let k = 0; k < 3; k++) {
      r.act("sample");
      const { estimates: { mass, marker, width }, means } = r.frame;
      near(sum(mass), 1);
      near(marker, means[2]);
      // Total expectation recovers the previous mean, within half a bin.
      near(sum(mass.map((v, i) => v * ((i + 0.5) * width - 3))), means[0], width / 2 + 1e-10);
      if (preparation === "number") near(Math.max(...mass), 1);
    }
  }
});

test("current smoothing, sample endpoints and the predictive distribution of the full-record fit", () => {
  const r = run("quantum-measurement", { runMode: "continuous", count: 4, preparation: "noon", kappa: 2, efficiency: 0.5 }, { seed: 34 });
  assert.equal(r.frame.estimates, null);
  assert.deepEqual(times(0, DT), []);
  assert.deepEqual(times(1, DT), [DT]);
  for (const n of [1, 2, 9, 10, 11, 51, 600]) {
    r.advance(n - r.frame.record.length);
    const { estimates: { points, marker, sigma }, record } = r.frame;
    const current = record.map((v) => v.current);
    near(record.at(-1).average, sum(current.slice(-10)) / Math.min(10, n));
    near(marker, sum(current) / (2 * n));
    near(sigma, 1 / (2 * Math.sqrt(n * DT)));
    const dx = points[1][0] - points[0][0];
    near(dx * sum(points.map(([, v]) => v)), 1, 0.0001);
    near(dx * sum(points.map(([x, v]) => x * x * v)), 4 + sigma ** 2, 0.003 * (4 + sigma ** 2));
    assert.equal(times(n, DT).at(-1), n * DT);
    assert.equal(times(n, DT)[0], DT);
    const [lo, hi] = extent(current, 1 / Math.sqrt(DT));
    assert.ok(current.every((v) => v > lo && v < hi));
  }
  r.set({ efficiency: 0 });
  r.advance(12);
  assert.equal(r.frame.estimates, null);
  assert.ok(Number.isFinite(r.frame.record.at(-1).average));
});

test("typeset pulse and continuous plots export at zero, one and many readings", () => {
  for (const runMode of ["train", "continuous"]) {
    for (const time of [0, 1, 14]) {
      const svg = still("quantum-measurement", { width: 390, height: 460, time, params: { runMode, view: "compare" } });
      assert.doesNotMatch(svg, /NaN|Infinity|undefined/);
      assert.ok(svg.includes("<path"));
    }
  }
});

test("observed CSV keeps manual outcomes and the full instantaneous and averaged record", () => {
  for (const runMode of ["single", "train", "continuous"]) {
    const r = run("quantum-measurement", { runMode, efficiency: 0 }, { seed: 17 });
    if (runMode === "single") for (let i = 0; i < 3; i++) r.act("sample");
    else r.advance(3);
    const rows = recordCSV(r.frame, runMode).trim().split("\r\n");
    assert.equal(rows.length, 4);
    r.frame.record.forEach((value, i) => {
      const row = rows[i + 1].split(",");
      assert.equal(Number(row[0]), i + 1);
      if (runMode === "continuous") {
        assert.deepEqual(row.slice(1, 5).map(Number), [(i + 1) * DT, value.current, value.average, value.mean]);
        assert.equal(row[5], "");
      } else near(Number(row[1]), value);
    });
    r.act("replay");
    assert.equal(recordCSV(r.frame, runMode).trim(), rows[0]);
  }
});
