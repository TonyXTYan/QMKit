// Build a laser, in pulses: against the equations step by step, against known limits, and against numbers in print.
//
//     node tests/js/demos/laser-pulses.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { Bench, advice, inUnits } from "../../../demos/laser.js";
import { run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import * as L from "../../../demos/parts/laser.js";
import { KERR, SECH, chirp, comb, giant, left, locked, silica, spectrum } from "../../../demos/parts/pulses.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const alike = (a, b, share, words) => near(a / b, 1, share, words);
const { demo } = run("laser");
const own = defaults(demo);
const set = (name, more = {}) => ({ ...own, ...demo.presets[name], ...more });
const [GATE, LOCK, COMB] = ["Q-switched Nd:YAG", "Yb:YAG with its modes in step", "Ti:sapphire frequency comb"];
const bench = (params, seconds = 5) => {
  const it = new Bench(params, { random: randomFrom(2) });
  for (let i = 0; i < seconds * 10; i++) it.advance(0.1);
  return it;
};

// --- held back and let go -----------------------------------------------------------------------------------------------------------------------
test("what a pulse leaves behind", () => {
  for (const g of [1.0001, 1.01, 1.4, 1.6, 3, 10, 50]) { const f = left(g); assert.ok(f > 0 && f < 1); near(g - f - Math.log(g / f), 0, 1e-9 * g, `${g}:`); }
});
test("a giant pulse is what small steps through its equations give", () => {
  for (const name of ["Nd:YAG between two mirrors", "Yb:YAG between two mirrors"]) {
    const it = L.laser(inUnits(set(name)));
    const { atom, light, steep } = it.life;
    const g = giant(it, 5000);
    let [x, s, t, top, energy] = [1 + (g.before - 1) / steep, 1e-9, 0, 0, 0];
    const dt = light / 400;
    const slope = (a, b) => { const gain = 1 + steep * (a - 1); return [(-gain * b) / atom, ((gain - 1) * b) / light]; };
    let [rise, fall] = [0, 0];
    const each = it.power / (it.over - 1);
    for (let i = 0; i < 4e5 && !(top > 0 && s < 1e-6 * top); i++) {
      const [a1, b1] = slope(x, s);
      const [a2, b2] = slope(x + (dt / 2) * a1, s + (dt / 2) * b1);
      const was = s;
      x += dt * a2;
      s += dt * b2;
      t += dt;
      top = Math.max(top, s);
      energy += s * dt;
      const half = g.peak / each / 2;
      if (was < half && s >= half) rise = t;
      if (was >= half && s < half) fall = t;
    }
    alike(g.peak, top * each, 0.01, `${name}, peak`);
    alike(g.energy, energy * each, 0.01, `${name}, energy`);
    alike(g.lasts, fall - rise, 0.02, `${name}, width`);
    near(g.after, 1 + steep * (x - 1), 0.01 * g.before, `${name}, gain left`);
    let drawn = 0;
    for (let i = 1; i < g.shape.length; i++) drawn += ((g.shape[i][0] - g.shape[i - 1][0]) * (g.shape[i][1] + g.shape[i - 1][1])) / 2;
    alike(drawn, g.energy, 0.05, "the curve that is drawn");
  }
});
test("Degnan's example: 6 ns from a gain 90 times the losses, and 9 MW", () => {
  // J. J. Degnan, IEEE J. Quantum Electron. 25, 214 (1989): loss 4 %, mirror 47 %, 2 ns for a round trip, 50 mJ. He gives energy over peak power as the width.
  const [z, loss, mirror, trip, energy] = [90, 0.04, 0.751, 2e-9, 0.05];
  const g = (z * loss) / (loss + mirror);
  const f = left(g);
  near(f / g, 1 / z, 3e-4, "with the best mirror 1/z of the gain is left");
  const width = ((trip / (loss + mirror)) * Math.log(g / f)) / (g - 1 - Math.log(g));
  near(width, 5.6e-9, 0.1e-9);
  near(energy / width, 8.9e6, 0.2e6);
});
test("a gain hundreds of times the losses still gives a pulse with a length", () => {
  const run = new Bench({ ...defaults(demo), ...demo.presets["Q-switched Nd:YAG"], pump: 20, through: 0.1, lossy: 0, spot: 10 }, { random: randomFrom(1) });
  run.advance(6);
  const { pulse } = run.frame();
  assert.ok(pulse.works && pulse.before > 600);
  for (const key of ["lasts", "peak", "energy"]) assert.ok(Number.isFinite(pulse[key]) && pulse[key] > 0, key);
  for (const over of [2000, 1e5]) {
    const it = giant({ over, power: 1, life: { atom: 2e-4, light: 1e-7, steep: 1 } }, 10);
    assert.ok(Number.isFinite(it.lasts) && it.lasts > 0 && it.shape.every((row) => row.every(Number.isFinite)), String(over));
    near(it.lasts / (1e-7 * Math.LN2), 1, 0.05, "it rises at once and dies out as the empty cavity does");
  }
});
test("opened often enough, a Q-switch gives the steady laser's power, and opened seldom, always the same pulse", () => {
  const it = L.laser(inUnits(set(GATE)));
  alike(1e6 * giant(it, 1e6).energy, it.power, 0.02);
  alike(giant(it, 10).energy, giant(it, 100).energy, 0.001);
  let last = Infinity;
  for (const rate of [1e2, 1e3, 1e4, 1e5]) { const { energy } = giant(it, rate); assert.ok(energy < last * 1.0001 && energy * rate <= it.power * 1.001); last = energy; }
  assert.equal(giant({ ...it, over: 0.9 }, 1000).works, false);
});

// --- modes in step ------------------------------------------------------------------------------------------------------------------------------
const PULSE = { filter: 3e-31, gdd: -1e-27, depth: 0.02, phase: 6e-7, energy: 2e-8 };
test("the pulse comes back to itself: Haus's equation holds at every moment of it", () => {
  for (const gdd of [-3e-27, -1e-27, 0, 2e-27, 1e-26]) {
    const p = { ...PULSE, gdd };
    const { T, beta, turns } = locked(p);
    // (D_g + iD) a″ + (q/2 − iφ)|a|²a must be a times one number, for a = sech^(1 + iβ).
    const a = (t) => { const u = -Math.log(Math.cosh(t / T)); return [Math.exp(u) * Math.cos(beta * u), Math.exp(u) * Math.sin(beta * u)]; };
    const h = T / 500;
    const ratios = [0, 0.4, 1, 1.7].map((k) => {
      const t = k * T;
      const [m, o, n] = [a(t - h), a(t), a(t + h)];
      const bend = [0, 1].map((j) => (m[j] - 2 * o[j] + n[j]) / (h * h));
      const size = o[0] ** 2 + o[1] ** 2;
      const D = gdd / 2;
      const sum = [p.filter * bend[0] - D * bend[1] + size * ((p.depth / 2) * o[0] + turns * o[1]), p.filter * bend[1] + D * bend[0] + size * ((p.depth / 2) * o[1] - turns * o[0])];
      return [(sum[0] * o[0] + sum[1] * o[1]) / size, (sum[1] * o[0] - sum[0] * o[1]) / size];
    });
    for (const r of ratios) for (const j of [0, 1]) near(r[j], ratios[0][j], 2e-3 * Math.max(turns, p.depth), `gdd ${gdd}`);
    near((turns * 2 * T) / (p.phase * p.energy), 1, 1e-9);
  }
});
test("with much negative dispersion it is a soliton, and without any push on the phase the gain sets how long it is", () => {
  const { T, beta } = locked({ ...PULSE, filter: 1e-34, depth: 1e-4, gdd: -2e-26 });
  alike(T, (2 * 2e-26) / (PULSE.phase * PULSE.energy), 0.01);
  near(beta, 0, 0.02);
  const plain = locked({ ...PULSE, gdd: 0, phase: 1e-16 });
  near(plain.beta, 0, 1e-3);
  alike(plain.T, Math.sqrt((4 * PULSE.filter) / PULSE.depth), 1e-3);
  assert.ok(plain.calm);
});
test("the angle of the chirp, and the width of the spectrum", () => {
  for (const beta of [-20, -1.6, -1.3, -0.2, 0.3, 1.5, 4]) near(chirp(Math.atan(beta) + Math.atan(beta / 2)), beta, 1e-6 * (1 + beta * beta));
  const long = locked({ ...PULSE, filter: 1e-34, depth: 1e-5 });
  near(long.lasts * long.wide, 0.315, 0.002, "time times bandwidth of a soliton");
  near(long.lasts, SECH * long.T, 1e-20);
  const it = locked({ ...PULSE, gdd: 2e-27 });
  near(spectrum(Math.PI * it.wide, it), 0.5, 1e-9);
  // Against the pulse summed up as waves.
  const power = (omega) => { let [re, im] = [0, 0]; for (let i = -6000; i <= 6000; i++) { const t = i / 300; const u = -Math.log(Math.cosh(t)); const p = it.beta * u + omega * t; re += Math.exp(u) * Math.cos(p); im += Math.exp(u) * Math.sin(p); } return re * re + im * im; };
  const unit = { T: 1, beta: it.beta };
  for (const omega of [0.5, 2, 4]) near(power(omega) / power(0), spectrum(omega, unit), 1e-3, `at ${omega}:`);
});
test("the three crystals give pulses as long as theirs are known to be", () => {
  const at = (name, more) => bench(set(name, more)).frame().pulse;
  const yb = at(LOCK);
  assert.ok(yb.works && yb.lasts > 3e-13 && yb.lasts < 3e-12);
  const ti = at(COMB);
  assert.ok(ti.works && ti.lasts > 1.5e-14 && ti.lasts < 1e-13);
  const nd = at(LOCK, { gain: "ndyag", through: 5, spot: 200, curve2: 510 });
  assert.ok(nd.works && nd.lasts > 5e-12 && nd.lasts < 3e-11);
  assert.ok(!at(COMB, { gdd: 0 }).works && !at(COMB, { gdd: -10 }).works);
});

// --- the comb -----------------------------------------------------------------------------------------------------------------------------------
test("glass moves the offset once round for every 29 µm at 800 nm, and leaves the spacing alone", () => {
  near(silica(587.6e-9).n, 1.45846, 1e-5, "Malitson's index");
  const at = (glass) => comb({ spacing: 1e9, lambda: 8e-7, glass });
  near(at(0).glass, 28.9e-6, 0.2e-6);
  const turn = at(0).glass;
  near(at(turn).offset, at(0).offset, 1);
  assert.ok(Math.abs(at(turn / 2).offset - at(0).offset) > 4e8 && at(turn / 2).spacing === 1e9);
  const { tooth, offset, spacing } = at(1.3e-5);
  near(tooth * spacing + offset, L.C / 8e-7, 0.5001 * spacing);
  for (let k = 0; k <= 40; k++) { const { slips } = at(k * 1e-6); assert.ok(slips >= 0 && slips < 1); }
});
test("only an octave shows where the comb starts", () => {
  const told = (more) => { const p = set(COMB, more); const f = bench(p).frame(); return [f, new Map(demo.tell(f, p).rows)]; };
  const [f, rows] = told({});
  assert.match(rows.get("The comb starts at"), /MHz|GHz/);
  assert.equal(f.lines.length, 12);
  assert.ok(f.lines.every(([, share]) => share > 0.99), "the neighbours are as strong");
  assert.match(told({ amp: "none" })[1].get("The comb starts at"), /octave/);
});

// --- on the bench -------------------------------------------------------------------------------------------------------------------------------
test("the words say what stands in the way of a pulse", () => {
  const says = (name, more, words) => { const p = set(name, more); assert.match(advice(bench(p).frame(), p), words); };
  says(GATE, {}, /gate stays shut/);
  says(COMB, { graph: "pulse" }, /soliton/);
  says(COMB, { gdd: 0 }, /Without negative dispersion|turn the light/);
  says(COMB, { amp: "none" }, /octave fibre/);
  says(LOCK, {}, /modes run in step/);
});
test("the atoms gather while the gate is shut, and lose what they gathered once it opens", () => {
  const it = new Bench(set(GATE), { random: randomFrom(3) });
  it.advance(4);
  const [held, freed] = [[], []];
  for (let i = 0; i < 600; i++) { it.advance(0.1); const f = it.frame(); const u = it.t % 8; if (u > 3.6 && u < 4.6) held.push(f.inside.lifted); if (u > 7 && u < 8) freed.push(f.inside.lifted); }
  const mean = (list) => list.reduce((a, b) => a + b, 0) / list.length;
  assert.ok(mean(held) > 1.25 * mean(freed));
});
test("pulses need a crystal: with a chip on the bench the settings do nothing", () => {
  const p = { ...own, pulse: "locker", graph: "comb" };
  const f = bench(p).frame();
  assert.equal(f.pulse, null);
  assert.equal(f.graph, "trace");
  assert.ok(KERR.tisa > 0);
});
