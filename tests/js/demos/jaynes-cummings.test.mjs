// The atom and the light of demos/jaynes-cummings.js: against the library's formula, a general solver and closed forms, and as a demo.
//
//     node tests/js/demos/jaynes-cummings.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import * as qm from "../../../js/qmkit.js";
import { controls, mount, run, still } from "../../../demos/index.js";
import demo, { AtomAndLight, drowned, lightOf, revival } from "../../../demos/jaynes-cummings.js";
import { defaults } from "../../../demos/kit/define.js";

const near = (a, b, tol, what = "") => assert.ok(Math.abs(a - b) <= tol, `${what} ${a} is not ${b} to ${tol}`);
const apart = (a, b) => a.reduce((most, v, i) => Math.max(most, Math.abs(v - b[i])), 0);
const make = (params) => new AtomAndLight({ ...defaults(demo), ...params });
const frameAt = (it, t) => {
  it.seek(t);
  return it.frame();
};
const LIGHTS = {
  fock: { light: "fock", quanta: 5 }, coherent: { light: "coherent", photons: 6 }, thermal: { light: "thermal", warmth: 1.5 }, squeezed: { light: "squeezed", squeeze: 7 },
  bright: { light: "bright", photons: 6, squeeze: 5 }, even: { light: "cat", photons: 5, phase: 0 }, odd: { light: "cat", photons: 5, phase: 180 }, neither: { light: "cat", photons: 5, phase: 90 },
};
/** H and the jumps written out for the pair, by the library's own operators. */
function parts(n, { detuning = 0, leak = 0, decay = 0 }) {
  const { matrix, fock } = qm;
  const [fall, lose] = fock.modes([2, n]);
  const up = matrix.dagger(fall);
  return {
    H: matrix.sum([[1, matrix.multiply(up, lose)], [1, matrix.multiply(matrix.dagger(lose), fall)], [-detuning, matrix.multiply(up, fall)]]),
    jumps: [matrix.sum([[Math.sqrt(decay), fall]]), matrix.sum([[Math.sqrt(leak), lose]])],
  };
}

test("each kind of light is what its name says", () => {
  const numbers = (params) => {
    const { n, re } = lightOf({ ...defaults(demo), ...params });
    return Array.from({ length: n }, (_, k) => re[k * (n + 1)]);
  };
  const mean = (p) => p.reduce((s, v, k) => s + k * v, 0);
  const spread = (p) => p.reduce((s, v, k) => s + (k - mean(p)) ** 2 * v, 0);
  for (const [name, params] of Object.entries(LIGHTS)) near(numbers(params).reduce((a, b) => a + b), 1, 1e-12, name);
  assert.equal(numbers(LIGHTS.fock)[5], 1);
  numbers(LIGHTS.coherent).forEach((v, k) => near(v, qm.fock.poisson(6, k), 1e-6));
  near(mean(numbers(LIGHTS.thermal)), 1.5, 1e-4);
  near(spread(numbers(LIGHTS.thermal)), 1.5 * 2.5, 2e-3);
  const r = (7 * Math.LN10) / 20;
  near(mean(numbers(LIGHTS.squeezed)), Math.sinh(r) ** 2, 1e-4);
  assert.ok(numbers(LIGHTS.squeezed).every((v, k) => k % 2 === 0 || v === 0));
  // Displaced and squeezed by r: ⟨n⟩ = α² + sinh² r, and Δn² = α² e^{−2r} + 2 sinh² r cosh² r.
  const s = (5 * Math.LN10) / 20;
  near(mean(numbers(LIGHTS.bright)), 6 + Math.sinh(s) ** 2, 1e-4);
  near(spread(numbers(LIGHTS.bright)), 6 * Math.exp(-2 * s) + 2 * (Math.sinh(s) * Math.cosh(s)) ** 2, 2e-3);
  assert.deepEqual(numbers({ light: "bright", photons: 6, squeeze: 0 }).map((v) => v.toFixed(12)), numbers(LIGHTS.coherent).map((v) => v.toFixed(12)));
  assert.ok(numbers(LIGHTS.even).every((v, k) => k % 2 === 0 || v < 1e-15));
  assert.ok(numbers(LIGHTS.odd).every((v, k) => k % 2 === 1 || v < 1e-15));
  numbers(LIGHTS.neither).forEach((v, k) => near(v, qm.fock.poisson(5, k), 1e-6));
  assert.equal(numbers({ light: "cat", photons: 0, phase: 180 })[1], 1, "an odd cat of no size is one photon");
  for (const light of ["thermal", "squeezed", "coherent", "bright"]) assert.equal(numbers({ light, photons: 0, warmth: 0, squeeze: 0 })[0], 1);
});

test("an excited atom swings as the library's formula says, and n photons as sin²", () => {
  for (const detuning of [0, 3, -4.5]) {
    const atom = qm.cavity.jaynesCummings({ g: 1, delta: detuning });
    for (const [name, params] of Object.entries(LIGHTS)) {
      const it = make({ ...params, detuning });
      const roots = Float64Array.from({ length: it.n - 1 }, (_, k) => Math.sqrt(it.first[k]));
      for (const t of [0.3, 4.1, it.end]) near(frameAt(it, t).excited, atom.excited(roots, t), 1e-12, `${name}, Δ = ${detuning}, at ${t}:`);
      it.curve.forEach((v, i) => i % 90 || near(v, atom.excited(roots, (i * it.end) / 900), 1e-12, `${name}, the curve:`));
    }
    const rate = Math.sqrt(4 * 8 + detuning ** 2);
    near(frameAt(make({ light: "fock", quanta: 7, detuning }), 2.2).excited, 1 - (32 / rate ** 2) * Math.sin((rate * 2.2) / 2) ** 2, 1e-12);
    near(frameAt(make({ light: "fock", quanta: 8, atom: "ground", detuning }), 2.2).excited, (32 / rate ** 2) * Math.sin((rate * 2.2) / 2) ** 2, 1e-12);
  }
  assert.equal(frameAt(make({ light: "fock", quanta: 0, atom: "ground" }), 3).excited, 0, "nothing happens to an atom at rest in the dark");
});

test("the whole state is what the Schrödinger equation makes of it, whatever the atom starts as", () => {
  for (const [name, params] of Object.entries(LIGHTS)) {
    for (const [atom, turn, detuning] of [["both", 75, 1.5], ["both", 0, 0], ["ground", 0, -2]]) {
      const it = make({ ...params, atom, turn, detuning });
      const [a] = qm.lindblad.evolve({ H: parts(it.n, { detuning }).H, jumps: [], rho: it.start, times: [3.3] });
      const b = it.at(3.3);
      assert.ok(Math.max(apart(a.re, b.re), apart(a.im, b.im)) < 1e-11, `${name}, ${atom}, Δ = ${detuning}`);
      it.seek(3.3);
      const i = Math.round((3.3 / it.end) * 900);
      near(it.curve[i], (it.seek((i * it.end) / 900), it.frame().excited), 1e-12, "the curve is of the same state:");
    }
  }
});

test("each alone: quanta are kept, the two are equally pure if the pair is, and the maps belong to the two states", () => {
  for (const [name, params] of Object.entries(LIGHTS)) {
    const it = make({ ...params, atom: "both", turn: 30 });
    const whole = frameAt(it, 0).photons + 0.5;
    for (const t of [0, 1.7, 9]) {
      const f = frameAt(it, t);
      near(f.photons + f.excited, whole, 1e-10, name);
      const dA = f.grid.dx * f.grid.dy;
      near(f.map.reduce((a, b) => a + b, 0) * (dA / Math.PI), 1, 5e-3, `${name}, all of the map is there:`);
      near(f.map.reduce((a, b) => a + b * b, 0) * ((2 * dA) / Math.PI), f.lightPurity, 1e-3, `${name}, purity from the map:`);
      near((1 + f.arrow.reduce((s, v) => s + v * v, 0)) / 2, f.atomPurity, 1e-12, `${name}, the arrow:`);
      if (name === "thermal") assert.equal(f.shared, null);
      else {
        near(f.atomPurity, f.lightPurity, 1e-10, name);
        const p = (1 + Math.hypot(...f.arrow)) / 2;
        near(f.shared, p > 1 - 1e-12 ? 0 : -(p * Math.log2(p) + (1 - p) * Math.log2(1 - p)), 1e-6, `${name}, what they share:`);
      }
    }
  }
  const lit = frameAt(make({ photons: 9 }), 0);
  const top = lit.map.indexOf(Math.max(...lit.map));
  near(lit.grid.x[Math.floor(top / lit.grid.nx)], Math.sqrt(18), lit.grid.dx, "coherent light starts at x = √2 α");
  near(lit.grid.x[top % lit.grid.nx], 0, lit.grid.dx);
});

test("the swings die as e^{−t²/2}, and come back where revival() says, for cats twice as soon", () => {
  // On resonance and for bright light, ⟨cos(2t√(n+1))⟩ has the envelope e^{−t²/2} for the first few swings, so that is the height of each top.
  const { curve: whole, end: last } = make({ photons: 16 });
  const tops = [];
  for (let i = 1; (i * last) / 900 < 2; i++) if ((whole[i] - whole[i - 1]) * (whole[i + 1] - whole[i]) < 0) tops.push([(i * last) / 900, Math.abs(2 * whole[i] - 1)]);
  assert.ok(tops.length >= 4);
  for (const [t, height] of tops) near(height, Math.exp((-t * t) / 2), 0.03, `at ${t}`);
  assert.ok(whole.slice(Math.round(5400 / last), Math.round(9000 / last)).every((v) => Math.abs(v - 0.5) < 0.005), "quiet between");
  for (const params of [{ photons: 9 }, { photons: 16 }, { photons: 9, detuning: 5 }, { light: "cat", photons: 9 }, { light: "cat", photons: 9, phase: 180 }, { light: "cat", photons: 9, phase: 90 }]) {
    const run = make(params);
    const { curve, end, back } = run;
    const mean = curve.reduce((a, b) => a + b, 0) / curve.length;
    const wide = Math.round((1.2 / end) * 900);
    let [most, at] = [0, 0];
    for (let i = Math.round((0.6 * back * 900) / end); i < Math.min(900, (1.3 * back * 900) / end); i++) {
      let sum = 0;
      for (let j = Math.max(0, i - wide); j <= Math.min(900, i + wide); j++) sum += (curve[j] - mean) ** 2 / (Math.min(900, i + wide) - Math.max(0, i - wide) + 1);
      if (sum > most) [most, at] = [sum, (i * end) / 900];
    }
    near(at / back, 1, 0.04, `${JSON.stringify(params)}: strongest at ${at}, expected ${back};`);
  }
  near(revival({ light: "cat", phase: 0, photons: 9, detuning: 0 }) * 2, revival({ light: "coherent", photons: 9, detuning: 0 }), 1e-12);
  for (const light of ["fock", "thermal", "squeezed"]) assert.equal(revival({ light, photons: 9, detuning: 0 }), null);
});

test("a revival is only promised where enough of it is left", () => {
  const says = (params) => { const it = run("jaynes-cummings", { light: "coherent", photons: 9, atom: "excited", detuning: 0, leak: 0, decay: 0, ...params }); return demo.tell(it.frame, it.params).story; };
  assert.match(says({}), /fall back into step later\. Meanwhile/);
  assert.match(says({ leak: 0.2 }), /In a closed box they would fall back into step later, but here too many photons are lost before that\./);
  const swing = (params) => {
    const it = make({ light: "coherent", photons: 9, span: 2, ...params });
    const at = Array.from({ length: 41 }, (_, i) => (it.seek(revival(it.params) - 2 + i / 10), it.frame().excited));
    return Math.max(...at) - Math.min(...at);
  };
  const whole = swing({});
  for (const params of [{ leak: 0.005 }, { leak: 0.02 }, { decay: 0.05 }, { decay: 0.2 }]) {
    const loss = revival({ light: "coherent", photons: 9, detuning: 0 }) * (9 * (params.leak ?? 0) + (params.decay ?? 0) / 2);
    near(swing(params) / whole, Math.exp(-loss), 0.07, JSON.stringify(params));
    assert.equal(drowned({ light: "coherent", photons: 9, detuning: 0, ...params }), loss > 1.5);
  }
});
test("half way to the revival the atom is nearly pure again, and along the light's axis it hardly moves", () => {
  const it = make({ photons: 16 });
  assert.ok(frameAt(it, it.back / 5).atomPurity < 0.7);
  const half = frameAt(it, it.back / 2);
  assert.ok(half.atomPurity > 0.96, `${half.atomPurity}`);
  assert.ok(half.lowest < -0.5, "the light has ripples below zero");
  for (const turn of [0, 180]) {
    const { curve } = make({ photons: 16, atom: "both", turn });
    assert.ok(Math.max(...curve) - Math.min(...curve) < 0.1);
  }
  const { curve } = make({ photons: 16, atom: "both", turn: 90 });
  assert.ok(Math.max(...curve) - Math.min(...curve) > 0.8);
});

test("loss: one quantum follows its closed form, and all light and every atom the whole equation", () => {
  // One quantum and nothing else: the amplitudes obey ċₑ = −i c_g − (γ/2) cₑ and ċ_g = −i cₑ − (κ/2) c_g.
  const [leak, decay] = [0.4, 0.15];
  const it = make({ light: "fock", quanta: 0, leak, decay });
  const [mean, half] = [(leak + decay) / 4, (leak - decay) / 4];
  const w = Math.sqrt(1 - half * half);
  for (const t of [0.4, 2.71, 11]) {
    const f = frameAt(it, t);
    near(f.excited, (Math.exp(-mean * t) * (Math.cos(w * t) + (half / w) * Math.sin(w * t))) ** 2, 1e-11, `at ${t}`);
    near(f.photons, (Math.exp(-mean * t) * (Math.sin(w * t) / w)) ** 2, 1e-11, `at ${t}`);
  }
  for (const params of [{ ...LIGHTS.thermal, atom: "ground" }, { ...LIGHTS.odd, atom: "both", turn: 45, detuning: 2 }]) {
    const pair = make({ ...params, leak, decay });
    const [a] = qm.lindblad.evolve({ ...parts(pair.n, { ...params, leak, decay }), rho: pair.start, times: [2.345] });
    const b = pair.at(2.345);
    assert.ok(Math.max(apart(a.re, b.re), apart(a.im, b.im)) < 1e-9);
  }
  const late = make({ photons: 2, leak: 0.5, decay: 0.5 });
  near(late.start.re.reduce((s, v, q) => (q % (late.size + 1) ? s : s + v), 0), 1, 1e-12);
  const end = frameAt(late, late.end);
  assert.ok(end.photons + end.excited < 0.01, "in the end nothing is left");
});

test("with loss a picture depends on the time alone, not on the way there, and no loss is the limit of a little", () => {
  const params = { ...LIGHTS.even, leak: 0.1 };
  const [a, b] = [make(params), make(params)];
  for (let k = 1; k <= 40; k++) a.advance(0.0801);
  const there = a.frame();
  assert.deepEqual(frameAt(b, a.t).map, there.map);
  frameAt(b, 7);
  const again = frameAt(b, a.t);
  assert.deepEqual(again.map, there.map, "going back finds the same");
  assert.deepEqual(again.past, there.past);
  near(frameAt(make({ ...LIGHTS.even, leak: 1e-7 }), 5).excited, frameAt(make(LIGHTS.even), 5).excited, 1e-5);
});

test("as a demo: it goes on where it was unless there is loss, and its numbers and words fit", () => {
  const it = run("jaynes-cummings", {}, { seed: 1 });
  it.seek(5);
  assert.equal(it.set({ light: "thermal" }), "kept");
  assert.equal(it.t, 5);
  assert.equal(it.set({ leak: 0.1 }), "fresh");
  assert.equal(it.t, 0);
  it.set({ leak: 0, light: "coherent", photons: 9 });
  it.seek(it.end);
  const far = it.end;
  it.set({ light: "fock" });
  assert.ok(it.t <= it.end && it.end < far, "a shorter clock holds it at its end");
  for (const params of Object.values(LIGHTS)) {
    for (const atom of ["excited", "ground", "both"]) {
      const one = run("jaynes-cummings", { ...params, atom }, { seed: 1 });
      one.seek(1.1);
      for (const [name, v] of Object.entries(one.readings)) assert.ok(v === null || Number.isFinite(v), `${name} is ${v}`);
      const { story, rows, figure } = demo.tell(one.frame, one.params);
      assert.ok(!/undefined|NaN|null/.test(JSON.stringify([story, figure, rows.map(([name, v]) => [name, v ?? ""])])), story);
    }
  }
  const story = (params) => demo.tell(run("jaynes-cummings", params, { seed: 1 }).frame, { ...defaults(demo), ...params }).story;
  for (const params of [{ light: "fock", quanta: 0 }, { photons: 0 }, { light: "thermal", warmth: 0 }, { light: "squeezed", squeeze: 0 }, { light: "bright", photons: 0, squeeze: 0 }, { light: "cat", photons: 0 }]) {
    assert.match(story(params), /^The box is dark/);
    assert.match(story({ ...params, atom: "ground" }), /nothing ever happens/);
  }
  assert.match(story({ light: "cat", photons: 0, phase: 180 }), /^Exactly 1 photon,/);
  for (const [width, height] of [[1000, 640], [375, 480], [440, 260]]) assert.match(still("jaynes-cummings", { width, height }), /The atom.*The light/s);
});

test("a press on the curve goes to that time, and one on the ball turns it", async () => {
  parse('<body><div id="a"></div><div id="p"></div></body>');
  const view = mount($("a"), "jaynes-cummings", { seed: 1, time: 1 });
  const form = controls(view, $("p"));
  const settled = async () => {
    settle([$("a")]);
    await pass(4);
  };
  await settled();
  const seen = () => Object.keys(view.demo.params).filter((name) => !view.demo.params[name].advanced).filter((_, i) => !form.children[i].hidden).join(" ");
  assert.equal(seen(), "light photons atom detuning leak decay");
  view.set({ light: "bright", atom: "both" });
  await settled();
  assert.equal(seen(), "light photons squeeze atom turn detuning leak decay");
  view.set({ light: "fock" });
  await settled();
  assert.equal(seen(), "light quanta atom turn detuning leak decay");
  const { hand } = demo.pictures.stage;
  const state = { w: 800, h: 500, room: 0, t: 0, frame: view.shown.frame, keep: {} };
  const told = [];
  const pretend = { hold: (on) => told.push(on), seek: (t) => told.push(t) };
  assert.equal(hand.down({ x: 200, y: 200 }, state, pretend), false);
  assert.equal(hand.down({ x: 40 + (800 - 58) / 4, y: 440 }, state, pretend), true);
  assert.equal(hand.down({ x: 400, y: 440, touch: true }, state, pretend), "loose");
  hand.move({ x: 5000, y: 0 }, state, pretend);
  hand.up({}, state, pretend);
  near(told[1], view.end / 4, 1e-9);
  assert.equal(told.at(-2), view.end);
  assert.equal(told.at(-1), false);
  view.destroy();
});
