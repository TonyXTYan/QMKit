// The film of the quantum revolutions: what it shows is what QMKit says.
//
//     node tests/js/demos/revolutions.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as qm from "../../../js/qmkit.js";
import { SCREEN, SLITS } from "../../../demos/parts/sim.js";
import * as film from "../../../examples/texcast/revolutions/physics.js";
import { cat } from "../../../demos/parts/cat-picture.js";
import { TIMES, sceneAt } from "../../../examples/texcast/revolutions/film.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const sum = (list) => list.reduce((a, b) => a + b, 0);
/** |⟨a|b⟩|² */
const overlap = (a, b) => sum(Array.from(a.re, (v, i) => v * b.re[i] + a.im[i] * b.im[i])) ** 2 + sum(Array.from(a.re, (v, i) => v * b.im[i] - a.im[i] * b.re[i])) ** 2;

test("1: the dots fall as the screen absorbs, the first of them no sooner than the wave is there", () => {
  const run = new film.Slits({ dots: 20000 }).fly();
  const { y, dy } = run.scene.grid;
  const total = sum(run.curve.map((v, j) => v * Math.max(0, Math.min(1, (SCREEN.reach - Math.abs(y[j])) / dy + 0.5))));
  // Rows of cells, eight at a time, without the ones at the two ends of the screen
  const [seen, wanted] = [new Float64Array(32), new Float64Array(32)];
  for (const dot of run.dots) seen[Math.round((dot.y - y[0]) / dy) >> 3]++;
  run.curve.forEach((v, j) => (wanted[j >> 3] += (v / total) * run.dots.length));
  const whole = [...wanted.keys()].filter((i) => Math.max(Math.abs(y[8 * i]), Math.abs(y[8 * i + 7])) < SCREEN.reach - dy);
  const chi2 = sum(whole.map((i) => (seen[i] - wanted[i]) ** 2 / wanted[i]));
  assert.ok(chi2 < whole.length + 5 * Math.sqrt(2 * whole.length), `chi² of ${chi2} for ${whole.length} stretches`);
  for (const dot of run.dots) assert.ok(Math.abs(dot.y) <= SCREEN.reach);
  // The front half of a packet at speed k needs this long
  const soonest = (SLITS.screen - SLITS.start - 4 * SLITS.sigma[0] - 4) / ((2 * Math.PI) / 1.9 + 1) / run.scene.t;
  for (const dot of run.dots.filter((it) => it.own)) assert.ok(dot.when > soonest, `${dot.when} is before ${soonest}`);
});

test("2: each ring stands still, and their sum goes round once in a beat of the two energies", () => {
  const atom = qm.hydrogen();
  const density = (angle, t) => {
    const parts = film.RINGS.map((state, k) => {
      const { re, im } = atom.psi(state, 9 * Math.cos(angle), 9 * Math.sin(angle), 0);
      const turn = -film.ENERGIES[k] * t;
      return [re * Math.cos(turn) - im * Math.sin(turn), re * Math.sin(turn) + im * Math.cos(turn)];
    });
    return ((parts[0][0] + parts[1][0]) ** 2 + (parts[0][1] + parts[1][1]) ** 2) / 2;
  };
  const beat = (2 * Math.PI) / film.BEAT;
  for (const angle of [0.3, 2, 4.4]) for (const part of [0.1, 0.37, 1]) near(density(angle + 2 * Math.PI * part, beat * part), density(angle, 0), 1e-15);
  // Each alone looks the same from all sides, and at 9 Bohr radii their sum is far brighter on one side
  const round = Array.from({ length: 60 }, (_, i) => density((i / 60) * 2 * Math.PI, 0));
  assert.ok(Math.max(...round) > 5 * Math.min(...round), `${Math.max(...round) / Math.min(...round)} times as bright`);
  near(film.BEAT, 1 / 18 - 1 / 32, 1e-15);
});

test("3: the outcomes are a fair draw by Born's rule", () => {
  near(sum(film.outcomes(40000, 2)) / 40000, 0.5, 4 * 0.0025);
  const n = sum(film.outcomes(45));
  near(n, 22.5, 3 * Math.sqrt(45) / 2);
});

test("4: S settles on 2√2, far above what local answers allow", () => {
  const { S, sigmaS, local, quantum } = film.bellTest();
  near(S, quantum, 3 * sigmaS);
  assert.ok(S - local > 20 * sigmaS);
  near(quantum, 2 * Math.SQRT2, 1e-15);
});

test("5: empty space has the vacuum's spread at every moment, and the ripples solve the field's equation", () => {
  const { w, size, n } = new film.Field();
  // ⟨φ²⟩ = Σ 1/2ωA over the waves that are kept
  const [kept, area] = [2.8, size[0] * size[1]];
  let wanted = 0;
  for (const v of w) if (v * v - 0.49 <= kept * kept) wanted += 1 / (2 * v * area);
  for (const t of [0, 7.3]) {
    const draws = Array.from({ length: 24 }, (_, seed) => new film.Field({ seed: seed + 1 }).at(t).empty);
    near(sum(draws.map((it) => sum(it.map((v) => v * v)) / it.length)) / draws.length, wanted, 0.05 * wanted, `t = ${t}`);
  }
  // A ripple's u(t): ∂²u/∂t² = ∇²u − m²u, by differences in time and by hand in space, in the smooth middle of a packet
  const it = new film.Field({ n: [256, 128], quanta: 45 });
  const dt = 0.004;
  const [a, b, c] = [3 - dt, 3, 3 + dt].map((t) => it.at(t).re);
  const [dx, ny] = [size[0] / 256, 128];
  let [off, all] = [0, 0];
  for (let i = 2; i < 254; i++) for (let j = 2; j < 126; j++) {
    const q = i * ny + j;
    const second = (at, step) => (-at[q - 2 * step] + 16 * at[q - step] - 30 * at[q] + 16 * at[q + step] - at[q + 2 * step]) / (12 * dx * dx);
    const [left, right] = [(a[q] - 2 * b[q] + c[q]) / (dt * dt), second(b, ny) + second(b, 1) - 0.49 * b[q]];
    off += (left - right) ** 2;
    all += left ** 2;
  }
  assert.ok(Math.sqrt(off / all) < 2e-3, `off by ${Math.sqrt(off / all)}`);
  assert.deepEqual(n, [128, 64]);
});

test("6: the copy with its own phase at each place stays where the electron is, since A goes along", () => {
  const it = new film.Electron();
  assert.ok(it.apart < 1e-12, `apart by ${it.apart}`);
  // Turning the phases leaves |ψ| as it is
  const [plain, turned] = [it.at(4, 0), it.at(4, 1)];
  for (let q = 0; q < plain.length; q += 2) near(Math.hypot(turned[q], turned[q + 1]), Math.hypot(plain[q], plain[q + 1]), 1e-6);
  assert.deepEqual(film.FIELDS, [["U(1)", 1], ["SU(2)", 3], ["SU(3)", 8]]);
});

test("7: the circuit is a Fourier transform of rows and columns, and the cat comes out of it", () => {
  const it = new film.Hidden();
  const { side, qubits, gates } = it;
  assert.deepEqual([side, qubits, gates.length], [64, 12, 24]);
  const [into, out] = [it.at(0), it.at(gates.length)];
  // By the sum itself, first along the rows and then along the columns
  const fourier = (re, im, step, jump) => {
    const [a, b] = [new Float64Array(re.length), new Float64Array(re.length)];
    for (let line = 0; line < side; line++) for (let k = 0; k < side; k++) for (let j = 0; j < side; j++) {
      const [c, s] = [Math.cos((2 * Math.PI * j * k) / side) / 8, Math.sin((2 * Math.PI * j * k) / side) / 8];
      const [from, to] = [line * jump + j * step, line * jump + k * step];
      a[to] += re[from] * c - im[from] * s;
      b[to] += re[from] * s + im[from] * c;
    }
    return [a, b];
  };
  const [a, b] = fourier(...fourier(into.re, into.im, 1, side), side, 1);
  const drawn = cat(side);
  for (let i = 0; i < a.length; i++) {
    near(out.re[i], a[i], 1e-13);
    near(out.im[i], b[i], 1e-13);
    near(out.re[i], drawn.re[i], 1e-14);
    near(out.im[i], drawn.im[i], 1e-14);
  }
  // The same transform as in QMKit's own order finding, on a comb: one half of the qubits, with the other half left at 0
  const register = qm.shor.register({ period: 5, qubits: 6 });
  const state = { re: new Float64Array(4096), im: new Float64Array(4096) };
  const teeth = register.teeth(2);
  for (let k = 0; k < teeth; k++) state.re[2 + 5 * k] = 1 / Math.sqrt(teeth);
  const [re, im] = fourier(state.re, state.im, 1, side);
  for (let k = 0; k < side; k++) near(re[k] ** 2 + im[k] ** 2, (({ re, im }) => re * re + im * im)(register.amplitude(k, { offset: 2 })), 1e-13);
  // A share of a gate keeps the length, and joins onto the next one
  for (const done of [0.5, 3.25, 11.9, 21.5, 23.99]) near(overlap(it.at(done), it.at(done)), 1, 1e-12);
  for (let k = 1; k <= gates.length; k++) near(overlap(it.at(k - 1e-6), it.at(k)), 1, 1e-10, `gate ${k}`);
  // Until the swaps the picture says little of the cat: how much of its state is there already
  const share = (done) => overlap(it.at(done), drawn);
  assert.ok(share(0) < 0.05 && share(21) < 0.2 && share(24) > 1 - 1e-12, `${share(0)} ${share(21)}`);
});

test("every moment of the film can be drawn, forwards and backwards, and the deck runs to its end", () => {
  const keep = {};
  const seen = new Set();
  for (let t = TIMES.at(-1); t >= 0; t -= 0.35) {
    const scene = sceneAt(t, keep);
    for (const list of [scene.points, scene.boxes, scene.glass]) for (const it of list) assert.ok(it.length === 8 && it.every(Number.isFinite), `at ${t}`);
    if (scene.sheet) assert.ok(scene.sheet.data.length === 4 * scene.sheet.nx * scene.sheet.ny && scene.sheet.data.every(Number.isFinite), `at ${t}`);
    for (const [name, it] of Object.entries({ ...scene.anchors, ...scene.flat })) {
      assert.ok(it.every(Number.isFinite), name);
      seen.add(name);
    }
  }
  const deck = readFileSync(new URL("../../../examples/texcast/revolutions/revolutions.tex", import.meta.url), "utf8");
  for (const [, name] of deck.matchAll(/\\Tag(?:\[\w+\])?\{(\w+)\}/g)) assert.ok(seen.has(name), `the deck labels ${name}`);
  // The clock of the deck runs evenly: each step lasts as long as it moves the time on.
  let last = 0;
  for (const [, time, seconds] of deck.matchAll(/time=([\d.]+),ease=linear,duration=([\d.]+)/g)) {
    near(time - last, Number(seconds), 0.1001);
    last = Number(time);
  }
  assert.equal(last, TIMES.at(-1));
});
