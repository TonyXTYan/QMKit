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
import { cat as cat3 } from "../../../examples/texcast/revolutions/hydrogen-cat.js";
import { TIMES, sceneAt } from "../../../examples/texcast/revolutions/film.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const sum = (list) => list.reduce((a, b) => a + b, 0);
const abs2 = (list) => list.reduce((s, v) => s + v * v, 0);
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

const atom = new film.HydrogenCat();

test("2: the cat's shares in the states of hydrogen are ⟨nℓm|cat⟩, and nearly all of it is there", () => {
  const { levels, size, nucleus, amplitudes, share, states } = atom;
  assert.equal(states, sum(Array.from({ length: levels }, (_, i) => (i + 1) ** 2)));
  assert.equal(states, 4900);
  for (let n = 1; n <= levels; n++) assert.ok(share[n] >= share[n - 1] && share[n] < 1);
  near(share[levels], 0.98, 0.01);
  // A few of them again, on a plain grid of cubes and with the library's own ψ. Its z is the cat's y, its x the cat's z and its y the cat's x.
  const [step, reach] = [0.03, 1.55];
  const m = Math.floor(reach / step);
  const [x, y, z, re, im] = [[], [], [], [], []];
  let whole = 0;
  for (let i = -m; i <= m; i++) for (let j = -m; j <= m; j++) for (let k = -m; k <= m; k++) {
    const [a, b, c] = [i, j, k].map((v) => (v + 0.37) * step);
    const [p, q] = cat3(a + nucleus[0], b + nucleus[1], c + nucleus[2]);
    if (Math.abs(p) + Math.abs(q) < 1e-5) continue;
    [x, y, z].forEach((it, d) => it.push([c, a, b][d] * size));
    re.push(p);
    im.push(q);
    whole += p * p + q * q;
  }
  const hydrogen = qm.hydrogen();
  const volume = (step * size) ** 3;
  near(sum(amplitudes.map((it) => abs2(it))) / (whole * volume), share[levels], 0.004);
  for (const [n, l, k] of [[8, 0, 0], [9, 2, 1], [12, 5, -4], [15, 1, 0], [18, 9, 6], [24, 14, -3]]) {
    const psi = hydrogen.psi([n, l, k], ...[x, y, z].map((it) => Float64Array.from(it)));
    let [a, b] = [0, 0];
    for (let q = 0; q < re.length; q++) {
      a += psi.re[q] * re[q] + psi.im[q] * im[q];
      b += psi.re[q] * im[q] - psi.im[q] * re[q];
    }
    const at = 2 * (l * l + l + k);
    const scale = Math.sqrt(whole * volume);
    // The cubes are 12 Bohr radii wide, which is coarse next to the nucleus. With cubes of 9 they all agree within 3e-5 + 0.0012|v|
    const loose = (v) => 6e-4 + 0.005 * Math.abs(v);
    near((a * volume) / scale, amplitudes[n - 1][at] / scale, loose(amplitudes[n - 1][at] / scale), `|${n} ${l} ${k}⟩`);
    near((b * volume) / scale, amplitudes[n - 1][at + 1] / scale, loose(amplitudes[n - 1][at + 1] / scale), `|${n} ${l} ${k}⟩`);
  }
});

test("2: the sum on the grid is that of the states, in whatever order it was made", () => {
  const few = new film.HydrogenCat({ levels: 6, size: 40 });
  const { n: [nr, nt, np], r, up, turn } = few;
  few.sum(6);
  few.sum(2.5);
  const psi = few.sum(4);
  const hydrogen = qm.hydrogen();
  for (const [i, j, k] of [[20, 3, 5], [44, 9, 0], [70, 15, 11]]) {
    const flat = r[i] * Math.sqrt(1 - up[j] ** 2);
    let [a, b] = [0, 0];
    for (let n = 1; n <= 4; n++) for (let l = 0; l < n; l++) for (let m = -l; m <= l; m++) {
      const it = hydrogen.psi([n, l, m], flat * turn[k][0], flat * turn[k][1], r[i] * up[j]);
      const [c, d] = few.amplitudes[n - 1].slice(2 * (l * l + l + m));
      a += it.re * c - it.im * d;
      b += it.re * d + it.im * c;
    }
    const at = 2 * ((i * nt + j) * np + k);
    near(psi[at], a, 2e-6);
    near(psi[at + 1], b, 2e-6);
  }
});

test("3: the dots are a fair draw from |ψ|² of the sum", () => {
  const dots = atom.looks(film.LOOKS, film.randomFrom(11));
  assert.equal(dots.length, 30000);
  // Counted in shells round the nucleus and in halves, against the sum itself
  const { n: [nr, nt, np], r, up, size, nucleus } = atom;
  const psi = atom.sum(atom.levels);
  const [shells, wanted, seen] = [12, new Float64Array(24), new Float64Array(24)];
  const which = (far, high) => 2 * Math.min(Math.floor((far / size / 1.7) ** 0.5 * shells), shells - 1) + (high > 0 ? 1 : 0);
  let all = 0;
  for (let i = 0, q = 0; i < nr; i++) for (let j = 0; j < nt; j++) for (let k = 0; k < np; k++, q++) {
    const p = atom.weight(i, j) * (psi[2 * q] ** 2 + psi[2 * q + 1] ** 2);
    all += p;
    wanted[which(r[i], up[j])] += p;
  }
  for (const [x, y, z] of dots) seen[which(size * Math.hypot(x - nucleus[0], y - nucleus[1], z - nucleus[2]), y - nucleus[1])]++;
  // The edges of the shells do not lie between two points of the grid, which moves up to half a step of it across
  wanted.forEach((w, i) => {
    const count = (w / all) * dots.length;
    if (count > 50) near(seen[i], count, 4 * Math.sqrt(count) + 0.06 * count, `shell ${i}`);
  });
  near(sum(wanted) / all, 1, 1e-9);
});

test("3: with its clock running the cat would be gone in femtoseconds", () => {
  near(atom.kept(0), 1, 1e-12);
  const femto = 41.341;
  assert.ok(atom.kept(5 * femto) > 0.5 && atom.kept(10 * femto) < 0.5, `${atom.kept(5 * femto)} ${atom.kept(10 * femto)}`);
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
    if (scene.cloud) assert.ok(scene.cloud.data.length === 2 * scene.cloud.n.reduce((a, b) => a * b) && scene.cloud.data.every(Number.isFinite), `at ${t}`);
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
