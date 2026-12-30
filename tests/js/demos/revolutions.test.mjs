// The film of the quantum revolutions: what it shows is what QMKit says.
//
//     node tests/js/demos/revolutions.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { existsSync, readFileSync } from "node:fs";
import * as qm from "../../../js/qmkit.js";
import { SCREEN, SLITS } from "../../../demos/parts/sim.js";
import { LABS, MOMENTS, NAMES, RESTS, SHOWS, attended, entrance, jumps, placeOf, secondOf, stepAt } from "../../../examples/texcast/revolutions/sandbox.js";
import * as film from "../../../examples/texcast/revolutions/physics.js";
import { camera } from "../../../demos/kit/surface.js";
import { cat } from "../../../demos/parts/cat-picture.js";
import { cat as cat3 } from "../../../examples/texcast/revolutions/hydrogen-cat.js";
import { Pace, QUALITIES, startAt } from "../../../examples/texcast/revolutions/pace.js";
import { BEST } from "../../../examples/texcast/revolutions/stage.js";
import { Newest } from "../../../examples/texcast/revolutions/ready.js";
import { rowsFrom } from "../../../js/fluid-rust.js";
import { OWN, TIMES, changed, levelsAt, sceneAt } from "../../../examples/texcast/revolutions/film.js";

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

test("7: a trip is what 12 qubits, 12 pairs and 24 bits do, and the cat is never whole on both sides", () => {
  // The whole state of four qubits and four pairs, 12 qubits in all, measured pair by pair. QMKit's own parts are not used here
  const small = new film.Trips({ side: 4 });
  const { qubits: n, cat: sent } = small;
  const all = 2 ** n;
  const answers = small.bits(0);
  // ψ(a) for the sender's qubits and Σ_b |b⟩|b⟩ for the pairs. Finding (σ_k ⊗ 1)|Φ⁺⟩ on qubit q and its half b leaves ½ Σ ⟨Φ_k|a b⟩ ψ(a) on |b⟩
  const bell = [[[1, 0], [0, 1]], [[1, 0], [0, -1]], [[0, 1], [1, 0]], [[0, -1], [1, 0]]]; // ⟨Φ_k|a b⟩ √2 as [a][b], up to a phase
  for (let measured = 0; measured <= n; measured++) {
    const done = small.order.slice(0, measured);
    const rest = small.order.slice(measured);
    const bit = (v, q) => (v >> (n - 1 - q)) & 1;
    // By the sender's qubits that are left, a row for each, and the receiver's halves of the pairs that are used, a column for each
    const [mine, his] = [new Float64Array(all), new Float64Array(all)];
    let norm = 0;
    for (let b = 0; b < all; b++) for (let left = 0; left < all; left++) {
      if (done.some((q) => bit(left, q)) || rest.some((q) => bit(b, q))) continue;
      let [re, im] = [0, 0];
      for (let a = 0; a < all; a++) {
        if (rest.some((q) => bit(a, q) !== bit(left, q))) continue;
        const by = done.reduce((v, q) => (v * bell[answers[q]][bit(a, q)][bit(b, q)]) / 2, 1);
        re += by * sent.re[a];
        im += by * sent.im[a];
      }
      const p = re * re + im * im;
      norm += p;
      for (let i = 0; i < all; i++) {
        if (rest.every((q) => bit(i, q) === bit(left, q))) mine[i] += p / 2 ** done.length; // what is gone is a coin
        if (done.every((q) => bit(i, q) === bit(b, q))) his[i] += p / 2 ** rest.length;
      }
    }
    near(norm, 4 ** -measured, 1e-12, "each answer is as likely as the others:");
    const { from, to } = small.trip(0, measured, 0);
    for (let i = 0; i < all; i++) {
      near(from.p[i], mine[i] / norm, 1e-12, `the sender's, ${measured} measured:`);
      near(to.p[i], his[i] / norm, 1e-12, `the receiver's, ${measured} measured:`);
    }
  }

  const it = new film.Trips();
  const drawn = cat(64);
  assert.deepEqual([it.side, it.qubits], [64, 12]);
  for (const trip of [0, 1, 5]) {
    for (let k = 0; k <= 24; k++) {
      const { from, to } = it.trip(trip, Math.min(k, 12), Math.max(k - 12, 0));
      for (const side of [from, to]) {
        near(sum(side.p), 1, 1e-10);
        for (let i = 0; i < 4096; i++) assert.ok(side.re[i] ** 2 + side.im[i] ** 2 <= side.p[i] + 1e-12, "the wave is a part of the mixture");
      }
      const off = [from, to].map((side) => sum(side.p.map((p, i) => Math.abs(p - drawn.re[i] ** 2 - drawn.im[i] ** 2))) / 2); // how far each picture is from the cat's
      assert.ok(Math.max(...off) > 0.4, `a copy, trip ${trip}, step ${k}: ${off}`);
      if (k === 0) near(overlap(from, drawn), 1, 1e-10);
      if (k >= 12) assert.ok(from.p.every((p) => Math.abs(4096 * p - 1) < 1e-9), "nothing of it stays with the sender");
      if (k === 24) near(overlap(to, drawn), 1, 1e-10);
    }
  }
  // Every trip takes its share if the pairs are worn, and without the bits nothing comes through
  near(overlap(it.trip(2, 12, 12, { quality: 0.9 }).to, drawn), ((1 + 3 * 0.9 ** 3) / 4) ** 12, 1e-10);
  const lost = Array.from({ length: 40 }, (_, i) => overlap(it.trip(i, 12, 0, { cut: true }).to, drawn));
  assert.ok(sum(lost) / 40 < 0.02, `${sum(lost) / 40}`);
});

test("2: the levels are counted from the first, and the picture that draws back shows the same sum", () => {
  near(levelsAt(4.95), 1, 1e-12);
  near(levelsAt(7.25), 24, 1e-12);
  const it = new film.HydrogenCat();
  // Close to the nucleus, the lowest level alone is ⟨100|cat⟩ e^{−r}/√π
  const box = { from: [-0.01, 0.31, 0.21], size: [0.02, 0.02, 0.02] };
  const [nx, ny, nz] = film.BOX.n;
  const psi = it.boxed(1, { box });
  const [cr, ci] = it.amplitudes[0];
  for (const [i, j, k] of [[0, 0, 0], [40, 50, 30], [60, 20, 50], [83, 97, 59]]) {
    const r = 400 * Math.hypot(...[i / (nx - 1), j / (ny - 1), k / (nz - 1)].map((v) => 0.02 * v - 0.01));
    const q = 2 * ((k * ny + j) * nx + i);
    for (const [d, c] of [cr, ci].entries()) near(psi[q + d], (c * Math.exp(-r)) / Math.sqrt(Math.PI), 0.02 * Math.hypot(cr, ci), `at r = ${r}`);
  }
  // With the clock running, the overlap with the start is that of the levels' shares alone
  const [start, later] = [Float32Array.from(it.sum(24)), it.sum(24, 200)];
  const [nr, nt, np] = it.n;
  let [a, b, all] = [0, 0, 0];
  for (let i = 0, q = 0; i < nr; i++) for (let j = 0; j < nt; j++) for (let k = 0; k < np; k++, q += 2) {
    const w = it.weight(i, j);
    a += w * (start[q] * later[q] + start[q + 1] * later[q + 1]);
    b += w * (start[q] * later[q + 1] - start[q + 1] * later[q]);
    all += w * (start[q] ** 2 + start[q + 1] ** 2);
  }
  near((a * a + b * b) / all ** 2, it.kept(200), 2e-3);
});

test("what another thread worked out is what this one would have, and the passes in Rust give the same wave", async () => {
  const atom = new film.HydrogenCat({ levels: 9 });
  const other = new film.HydrogenCat({ levels: 9, known: structuredClone(atom.pack()) });
  assert.deepEqual(other.sum(8.5, 3), atom.sum(8.5, 3));
  const electron = new film.Electron({ seconds: 0.5 });
  assert.deepEqual(new film.Electron({ known: structuredClone(electron.pack()) }).at(0.4, 0.7), electron.at(0.4, 0.7));
  const usual = new film.Slits({ dots: 50 }).fly();
  const flown = new film.Slits({ dots: 50, known: structuredClone(usual.pack()) });
  assert.deepEqual([flown.wave(0.7), flown.dots], [usual.wave(0.7), usual.dots]);
  const wasm = new URL("../../../demos/gpu/wasm/rows-simd.wasm", import.meta.url);
  if (!existsSync(wasm)) return; // tools/build_wasm.sh makes it. backends.test.mjs asks for it where it has to be there
  const quick = new film.Slits({ dots: 50, rows: await rowsFrom(readFileSync(wasm)) }).fly();
  assert.deepEqual(quick.dots, usual.dots);
  for (const share of [0.3, 1]) quick.wave(share).data.forEach((v, q) => near(v, usual.wave(share).data[q], 1e-7));
});

test("the sum on the grid is that of the states one by one, with an odd number of levels too", () => {
  for (const levels of [1, 2, 5, 9]) {
    const atom = new film.HydrogenCat({ levels, radial: 40 });
    const [nr, nt, np] = atom.n;
    const psi = atom.sum(levels - 0.3, 70);
    const by = atom.mixture(levels - 0.3, 70);
    const states = atom.amplitudes.flatMap((a, i) => atom.radial[i].flatMap((R, l) => Array.from({ length: 2 * l + 1 }, (_, m) => ({ c: [a[2 * (l * l + m)], a[2 * (l * l + m) + 1]], R, P: atom.polar[l * l + m], m: m - l, by: by[i] }))));
    for (const i of [3, 17, 30]) for (const j of [0, 1, nt - 2]) for (let k = 0; k < np; k++) {
      let [re, im] = [0, 0];
      for (const { c, R, P, m, by: [u, v] } of states) {
        const angle = (2 * Math.PI * m * k) / np;
        const [x, y] = [u * Math.cos(angle) - v * Math.sin(angle), u * Math.sin(angle) + v * Math.cos(angle)];
        re += R[i] * P[j] * (c[0] * x - c[1] * y);
        im += R[i] * P[j] * (c[0] * y + c[1] * x);
      }
      const q = 2 * ((i * nt + j) * np + k);
      near(psi[q], re, 2e-6, `${levels} levels at ${[i, j, k]}:`);
      near(psi[q + 1], im, 2e-6, `${levels} levels at ${[i, j, k]}:`);
    }
    assert.equal(psi.length, 2 * nr * nt * np);
  }
});

test("only what a slider asked for last counts, in whatever order the answers come", async () => {
  const wait = (ms) => new Promise((done) => setTimeout(done, ms));
  const newest = new Newest(5);
  const [put, made, open] = [[], [], {}];
  const ask = (key) => newest.ask("slits", key, () => {
    made.push(key);
    return new Promise((done) => (open[key] = done));
  }, (it) => put.push(it));
  ask("old");
  await wait(20);
  ask("old"); // while it is being worked out
  ask("new");
  ask("new");
  await wait(20);
  assert.deepEqual(made, ["old", "new"]);
  open.new("new wave");
  await wait(1);
  open.old("old wave");
  await wait(1);
  assert.deepEqual(put, ["new wave"]);
  ask("skipped");
  ask("third"); // before the slider rested
  await wait(20);
  open.third("third wave");
  await wait(1);
  assert.deepEqual([made.slice(2), put.slice(1)], [["third"], ["third wave"]]);
});

test("a slider that goes back to what is known keeps it, whatever was asked for on the way", async () => {
  const wait = (ms) => new Promise((done) => setTimeout(done, ms));
  const newest = new Newest(5);
  const open = {};
  const scene = { keep: { later: (...it) => newest.ask(...it), drop: (name) => newest.drop(name) } };
  const at = (key) => changed("a test", key === "own", key, () => "own wave", scene, () => new Promise((done) => (open[key] = () => done(`${key} wave`))));
  at("A");
  await wait(20);
  open.A();
  await wait(1);
  for (const back of ["A", "own"]) {
    assert.equal(at("A"), "A wave");
    at("B");
    await wait(20); // B is being worked out
    assert.equal(at(back), `${back} wave`);
    open.B();
    await wait(1);
    assert.equal(at(back), `${back} wave`);
    assert.equal(at("A"), "A wave", `after ${back}`);
  }
});

test("the picture gets coarser where frames are late, finer where there is time, and a slow computer gets the video", () => {
  /** Runs a computer that takes `cost[level]` ms a frame, on a screen that shows one every `beat` ms. */
  const run = (cost, { beat = 1000 / 60, frames = 3000, level = 0 } = {}) => {
    const pace = new Pace(level);
    const levels = [];
    for (let i = 0; i < frames; i++) {
      pace.frame(beat * Math.ceil(cost[pace.level] / beat - 1e-9));
      levels.push(pace.level);
    }
    return levels;
  };
  const last = QUALITIES.length - 1;
  assert.ok(run([5, 4, 3, 3, 2, 2]).every((v) => v === 0), "a quick one keeps the best");
  assert.equal(run([5, 4, 3, 3, 2, 2], { level: 3 }).at(-1), 0, "and comes back to it");
  assert.equal(run([90, 60, 45, 30, 15, 8]).at(-1), 4, "one that needs it settles where its frames are in time");
  const swings = run([90, 60, 45, 30, 15, 8], { frames: 6000 }).slice(3000);
  assert.ok(swings.filter((v) => v !== 4).length < 0.05 * swings.length, "and seldom tries for more");
  assert.equal(run([200, 150, 110, 80, 60, 50]).at(-1), last);
  assert.equal(run([5, 4, 3, 3, 2, 2], { beat: 1000 / 30 }).at(-1), 0, "a screen with 30 frames a second is no reason for a coarse picture");
  assert.equal(new Pace().frame(5000), false); // the page was hidden
  assert.deepEqual([[9, Infinity], [40, 14, Infinity], [80, 60, 50], [300, 200, 90]].map(startAt), [0, 1, 2, null]);
  for (let i = 1; i <= last; i++) assert.ok(QUALITIES[i].scale < QUALITIES[i - 1].scale && QUALITIES[i].stride > QUALITIES[i - 1].stride);
  assert.deepEqual(QUALITIES[0], BEST);
});

/** All that a scene draws, as one string: its lists, its labels, and every stroke and its place. */
function picture({ keep, own, paint, cloud, ...scene }) {
  const strokes = [];
  const c = new Proxy({}, {
    get: (_, name) => (...given) => (strokes.push([name, given]), { addColorStop: (...stop) => strokes.push(stop) }),
    set: (_, name, value) => strokes.push([name, typeof value === "object" ? "a gradient" : value]),
  });
  for (const f of paint) f(c, { at: (x, y, z = 0) => [80 + 4 * x, 45 - 4 * y - z], scale: () => 1 });
  const hash = createHash("sha1");
  const plain = (_, v) => (ArrayBuffer.isView(v) ? createHash("sha1").update(Buffer.from(v.buffer, v.byteOffset, v.byteLength)).digest("hex") : v);
  return hash.update(JSON.stringify([scene, cloud && [cloud.upTo, cloud.t], strokes], plain)).digest("hex");
}

test("the sandbox starts from the film, and its deck, its stops and its links are right", () => {
  const deck = readFileSync(new URL("../../../examples/texcast/revolutions/revolutions.tex", import.meta.url), "utf8");
  const given = Object.fromEntries(deck.match(/params=\{([^}]*)\}/)[1].split(",").map((it) => it.trim().split("=")));
  assert.deepEqual(Object.fromEntries(Object.entries(given).filter(([k]) => k !== "time" && k !== "film").map(([k, v]) => [k, typeof OWN[k] === "number" ? Number(v) : v])), OWN);
  assert.equal(given.film, "quantum-revolutions.mp4");
  assert.deepEqual([0, ...Array.from(deck.matchAll(/time=([\d.]+),ease=linear/g), ([, v]) => Number(v))], RESTS);
  for (const [, step, name] of deck.matchAll(/\\Knob\{(\d)\}\{.*\}\{(\w+)\}/g)) assert.ok(name in OWN && Number(step) <= RESTS.length, name);
  // Each scene has its name and its best moment, and there every slider of the scene does something
  assert.deepEqual([LABS.length, NAMES.length, MOMENTS.length], [RESTS.length, RESTS.length, RESTS.length]);
  const knobs = Array.from(deck.matchAll(/\\Knob\{(\d)\}\{.*\}\{(\w+)\}/g), ([, step, name]) => `${name} ${step}`);
  for (const [name, steps] of Object.entries(SHOWS)) for (const [step, [a, b]] of Object.entries(steps)) {
    assert.ok(knobs.includes(`${name} ${step}`), `${name} on step ${step}`);
    assert.ok(RESTS[step - 2] <= a && a < MOMENTS[step - 1] && MOMENTS[step - 1] < b && b <= RESTS[step - 1], `${name} on step ${step}`);
  }
  // From end to end of each window, and at the moment, the two ends of the slider give two pictures
  const ends = Object.fromEntries(Array.from(deck.matchAll(/\\Knob\{(\d)\}\{(.*)\}\{(\w+)\}/g), ([, step, given, name]) => {
    const between = given.match(/min=([-\d.]+),max=([\d.]+)/);
    return [`${name} ${step}`, between ? [Number(between[1]), Number(between[2])] : ["whole", "cut"]];
  }));
  for (const [name, steps] of Object.entries(SHOWS)) for (const [step, [a, b]] of Object.entries(steps)) for (const t of [a, MOMENTS[step - 1], b]) {
    const [one, other] = ends[`${name} ${step}`].map((v) => picture(sceneAt(t, {}, { ...OWN, [name]: v })));
    assert.notEqual(one, other, `${name} at ${t}`);
    assert.equal(one, picture(sceneAt(t, {}, { ...OWN, [name]: ends[`${name} ${step}`][0] })), `${name} at ${t}, drawn twice`);
  }
  for (const [, step, a, b] of deck.matchAll(/\\Clock\{(\d)\}\{([\d.]+)\}\{([\d.]+)\}/g)) assert.ok(a <= MOMENTS[step - 1] && MOMENTS[step - 1] <= b, `the time slider of step ${step}`);
  for (const lab of LABS.slice(1)) assert.ok(existsSync(new URL(`../../../demos/${lab[0]}.js`, import.meta.url)), lab[0]);
  for (const [t, own] of [[3, { separation: 12 }], [7, { levels: 9, clock: 3 }], [10.8, { looks: 7 }], [14, { pairs: 50, turned: 20 }], [17, { quanta: 5, mass: 2 }], [20, { twist: -1.5 }], [27, { quality: 60, line: "cut" }], [33, {}]]) {
    const scene = sceneAt(t, {}, { ...OWN, ...own });
    for (const list of [scene.points, scene.boxes, scene.glass]) for (const it of list) assert.ok(it.every(Number.isFinite), `at ${t}`);
    if (own.looks) assert.equal(scene.dots.count, 7);
  }
  // The name of the local theories' band stays off the curve, wherever the sandbox brings it, and where the film has it with the film's own pairs
  const band = (own) => sceneAt(14, {}, { ...OWN, ...own }).flat;
  assert.ok(Math.abs(band({}).region[1] - (band({}).local[1] + 69) / 2) < 1e-9);
  for (const own of [{ pairs: 0 }, { pairs: 30 }, { pairs: 60 }, { turned: -90 }, { turned: 54 }]) {
    const { region, local, quantum } = band(own);
    const { S } = film.bellTest({ quality: (own.pairs ?? 100) / 100, turn: own.turned ?? 0 });
    const y = local[1] + ((2 - S) * (local[1] - quantum[1])) / (2 * Math.SQRT2 - 2);
    assert.ok(Math.abs(region[1] - y) > 2.5 && region[1] > local[1] && y < 69.5, `${JSON.stringify(own)}: name at ${region[1]}, curve at ${y}`);
  }
  // Words and flashes belong to the looks that were made
  assert.equal(sceneAt(10.5, {}, { ...OWN, looks: 1 }).flat.looks[2], 0);
  assert.equal(sceneAt(10.5).flat.looks[2], 1);
  assert.deepEqual([sceneAt(9.42, {}, { ...OWN, looks: 1 })].map(({ dots, points }) => [dots.count, points.length]), [[1, 0]]);
  // However the camera is turned, no dot is drawn before one that is further from it
  for (const turn of [[0, 0], [-1.5, 0.3], [2.4, 0.1]]) {
    const { dots: { data, count }, look } = sceneAt(10.5, {}, OWN, turn);
    assert.equal(count, 30000);
    const { eye } = camera({ ...look, aspect: 16 / 9 });
    const back = [Math.sin(look.yaw) * Math.cos(look.pitch), -Math.cos(look.yaw) * Math.cos(look.pitch), Math.sin(look.pitch)];
    const nearer = Array.from({ length: count }, (_, i) => back.reduce((s, v, d) => s + v * (data[8 * i + d] - eye[d]), 0));
    const fine = (Math.max(...nearer) - Math.min(...nearer)) / 65535; // two dots this close in depth may be in either order
    for (let i = 1; i < nearer.length; i++) assert.ok(nearer[i] >= nearer[i - 1] - 1.01 * fine - 1e-5, `turned by ${turn}, dot ${i}`);
  }
});

test("every moment of the film can be drawn, forwards and backwards, and the deck runs to its end", () => {
  const keep = {};
  const seen = new Set();
  for (let t = TIMES.at(-1); t >= 0; t -= 0.35) {
    const scene = sceneAt(t, keep);
    for (const list of [scene.points, scene.boxes, scene.glass]) for (const it of list) assert.ok(it.length === 8 && it.every(Number.isFinite), `at ${t}`);
    if (scene.cloud) assert.ok([...scene.cloud.mixture.flat(), ...scene.cloud.box.from, ...scene.cloud.box.size].every(Number.isFinite) && scene.cloud.mixture.length === 24, `at ${t}`);
    if (scene.dots) assert.ok(scene.dots.data.subarray(0, 8 * scene.dots.count).every(Number.isFinite), `at ${t}`);
    if (scene.sheet) assert.ok(scene.sheet.data.length === 4 * scene.sheet.nx * scene.sheet.ny && scene.sheet.data.every(Number.isFinite), `at ${t}`);
    for (const [name, it] of Object.entries({ ...scene.anchors, ...scene.flat })) {
      assert.ok(it.every(Number.isFinite), name);
      seen.add(name);
    }
  }
  const deck = readFileSync(new URL("../../../examples/texcast/revolutions/revolutions.tex", import.meta.url), "utf8");
  for (const [, name] of deck.matchAll(/\\Tag(?:\[\w+\])?\{(\w+)\}/g)) assert.ok(seen.has(name), `the deck labels ${name}`);
  for (let n = 1; n <= 24; n++) assert.ok(seen.has(`n${n}`) && deck.includes(`${n}/${(n * (n + 1) * (2 * n + 1)) / 6}/state`), `level ${n}`);
  // The clock of the deck runs evenly: each step lasts as long as it moves the time on.
  let last = 0;
  for (const [, time, seconds] of deck.matchAll(/time=([\d.]+),ease=linear,duration=([\d.]+)/g)) {
    near(time - last, Number(seconds), 0.1001);
    last = Number(time);
  }
  assert.equal(last, TIMES.at(-1));
});

test("two quick jumps in a video from a server that cannot jump fetch it once, and the last one counts", async () => {
  /** A video that can go nowhere until it has the whole file. */
  class Video extends EventTarget {
    paused = true;
    readyState = 1;
    currentTime = 0;
    duration = 29.94;
    end = 0;
    get seekable() {
      return { length: 1, end: () => this.end };
    }
    set src(url) {
      this.address = url;
      this.paused = true;
      this.end = this.duration;
      this.currentTime = 0;
      queueMicrotask(() => this.dispatchEvent(new Event("loadedmetadata")));
    }
    async play() {
      this.paused = false;
    }
  }
  const start = () => {
    const video = new Video();
    const seen = { fetched: 0, made: 0, revoked: 0 };
    const waiting = [];
    const get = () => new Promise((resolve, reject) => {
      seen.fetched++;
      waiting.push({ arrive: () => resolve({ ok: true, blob: async () => "film" }), fail: () => reject(new Error("no network")), miss: () => resolve({ ok: false, status: 404, blob: async () => "Not found" }) });
    });
    const urls = { createObjectURL: () => `blob:${++seen.made}`, revokeObjectURL: () => seen.revoked++ };
    return { video, seen, waiting, jump: jumps(video, "film.mp4", { get, urls }) };
  };
  const a = start();
  const both = [a.jump.to(2.6), a.jump.to(7.7)];
  assert.equal(a.jump.at(), 7.7, "the next button counts from where the video is going");
  a.waiting.forEach((it) => it.arrive());
  await Promise.all(both);
  assert.deepEqual([a.video.currentTime, a.jump.at(), a.seen.fetched, a.seen.made, a.video.paused], [7.7, 7.7, 1, 1, true]);
  await a.jump.to(20);
  assert.deepEqual([a.video.currentTime, a.seen.fetched], [20, 1]);
  a.jump.stop();
  assert.equal(a.seen.revoked, 1);
  // Three presses of the next button in a row go three scenes on, whether it plays or stands
  for (const paused of [true, false]) {
    const e = start();
    e.video.currentTime = 2.6;
    e.video.paused = paused;
    const presses = [1, 2, 3].map(() => e.jump.to(secondOf(stepAt(e.jump.at()) + 1, !paused)));
    e.waiting[0].arrive();
    await Promise.all(presses);
    assert.deepEqual([stepAt(e.video.currentTime), e.video.paused, e.seen.fetched], [5, paused, 1]);
  }
  for (const playing of [true, false]) for (let step = 2; step <= RESTS.length; step++) assert.equal(stepAt(secondOf(step, playing)), step);
  // Paused while the file was on its way: it stays paused. Playing: it plays on
  for (const paused of [true, false]) {
    const b = start();
    b.video.paused = false;
    const done = b.jump.to(11);
    b.video.paused = paused;
    b.waiting[0].arrive();
    await done;
    assert.deepEqual([b.video.currentTime, b.video.paused], [11, paused]);
  }
  // Left while the file was on its way: nothing of it is used
  const c = start();
  const left = c.jump.to(11);
  c.jump.stop();
  c.waiting[0].arrive();
  await left;
  assert.deepEqual([c.video.currentTime, c.video.address, c.seen.made], [0, undefined, 0]);
  // No network: it stays where it is, and the next jump tries again
  const d = start();
  const lost = d.jump.to(11);
  d.waiting[0].fail();
  await lost;
  assert.deepEqual([d.video.currentTime, d.jump.at()], [0, 0]);
  const missed = d.jump.to(11);
  d.waiting[1].miss();
  await missed;
  assert.deepEqual([d.video.currentTime, d.video.address, d.seen.made], [0, undefined, 0], "an error page is no film");
  const again = d.jump.to(15);
  d.waiting[2].arrive();
  await again;
  assert.equal(d.video.currentTime, 15);
  // The first can be reached at once and the next one can't, or the other way round
  for (const [one, other, fetched] of [[2.6, 7.7, 1], [7.7, 2.6, 1]]) {
    const g = start();
    g.video.end = 4;
    const mixed = [g.jump.to(one), g.jump.to(other)];
    assert.equal(g.jump.at(), other);
    g.waiting.forEach((it) => it.arrive());
    await Promise.all(mixed);
    assert.deepEqual([g.video.currentTime, g.jump.at(), g.seen.fetched], [other, other, fetched]);
  }
  // Before its length is known nobody can tell what the server can do, so nothing is fetched until then
  const f = start();
  f.video.readyState = 0;
  const early = [f.jump.to(2.6), f.jump.to(7.7)];
  await Promise.resolve();
  assert.equal(f.seen.fetched, 0);
  [f.video.readyState, f.video.end] = [1, f.video.duration];
  f.video.dispatchEvent(new Event("loadedmetadata"));
  await Promise.all(early);
  assert.deepEqual([f.video.currentTime, f.seen.fetched], [7.7, 0]);
});

test("someone who comes from the front page goes on at the second that its film was at", () => {
  assert.equal(entrance(""), null);
  assert.equal(entrance("?theme=dark"), null);
  assert.equal(entrance("?t=here"), null);
  assert.equal(entrance("?t=7.4"), 7.4);
  assert.equal(entrance("?x=1&t=28.5"), 28.5);
  for (const t of ["0", "0.3", "-4", "29.9", "30", "1e9", "Infinity"]) assert.equal(entrance(`?t=${t}`), MOMENTS[1], `${t}: hardly begun or over, so the first scene`);
});

test("the sliders stand where they leave the larger picture", () => {
  for (const [width, height, place] of [[1022, 850, "under"], [1440, 900, "under"], [1280, 720, "under"], [2560, 1080, "beside"], [844, 390, "beside"], [667, 375, "beside"], [390, 844, "under"], [768, 1024, "under"]])
    assert.equal(placeOf(width, height), place, `${width} × ${height}`);
  // The panel has two rows of two, or four rows. Time and zoom are in every scene, so each has room for two of its own
  const deck = readFileSync(new URL("../../../examples/texcast/revolutions/revolutions.tex", import.meta.url), "utf8");
  const own = [...deck.matchAll(/^ .*?\\Knob\{(\d)\}/gm)].map((it) => it[1]);
  for (const step of new Set(own)) assert.ok(own.filter((it) => it === step).length <= 2, `step ${step}`);
  assert.equal(new Set(own).size, RESTS.length - 1);
});

test("the film has its buttons wherever people look at it, whatever they chose for TeXCast's own", () => {
  const bar = { deck: ["motion", "explore"], list: ["motion", "explore"] };
  const site = "https://tonyxtyan.github.io/QMKit/revolutions/?t=9.08";
  assert.equal(attended(bar, site, true), true);
  assert.equal(attended({ ...bar, list: [] }, site, true), true, "a choice of no buttons, kept in the browser from another deck on the site");
  assert.equal(attended({ ...bar, list: [] }, "file:///deck/revolutions.html"), true);
  assert.equal(attended(bar, undefined), true);
  assert.equal(attended({ ...bar, list: [] }, "http://localhost:4000/revolutions.html?dark=off&controls=none#revolutions.2"), false, "TeXCast films it");
  assert.equal(attended({ deck: [], list: [] }, "file:///deck/revolutions.html"), false, "the deck itself asks for none");
  assert.equal(attended(undefined, site), false, "a still or a PDF");
});
