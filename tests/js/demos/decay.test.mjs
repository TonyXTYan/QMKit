// States that fade: the solver behind the cat state and the qubit demos against closed forms and against a general one, and their pictures.
//
//     node tests/js/demos/decay.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import * as qm from "../../../js/qmkit.js";
import { startOf } from "../../../demos/cat.js";
import { Decay, average, matrix, oscillatorJumps, pure, purity, qubitJumps, trace } from "../../../demos/parts/decay.js";
import { controls, mount, run } from "../../../demos/index.js";
import { PlaneMap, SpinMap, levelsAt, meanOver, oscillator, spinState, superpose } from "../../../demos/parts/phase-space.js";
import { arrowOf, startOf as qubitsOf } from "../../../demos/qubit-decoherence.js";
import { CAT, CatState } from "../../../demos/parts/sim.js";

const near = (a, b, tol, what = "") => assert.ok(Math.abs(a - b) <= tol, `${what} ${a} is not ${b} to ${tol}`);
const apart = (a, b) => a.reduce((most, v, i) => Math.max(most, Math.abs(v - b[i])), 0);
const mean = (rho) => average(rho, (n) => n);
const parity = (rho) => average(rho, (n) => (n % 2 ? -1 : 1));

/** dρ/dt with whole matrices, nothing taken for granted, and Taylor's series in time: slow and plain. */
function general(rho, jumps, t) {
  const { n } = rho;
  const Ls = jumps.map(({ step, size }) => {
    const L = new Float64Array(n * n);
    for (let i = 0; i < n; i++) if (i + step >= 0 && i + step < n) L[(i + step) * n + i] = size(i);
    return L;
  });
  const times = (A, B) => {
    const out = new Float64Array(n * n);
    for (let i = 0; i < n; i++) for (let k = 0; k < n; k++) if (A[i * n + k]) for (let j = 0; j < n; j++) out[i * n + j] += A[i * n + k] * B[k * n + j];
    return out;
  };
  const turned = (A) => A.map((_, q) => A[(q % n) * n + Math.floor(q / n)]);
  const pairs = Ls.map((L) => [L, turned(L), times(turned(L), L)]);
  const rate = (R) => {
    const out = new Float64Array(n * n);
    for (const [L, Lt, LL] of pairs) {
      const [a, b, c] = [times(times(L, R), Lt), times(LL, R), times(R, LL)];
      for (let q = 0; q < n * n; q++) out[q] += a[q] - (b[q] + c[q]) / 2;
    }
    return out;
  };
  const size = pairs.reduce((sum, [, , LL]) => sum + 2 * Math.max(...LL), 0);
  const steps = Math.max(1, Math.ceil(size * t));
  const go = (part) => {
    let R = part;
    for (let s = 0; s < steps; s++) {
      let term = R;
      const next = R.slice();
      for (let k = 1; k <= 18; k++) {
        term = rate(term).map((v) => (v * t) / steps / k);
        for (let q = 0; q < n * n; q++) next[q] += term[q];
      }
      R = next;
    }
    return R;
  };
  return { n, re: go(rho.re), im: go(rho.im) }; // the operators are real, so the two parts keep apart
}
/** A density matrix with every element in use. */
function anyState(n) {
  const out = matrix(n);
  for (const [share, a, b] of [[0.6, 1.3, 0.7], [0.4, 0.4, 2.1]]) {
    const psi = superpose([[1, 0, { re: Float64Array.from({ length: n }, (_, i) => Math.cos(a * i * i + b)), im: Float64Array.from({ length: n }, (_, i) => Math.sin(b * i + a)) }]]);
    const { re, im } = pure(psi);
    for (let q = 0; q < n * n; q++) {
      out.re[q] += share * re[q];
      out.im[q] += share * im[q];
    }
  }
  return out;
}
/** The least eigenvalue is above −slack: ρ + slack has a Cholesky factor. */
function positive({ n, re, im }, slack = 1e-8) {
  const [a, b] = [re.slice(), im.slice()];
  for (let j = 0; j < n; j++) {
    let d = a[j * n + j] + slack;
    for (let k = 0; k < j; k++) d -= a[j * n + k] ** 2 + b[j * n + k] ** 2;
    if (!(d > 0)) return false;
    const root = Math.sqrt(d);
    for (let i = j + 1; i < n; i++) {
      let [x, y] = [a[i * n + j], b[i * n + j]];
      for (let k = 0; k < j; k++) {
        x -= a[i * n + k] * a[j * n + k] + b[i * n + k] * b[j * n + k];
        y -= b[i * n + k] * a[j * n + k] - a[i * n + k] * b[j * n + k];
      }
      a[i * n + j] = x / root;
      b[i * n + j] = y / root;
    }
  }
  return true;
}

const KINDS = { one: { one: 0.4 }, warm: { one: 0.4, warmth: 1.5 }, two: { two: 0.1 }, three: { three: 0.02 }, phase: { phase: 0.5 }, all: { one: 0.3, warmth: 0.5, two: 0.05, three: 0.01, phase: 0.2 } };
const QUBITS = { phase: { phase: 0.3 }, relax: { relax: 0.2 }, warm: { relax: 0.2, warmth: 0.7 }, turns: { turns: 0.15 }, all: { phase: 0.1, relax: 0.1, warmth: 0.4, turns: 0.1 } };

// --- the solver -----------------------------------------------------------------------------------------------------------------
test("every disturbance, alone and together, does what the whole Lindblad equation does", () => {
  const rho = anyState(9);
  for (const [name, jumps] of [...Object.entries(KINDS).map(([k, v]) => [k, oscillatorJumps(v)]), ...Object.entries(QUBITS).map(([k, v]) => [`qubits, ${k}`, qubitJumps(8, v)])]) {
    const decay = new Decay(9, jumps);
    for (const t of [0.05, 1.3]) {
      const [a, b] = [decay.after(rho, t), general(rho, jumps, t)];
      assert.ok(Math.max(apart(a.re, b.re), apart(a.im, b.im)) < 2e-9, `${name} at ${t}`);
    }
  }
});
test("random turns are J_x, J_y and J_z alike, written out", () => {
  // Σ J ρ J for x and y, from their own matrices, is ½ (J₊ ρ J₋ + J₋ ρ J₊), so the three together leave the state of no knowledge alone
  // and shrink the average arrow at the rate l(l+1)/2 = 1.
  const n = 6;
  const flat = matrix(n + 1);
  for (let i = 0; i <= n; i++) flat.re[i * (n + 2)] = 1 / (n + 1);
  const decay = new Decay(n + 1, qubitJumps(n, { turns: 0.3 }));
  assert.ok(apart(decay.after(flat, 2).re, flat.re) < 1e-9);
  const start = pure(spinState.coherent(n, 1.1, 0.7));
  const [a, b] = [arrowOf(start), arrowOf(decay.after(start, 2))];
  a.forEach((v, i) => near(b[i], v * Math.exp(-0.6), 1e-9));
});
test("it keeps the trace and stays a possible state, soon and late, with many levels", () => {
  const start = pure(startOf({ state: "cat", alpha: 3, phase: 90 }));
  for (const [name, rates] of Object.entries(KINDS)) {
    const decay = new Decay(start.n, oscillatorJumps(rates));
    for (const t of [1e-3, 0.5, 40]) {
      const rho = decay.after(start, t);
      near(trace(rho), trace(start), 1e-8, `${name} at ${t}:`);
      assert.ok(positive(rho), `${name} at ${t} has no negative chance`);
    }
  }
  assert.ok(!positive({ n: 2, re: Float64Array.of(1.1, 0, 0, -0.1), im: new Float64Array(4) }), "the check can fail");
});

// --- an oscillator, against closed forms ----------------------------------------------------------------------------------------------
test("one-body loss: a cat follows the library's closed form, a coherent state stays one, and a number falls by the binomial law", () => {
  const plane = new PlaneMap({ reach: 7.2, points: 60 });
  for (const phase of [0, 90, 180]) {
    const rho = new Decay(48, oscillatorJumps({ one: 0.3 })).after(pure(superpose([
      [1, 0, oscillator.coherent(48, 2.4)], [Math.cos((phase * Math.PI) / 180), Math.sin((phase * Math.PI) / 180), oscillator.coherent(48, 2.4, Math.PI)]])), 0.7);
    const cat = qm.phaseSpace.cat({ alpha: 2.4, phase: (phase * Math.PI) / 180, kappa: 0.3 });
    near(purity(rho), cat.purity(0.7), 1e-8);
    near(mean(rho), cat.meanN(0.7), 1e-7);
    const W = cat.wigner(plane.x, plane.x, 0.7).map((v) => Math.PI * v);
    assert.ok(apart(plane.wigner(rho, 0.7), W) < 5e-5, `the picture, at ${phase}°`);
  }
  const glided = new Decay(40, oscillatorJumps({ one: 0.5 })).after(pure(oscillator.coherent(40, 2)), 1.2);
  assert.ok(apart(glided.re, pure(oscillator.coherent(40, 2 * Math.exp(-0.3))).re) < 1e-9);
  const [n, left] = [7, Math.exp(-0.5 * 1.2)];
  const fallen = new Decay(8, oscillatorJumps({ one: 0.5 })).after(pure(oscillator.fock(8, n)), 1.2);
  let ways = 1;
  for (let k = 0; k <= n; k++) {
    near(fallen.re[k * 9], ways * left ** k * (1 - left) ** (n - k), 1e-9);
    ways *= (n - k) / (k + 1);
  }
});
test("warm surroundings: the thermal state in the end, and a squeezed state stays Gaussian on the way", () => {
  const warmth = 0.8;
  const decay = new Decay(60, oscillatorJumps({ one: 1, warmth }));
  const end = decay.after(pure(oscillator.fock(60, 3)), 60);
  for (let k = 0; k < 12; k++) near(end.re[k * 61], (warmth / (1 + warmth)) ** k / (1 + warmth), 1e-9);
  const r = 0.6;
  const rho = decay.after(pure(oscillator.squeezed(60, r)), 0.5);
  const [keep, noise] = [Math.exp(-0.5), (2 * warmth + 1) * (1 - Math.exp(-0.5))];
  const [vx, vp] = [Math.exp(-2 * r), Math.exp(2 * r)].map((v) => (v * keep + noise) / 2);
  near(purity(rho), 1 / (2 * Math.sqrt(vx * vp)), 1e-8);
  near(mean(rho), (vx + vp - 1) / 2, 1e-8);
  const plane = new PlaneMap({ reach: 6, points: 41 });
  const W = plane.wigner(rho);
  let most = 0;
  plane.x.forEach((x, i) => plane.x.forEach((p, j) => (most = Math.max(most, Math.abs(W[i * 41 + j] - Math.exp(-(x * x) / (2 * vx) - (p * p) / (2 * vp)) / (2 * Math.sqrt(vx * vp)))))));
  assert.ok(most < 1e-5, `thin along x: ${most}`);
});
test("two-body loss keeps the parity, three-body loss the number modulo 3, and phase diffusion every number", () => {
  // n quanta leave k at a time at the rate κ n!/(n − k)!.
  near(new Decay(4, oscillatorJumps({ two: 0.3 })).after(pure(oscillator.fock(4, 2)), 0.9).re[2 * 5], Math.exp(-2 * 0.3 * 0.9), 1e-9);
  near(new Decay(5, oscillatorJumps({ three: 0.1 })).after(pure(oscillator.fock(5, 3)), 0.9).re[3 * 6], Math.exp(-6 * 0.1 * 0.9), 1e-9);
  const start = pure(startOf({ state: "cat", alpha: 2, phase: 90 }));
  const two = new Decay(start.n, oscillatorJumps({ two: 0.2 }));
  for (const t of [0.4, 200]) near(parity(two.after(start, t)), parity(start), 1e-8);
  for (const [phase, ends] of [[0, 0], [180, 1]]) {
    const cat = pure(startOf({ state: "cat", alpha: 2, phase }));
    near(new Decay(cat.n, oscillatorJumps({ two: 0.2 })).after(cat, 400).re[ends * (cat.n + 1)], 1, 1e-8, "an even cat ends with none and an odd one with one:");
  }
  const third = (rho, m) => average(rho, (n) => Number(n % 3 === m));
  const three = new Decay(start.n, oscillatorJumps({ three: 0.1 })).after(start, 300);
  for (const m of [0, 1, 2]) near(three.re[m * (start.n + 1)], third(start, m), 1e-8);
  const rho = new Decay(start.n, oscillatorJumps({ phase: 0.3 })).after(start, 0.8);
  for (let i = 0; i < 8; i++) for (let j = 0; j < 8; j++) near(rho.im[i * start.n + j], start.im[i * start.n + j] * Math.exp(-0.3 * 0.8 * (i - j) ** 2 / 2), 1e-14);
  const fock = pure(oscillator.fock(6, 4));
  assert.ok(apart(new Decay(6, oscillatorJumps({ phase: 1 })).after(fock, 5).re, fock.re) < 1e-15, "a number state has no phase to lose");
});

// --- the pictures ---------------------------------------------------------------------------------------------------------------------
test("the map of the plane is the library's Wigner function, and holds the norm, the purity and the parity", () => {
  const points = 61;
  const plane = new PlaneMap({ reach: 6, points });
  for (const state of ["cat", "coherent", "squeezed", "fock", "star", "compass"]) {
    const psi = startOf({ state, alpha: 1.6, phase: 90, squeeze: 6, quanta: 5 });
    near(psi.re.reduce((sum, v, i) => sum + v * v + psi.im[i] ** 2, 0), 1, 1e-8, state);
    const rho = pure(psi);
    const W = plane.wigner(rho, 0.4);
    // By its definition, πW(x, p) = ∫ ψ*(x + y) ψ(x − y) e^{2ipy} dy, at some points.
    const at = (x) => {
      const levels = levelsAt(x, psi.re.length);
      let [a, b] = [0, 0];
      levels.forEach((v, k) => {
        a += v * (psi.re[k] * Math.cos(0.4 * k) + psi.im[k] * Math.sin(0.4 * k));
        b += v * (psi.im[k] * Math.cos(0.4 * k) - psi.re[k] * Math.sin(0.4 * k));
      });
      return [a, b];
    };
    for (const [i, j] of [[30, 30], [22, 37], [41, 25], [35, 44], [12, 20]]) {
      let sum = 0;
      for (let y = -9; y <= 9; y += 0.05) {
        const [[a, b], [c, d]] = [at(plane.x[i] + y), at(plane.x[i] - y)];
        sum += 0.05 * ((a * c + b * d) * Math.cos(2 * plane.x[j] * y) - (a * d - b * c) * Math.sin(2 * plane.x[j] * y));
      }
      near(W[i * points + j], sum, 2e-5, `${state} at ${plane.x[i].toFixed(1)}, ${plane.x[j].toFixed(1)}:`);
    }
    const dA = plane.grid.dx * plane.grid.dy;
    near((W.reduce((s, v) => s + v, 0) * dA) / Math.PI, 1, 2e-4, `${state}, norm`);
    near((2 * W.reduce((s, v) => s + v * v, 0) * dA) / Math.PI, 1, 2e-4, `${state}, purity`);
    near(W[30 * points + 30], parity(rho), 1e-9, `${state}, the middle is the parity:`);
  }
});
test("the map of the ball takes a mixture as the mixture of its maps, and shows a coherent state where it points", () => {
  const n = 10;
  const map = new SpinMap(n);
  const [a, b] = [spinState.coherent(n, 1, 2), spinState.dicke(n, 3)];
  const [A, B] = [map.wigner(a), map.wigner(b)];
  const mixed = matrix(n + 1);
  const [ra, rb] = [pure(a), pure(b)];
  for (const part of ["re", "im"]) mixed[part].forEach((_, q) => (mixed[part][q] = 0.3 * ra[part][q] + 0.7 * rb[part][q]));
  assert.ok(apart(map.wigner(mixed), A.map((v, q) => 0.3 * v + 0.7 * B[q])) < 1e-6);
  near(meanOver(map.wigner(mixed), (v) => v) * (n + 1), 1, 1e-6);
  near(meanOver(map.wigner(mixed), (v) => v * v) * (n + 1), purity(mixed), 1e-6);
  const top = A.indexOf(Math.max(...A));
  near((Math.floor(top / 128) * Math.PI) / 64, 1, 0.03);
  near(((top % 128) * Math.PI) / 64, 2, 0.03);
  const arrow = arrowOf(ra);
  [Math.sin(1) * Math.cos(2), Math.sin(1) * Math.sin(2), Math.cos(1)].forEach((v, i) => near(arrow[i], v, 1e-12));
});

// --- the demos ------------------------------------------------------------------------------------------------------------------------
test("the cat demo starts as it always did, from the closed form, and other settings meet it where they are the same thing", () => {
  const it = run("cat", {}, { seed: 1 });
  it.seek(1.3);
  assert.deepEqual(it.frame.data, new CatState({ alpha: 2.4, phase: 0, loss: 0.04 }).at(1.3).data);
  assert.deepEqual(Object.keys(it.params).filter((k) => ["alpha", "loss", "phase", "watch"].includes(k)), ["alpha", "loss", "phase", "watch"]);
  const same = run("cat", { decay: "mix", warmth: 0, pairs: 0, triples: 0, jitter: 0 }, { seed: 1 });
  same.seek(1.3);
  assert.ok(apart(same.frame.data, it.frame.data) < 1e-4);
  near(same.readings.purity, it.readings.purity, 1e-7);
  near(same.readings.energy, it.readings.energy, 1e-7);
});
test("a rate that belongs to another disturbance does nothing, and each of its own does", () => {
  const read = (params) => {
    const it = run("cat", params, { seed: 1 });
    it.seek(2);
    return it.readings.purity;
  };
  assert.equal(read({ decay: "two", loss: 30, jitter: 1 }), read({ decay: "two" }));
  for (const [decay, name, value] of [["one", "loss", 20], ["warm", "warmth", 2], ["two", "pairs", 0.1], ["three", "triples", 0.02], ["phase", "jitter", 1]]) {
    for (const how of [decay, "mix"]) {
      const params = { state: "star", decay: how };
      assert.ok(Math.abs(read(params) - read({ ...params, [name]: value })) > 1e-3, `${name} with ${how}`);
    }
  }
});
test("πħW fits the map for every state and disturbance, at the ends of the sliders too", () => {
  for (const params of [{ state: "squeezed", squeeze: 10 }, { state: "fock", quanta: 12 }, { state: "compass", alpha: 3 }, { state: "star", quanta: 12 }]) {
    for (const decay of ["warm", "mix"]) {
      const it = run("cat", { ...params, decay, warmth: 2, loss: 30 }, { seed: 1 });
      for (const t of [0.12, 1, 8]) {
        it.seek(t);
        const { data, grid } = it.frame;
        let sum = 0;
        for (let q = 0; q < data.length; q += 2) sum += data[q];
        near((sum * grid.dx * grid.dy) / Math.PI, 1, 3e-3, `${JSON.stringify(params)}, ${decay}, at ${t}:`);
      }
    }
  }
  assert.equal(CAT.turns, 8);
});
test("one qubit has the textbook's T₁ and T₂", () => {
  const params = { qubits: 1, state: "coherent", polar: 90, decay: "mix", dephase: 0.4, relax: 0.2, warmth: 0.5, shake: 0.1, watch: "riding" };
  const it = run("qubit-decoherence", params, { seed: 1 });
  const { t1, t2 } = it.readings;
  near(1 / t1, 0.2 * 2 + 0.1, 1e-12);
  near(1 / t2, 0.4 / 2 + 0.4 / 2 + 0.1, 1e-12);
  it.seek(1.7);
  near(it.readings.x, Math.exp(-1.7 / t2), 1e-9);
  const rest = 0.2 / 0.5; // where up and down balance: (Γ(n̄+1) − Γn̄) T₁
  near(it.readings.z, rest * (1 - Math.exp(-1.7 / t1)), 1e-9);
});
test("a cat of n qubits loses its stripes n² times as fast, and depolarising takes the finest detail at n(n+1)/2", () => {
  for (const n of [1, 5, 12]) {
    const it = run("qubit-decoherence", { qubits: n, dephase: 0.02 }, { seed: 1 });
    it.seek(1.5);
    near(it.readings.coherence, Math.exp((-0.02 * n * n * 1.5) / 2), 1e-9);
    it.set({ decay: "turns", shake: 0.03 });
    it.seek(1.5);
    near(it.readings.coherence, Math.exp((-0.03 * n * (n + 1) * 1.5) / 2), 1e-9);
  }
});
test("what remains of a superposition starts at 1, falls but for a ripple of 2%, and is 0 once every qubit is in 0", () => {
  for (const axis of ["poles", "equator"]) {
    for (const n of [2, 3, 8]) {
      for (const [decay, rate] of [["relax", { relax: 0.4 }], ["phase", { dephase: 0.4 }], ["turns", { shake: 0.4 }]]) {
        const it = run("qubit-decoherence", { qubits: n, axis, decay, ...rate, span: 60 }, { seed: 1 });
        near(it.readings.coherence, 1, 1e-12, `${axis} ${n}`);
        let last = 1;
        for (let t = 0.1; t < 60; t *= 1.5) {
          it.seek(t);
          assert.ok(it.readings.coherence < last + 0.02, `${axis} ${n} ${decay} ${t}`);
          last = it.readings.coherence;
        }
        it.seek(60);
        near(it.readings.coherence, 0, 1e-4, `${axis} ${n} ${decay}`);
      }
    }
  }
  assert.equal(run("qubit-decoherence", { qubits: 1, axis: "equator" }).readings.coherence, null, "one qubit that points both ways along x is simply 0");
  const { demo, frame, params } = run("qubit-decoherence", { axis: "equator" });
  assert.deepEqual(demo.tell(frame, params).figure, ["100.0%", "of the superposition remaining"]);
});
test("relaxation ends with every qubit in 0, or in the balance that warm surroundings set, and a Dicke state has no phase to lose", () => {
  const n = 9;
  const start = pure(spinState.coherent(n, 2.5));
  near(new Decay(n + 1, qubitJumps(n, { relax: 0.3 })).after(start, 200).re[0], 1, 1e-8);
  const warm = new Decay(n + 1, qubitJumps(n, { relax: 0.3, warmth: 0.6 })).after(start, 400);
  for (let k = 0; k < n; k++) near(warm.re[(k + 1) * (n + 2)] / warm.re[k * (n + 2)], 0.6 / 1.6, 1e-5);
  const dicke = run("qubit-decoherence", { state: "dicke", dephase: 1 }, { seed: 1 });
  dicke.seek(8);
  near(dicke.readings.purity, 1, 1e-12);
});
test("spin-squeezed qubits are quiet along the equator, as quiet as the library's closed form", () => {
  const n = 20;
  const psi = qubitsOf({ state: "squeezed", qubits: n });
  // ⟨J_y²⟩ from the state itself: J_y = (J₊ − J₋)/2i, and ⟨J_y⟩ = 0 here.
  let square = 0;
  for (let k = 0; k <= n; k++) {
    const [up, down] = [Math.sqrt((k + 1) * (n - k)), Math.sqrt(k * (n - k + 1))];
    square += ((up * (psi.re[k + 1] ?? 0) - down * (psi.re[k - 1] ?? 0)) / 2) ** 2 + ((up * (psi.im[k + 1] ?? 0) - down * (psi.im[k - 1] ?? 0)) / 2) ** 2;
  }
  let least = Infinity;
  for (let a = 0; a < 1; a += 1e-3) least = Math.min(least, qm.spin.twist({ n, angle: a }).wineland);
  const arrow = arrowOf(pure(psi));
  near(arrow[1], 0, 1e-12);
  near(square / (n / 4) / arrow[0] ** 2, least, 1e-4);
});
test("the results along x add up to one, and turn round with the qubits", () => {
  for (const params of [{ qubits: 6 }, { qubits: 1 }, { state: "coherent", qubits: 7 }]) {
    const it = run("qubit-decoherence", { ...params, dephase: 0 }, { seed: 1 });
    near(it.frame.chances.reduce((a, b) => a + b), 1, 1e-10);
    if (params.state === "coherent") near(it.frame.chances[0], 1, 1e-10, "all along +x");
    if (params.qubits === 6) for (const k of [1, 3, 5]) near(it.frame.chances[k], 0, 1e-12, "an even cat is only ever found even");
    it.seek(0.5);
    if (params.state === "coherent") near(it.frame.chances[7], 1, 1e-10, "half a turn later, all along −x");
  }
});
test("the panel shows the controls that count for what is chosen, and no others", async () => {
  parse('<body><div id="a"></div><div id="p"></div></body>');
  const view = mount($("a"), "cat", { seed: 1, time: 0.1 });
  const form = controls(view, $("p"));
  const settled = async () => {
    settle([$("a")]);
    await pass(4);
  };
  await settled();
  const ordinary = Object.keys(view.demo.params).filter((name) => !view.demo.params[name].advanced); // the others are in the advanced part
  const seen = () => ordinary.filter((name, i) => !form.children[i].hidden).join(" ");
  assert.equal(seen(), "state alpha decay loss phase watch");
  view.set({ state: "fock", decay: "phase" });
  await settled();
  assert.equal(seen(), "state quanta decay jitter watch");
  view.set({ state: "squeezed", decay: "mix" });
  await settled();
  assert.equal(seen(), "state squeeze decay loss warmth pairs triples jitter watch");
  assert.match(view.caption, /squeezed below.*act together/);
  view.destroy();
});
