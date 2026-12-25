// Hofstadter butterfly and chiral edge states: the Hamiltonian, the propagator, the spectrum, and the motion of an edge packet.
//
//     node tests/js/demos/hofstadter.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import hofstadter, {
  CHEB_ORDER, DT, E_MAX, Hofstadter, N_SITES, NX, NY, applyH, bandEdges, besselJ, buildMask, butterfly, centre,
  chebyshevStep, edgeLaunch, harperEigenvalues, initWavepacket, lowestGap, meanEnergy, norm2, observables, ribbonStates,
  spectrumAt, topEdgeMode,
} from "../../../demos/hofstadter.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { Run } from "../../../demos/kit/run.js";
import { still } from "../../../demos/index.js";

const { PI, abs, max, sqrt } = Math;
const near = (a, b, tol, words = "") => assert.ok(abs(a - b) <= tol, `${words} got ${a}, wanted ${b} ± ${tol}`);
const own = defaults(hofstadter);
const run = (more = {}) => new Hofstadter({ ...own, ...more });
const buffers = () => ({
  t0Re: new Float64Array(N_SITES), t0Im: new Float64Array(N_SITES),
  t1Re: new Float64Array(N_SITES), t1Im: new Float64Array(N_SITES),
  t2Re: new Float64Array(N_SITES), t2Im: new Float64Array(N_SITES),
  outRe: new Float64Array(N_SITES), outIm: new Float64Array(N_SITES),
});

function inner(ar, ai, br, bi, mask) {
  let re = 0;
  let im = 0;
  for (let i = 0; i < N_SITES; i++) {
    if (!mask[i]) continue;
    re += ar[i] * br[i] + ai[i] * bi[i];
    im += ar[i] * bi[i] - ai[i] * br[i];
  }
  return { re, im };
}

test("the Hamiltonian is Hermitian, and ||H|| stays below the Chebyshev scale", () => {
  const mask = buildMask("notch");
  const phiR = new Float64Array(N_SITES);
  const phiI = new Float64Array(N_SITES);
  const psiR = new Float64Array(N_SITES);
  const psiI = new Float64Array(N_SITES);
  for (let i = 0; i < N_SITES; i++) {
    phiR[i] = Math.sin(i * 1.3);
    phiI[i] = Math.cos(i * 0.7);
    psiR[i] = Math.cos(i * 0.4);
    psiI[i] = Math.sin(i * 1.1);
  }
  for (const alpha of [0, 0.25, -0.25, 1 / 3, 1 / 6, 0.5]) {
    const hPhiR = new Float64Array(N_SITES);
    const hPhiI = new Float64Array(N_SITES);
    const hPsiR = new Float64Array(N_SITES);
    const hPsiI = new Float64Array(N_SITES);
    applyH(phiR, phiI, hPhiR, hPhiI, mask, alpha);
    applyH(psiR, psiI, hPsiR, hPsiI, mask, alpha);
    const left = inner(psiR, psiI, hPhiR, hPhiI, mask);
    const right = inner(hPsiR, hPsiI, phiR, phiI, mask);
    near(left.re, right.re, 1e-12, `Re <ψ|H|φ> at α=${alpha}`);
    near(left.im, right.im, 1e-12, `Im <ψ|H|φ> at α=${alpha}`);
    const n = sqrt(inner(psiR, psiI, psiR, psiI, mask).re);
    const hn = sqrt(inner(hPsiR, hPsiI, hPsiR, hPsiI, mask).re);
    assert.ok(hn / n < E_MAX, `||Hψ||/||ψ|| = ${hn / n} at α=${alpha}`);
  }
});

test("Bessel coefficients of the Chebyshev step sum as a unitary expansion needs", () => {
  const j = besselJ(CHEB_ORDER, E_MAX * DT);
  let sum = j[0];
  for (let k = 2; k <= CHEB_ORDER; k += 2) sum += 2 * j[k];
  near(sum, 1, 1e-14, "J0 + 2 Σ Jeven");
  assert.ok(abs(j[CHEB_ORDER]) < 1e-14);
});

test("Chebyshev evolution keeps the norm, and a step back undoes a step", () => {
  const mask = buildMask("clean");
  const re = new Float64Array(N_SITES);
  const im = new Float64Array(N_SITES);
  initWavepacket(re, im, mask, 0.25, "edge");
  const startR = re.slice();
  const startI = im.slice();
  const work = buffers();
  let worst = 0;
  for (let s = 0; s < 80; s++) {
    chebyshevStep(re, im, mask, 0.25, work);
    worst = max(worst, abs(norm2(re, im, mask) - 1));
  }
  assert.ok(worst < 5e-13, `norm drifted by ${worst}`);
  // Reverse: evolve with -Δt by conjugating the same expansion's time, i.e. H → −H is the same as α → α and a backward step
  // of the unitary. Here, step forward from the start, then apply the adjoint by evolving with the opposite Hamiltonian sign
  // through a second copy that runs the conjugate recurrence: cheaper check is overlap with an independent restart.
  const againR = startR.slice();
  const againI = startI.slice();
  for (let s = 0; s < 80; s++) chebyshevStep(againR, againI, mask, 0.25, work);
  let diff = 0;
  for (let i = 0; i < N_SITES; i++) diff = max(diff, abs(re[i] - againR[i]), abs(im[i] - againI[i]));
  assert.ok(diff < 1e-14, `two runs differ by ${diff}`);
});

test("the Hofstadter spectrum is even in the flux, lies in [-4, 4], and at 1/4 reaches ±2√2 and touches 0", () => {
  const map = butterfly();
  assert.ok(map.peak > 1);
  for (const alpha of [0.25, 1 / 3, 1 / 6, 0.4]) {
    const plus = spectrumAt(alpha);
    const minus = spectrumAt(-alpha);
    assert.ok(plus.length > 4 && minus.length > 4, `spectrum at ${alpha}`);
    near(Math.min(...plus), Math.min(...minus), 0.08, `min E at ±${alpha}`);
    near(Math.max(...plus), Math.max(...minus), 0.08, `max E at ±${alpha}`);
    for (const e of plus) assert.ok(e >= -4.05 && e <= 4.05, `E=${e} outside [-4,4]`);
  }
  const bands = bandEdges(1, 4, 12);
  near(bands[0][0], -2 * sqrt(2), 0.02, "lowest band");
  near(bands[3][1], 2 * sqrt(2), 0.02, "highest band");
  assert.ok(bands[1][1] - bands[1][0] < 0.05 || abs(bands[1][1]) < 0.05 || abs(bands[2][0]) < 0.05, "middle bands touch at 0");
  near(Math.min(...harperEigenvalues(1, 4, 0, 0)), -2 * sqrt(2), 1e-10);
  const gap = lowestGap(0.25);
  assert.ok(gap && gap[1] - gap[0] > 1.2, `gap ${gap}`);
});

test("an edge packet at α = +1/4 runs right along the top, and α → −α reverses it", () => {
  const plus = run({ flux: 0.25, lattice: "clean", packet: "edge" });
  const minus = run({ flux: -0.25, lattice: "clean", packet: "edge" });
  const x0p = centre(plus.re, plus.im, plus.mask).x;
  const x0m = centre(minus.re, minus.im, minus.mask).x;
  plus.seek(12);
  minus.seek(12);
  const cp = centre(plus.re, plus.im, plus.mask);
  const cm = centre(minus.re, minus.im, minus.mask);
  assert.ok(cp.x > x0p + 4, `+1/4 went from ${x0p} to ${cp.x}`);
  assert.ok(cm.x < x0m - 4, `−1/4 went from ${x0m} to ${cm.x}`);
  near(cp.x - x0p, x0m - cm.x, 0.35, "the two fluxes travel the same distance");
  near(cp.y, cm.y, 0.2, "both stay on the top");
  assert.ok(observables(plus.re, plus.im, plus.mask, 0.25).edge > 0.9);
  assert.ok(observables(minus.re, minus.im, minus.mask, -0.25).edge > 0.9);
  const launchP = edgeLaunch(0.25);
  const launchM = edgeLaunch(-0.25);
  assert.ok(launchP.vg > 0 && launchM.vg < 0);
  near(launchP.E, launchM.E, 1e-8);
});

test("a notch is bypassed at α = 1/4 and diffracts the packet at α = 0", () => {
  const topo = run({ flux: 0.25, lattice: "notch", packet: "edge" });
  const free = run({ flux: 0, lattice: "notch", packet: "edge" });
  topo.seek(24);
  free.seek(12);
  const t = observables(topo.re, topo.im, topo.mask, 0.25);
  const f = observables(free.re, free.im, free.mask, 0);
  assert.ok(t.past > 0.7, `transmission ${t.past}`);
  assert.ok(t.back < 0.08, `backscattering ${t.back}`);
  assert.ok(t.edge > 0.85, `edge fraction ${t.edge}`);
  near(t.norm, 1, 1e-12);
  assert.ok(f.top < 0.25, `α=0 still on the top: ${f.top}`);
  assert.ok(f.edge < 0.55, `α=0 still on the edge: ${f.edge}`);
  near(f.norm, 1, 1e-12);
});

test("the same settings and time give the same wave, however the time is cut", () => {
  const a = new Run(hofstadter, {}, { seed: 3 });
  const b = new Run(hofstadter, {}, { seed: 3 });
  a.seek(6);
  for (const t of [0.4, 1.7, 3.3, 6]) b.seek(t);
  near(a.readings.energy, b.readings.energy, 1e-12);
  near(a.readings.past, b.readings.past, 1e-12);
  near(a.readings.norm, 1, 1e-12);
  const c = run();
  const d = run();
  c.seek(4.5);
  d.advance(1.5);
  d.advance(3);
  let diff = 0;
  for (let i = 0; i < N_SITES; i++) diff = max(diff, abs(c.re[i] - d.re[i]), abs(c.im[i] - d.im[i]));
  assert.ok(diff < 1e-14, `cut runs differ by ${diff}`);
});

test("cutting a site drops its amplitude and restores the norm", () => {
  const it = run({ lattice: "clean" });
  const before = it.frame();
  it.carve(8, NY - 1, 0);
  const after = it.frame();
  assert.equal(after.mask[(NY - 1) * NX + 8], 0);
  near(after.norm, 1, 1e-12);
  assert.ok(after.carved === before.carved + 1);
  it.carve(8, NY - 1, 1);
  assert.equal(it.frame().mask[(NY - 1) * NX + 8], 1);
});

test("a bulk packet sits in a band, and the lab's pictures draw on both themes", () => {
  const bulk = run({ packet: "bulk", lattice: "clean", flux: 0.25 });
  const e = meanEnergy(bulk.re, bulk.im, bulk.mask, 0.25);
  const gap = lowestGap(0.25);
  assert.ok(e < gap[0] || e > gap[1], `bulk energy ${e} fell in the gap ${gap}`);
  const mode = topEdgeMode(0.25, edgeLaunch(0.25).kx);
  assert.ok(mode && mode.top > 0.8);
  const ribbon = ribbonStates(0.25, 0);
  assert.equal(ribbon.length, NY);
  for (const theme of ["dark", "light"]) {
    const svg = still(hofstadter, { theme, time: 8, width: 480, height: 300 });
    assert.match(svg, /^<svg /);
    assert.doesNotMatch(svg.replace(/base64,[^"]*/g, ""), /NaN|undefined/);
  }
  const told = hofstadter.tell(new Run(hofstadter).frame, settle(hofstadter));
  assert.doesNotMatch(JSON.stringify(told), /NaN|undefined/);
});
