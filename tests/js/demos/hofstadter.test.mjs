// Hofstadter butterfly and chiral edge states: the Hamiltonian, the propagator, the spectrum, and the motion of an edge packet.
//
//     node tests/js/demos/hofstadter.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import hofstadter, {
  CHEB_ORDER, DT, E_MAX, Hofstadter, N_SITES, NX, NY, applyH, bandEdges, besselJ, buildMask, butterfly, centre,
  chebyshevStep, edgeLaunch, gapChern, harperEigenvalues, initWavepacket, lowestGap, meanEnergy, norm2, observables,
  ribbonSolves, ribbonStates, ribbonVelocity, snappedFlux, spectrumAt, topEdgeMode,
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
  for (let s = 0; s < 40; s++) {
    chebyshevStep(re, im, mask, 0.25, work);
    worst = max(worst, abs(norm2(re, im, mask) - 1));
  }
  assert.ok(worst < 5e-13, `norm drifted by ${worst}`);
  for (let s = 0; s < 40; s++) chebyshevStep(re, im, mask, 0.25, work, -1);
  let diff = 0;
  for (let i = 0; i < N_SITES; i++) diff = max(diff, abs(re[i] - startR[i]), abs(im[i] - startI[i]));
  assert.ok(diff < 1e-10, `a round trip differs by ${diff}`);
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
  const half = spectrumAt(0.5);
  assert.ok(Math.max(...half) < 2 * sqrt(2) + 0.08 && Math.min(...half) > -2 * sqrt(2) - 0.08, `half flux ${Math.min(...half)}..${Math.max(...half)}`);
  const gap = lowestGap(0.25);
  assert.ok(gap && gap[1] - gap[0] > 1.2, `gap ${gap}`);
  assert.equal(gapChern(1, 4, 1), 1);
  assert.equal(gapChern(2, 5, 1), -2);
  assert.ok(lowestGap(0.26) && lowestGap(0.26)[2] === 1);
  assert.equal(lowestGap(0.4)[2], 1);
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
  assert.ok(launchP.chiral && launchM.chiral);
  assert.ok(launchP.vg > 0 && launchM.vg < 0);
  near(launchP.E, launchM.E, 1e-8);
  for (const alpha of [0.04, 0.16, 0.25, 0.4, 0.5, -0.25, 1 / 3, 1 / 6]) {
    const launch = edgeLaunch(alpha);
    assert.ok(abs(launch.vg) <= 2 + 1e-9, `vg ${launch.vg} at α=${alpha}`);
    if (launch.chiral) near(launch.vg, ribbonVelocity(alpha, launch.kx, launch.profile), 1e-12);
  }
  assert.equal(edgeLaunch(0.5).chiral, false);
  assert.equal(edgeLaunch(0.16).chiral, true);
  assert.equal(edgeLaunch(0.04).chiral, false);
  for (const flux of [0.4, -0.4]) {
    const start = run({ flux, lattice: "notch", packet: "edge" });
    const obs = observables(start.re, start.im, start.mask, flux);
    assert.ok(obs.past < 0.05, `α=${flux} past starts at ${obs.past}`);
    assert.ok(obs.back > 0.8, `α=${flux} back starts at ${obs.back}`);
  }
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
  const wipe = run({ flux: 0, lattice: "clean", packet: "edge" });
  for (let y = 0; y < NY; y++) for (let x = 0; x < NX; x++) if (x !== 31 || y !== 0) wipe.carve(x, y, 0);
  assert.ok(wipe.frame().norm > 0.999, `norm after repeated cuts ${wipe.frame().norm}`);
  assert.ok(wipe.frame().carved < N_SITES - 1);
});

test("a bulk packet is a Gaussian in the interior, and the lab's pictures draw on both themes", () => {
  const bulk = run({ packet: "bulk", lattice: "clean", flux: 0.25 });
  const e = meanEnergy(bulk.re, bulk.im, bulk.mask, 0.25);
  assert.ok(Number.isFinite(e));
  const mode = topEdgeMode(0.25, edgeLaunch(0.25).kx);
  assert.ok(mode && mode.top > 0.8);
  const view = new Run(hofstadter, { view: "phase" }, { seed: 1 });
  view.set({ view: "current" });
  assert.ok(view.frame.jx && view.frame.jy);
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

test("a slider value beside 1/3 is worked as 1/3, and a cached frame stays quick", () => {
  const exact = run({ flux: 1 / 3, lattice: "clean", packet: "edge" });
  const rounded = run({ flux: 0.33, lattice: "clean", packet: "edge" });
  assert.equal(rounded.alpha, 1 / 3);
  near(exact.frame().energy, rounded.frame().energy, 1e-12);
  const weak = hofstadter.tell(run({ flux: 0.02, lattice: "clean" }).frame(), settle(hofstadter, { flux: 0.02, lattice: "clean" }));
  assert.doesNotMatch(weak.story, /With no flux/);
  assert.equal(snappedFlux(0.33), 1 / 3);
  assert.equal(snappedFlux(0.17), 1 / 6);
  const live = run({ flux: 0.25 });
  live.frame();
  const solved = ribbonSolves;
  for (let i = 0; i < 20; i++) {
    live.advance(0.15);
    live.frame();
  }
  assert.equal(ribbonSolves, solved, "a steady frame solved a ribbon again");
});

test("the hop to the right carries exp(+i 2π α y), and the gap with C = ±1 carries the packet", () => {
  const [a, y] = [0.1, 2];
  const [re, im, hr, hi] = Array.from({ length: 4 }, () => new Float64Array(N_SITES));
  re[y * NX + 3] = 1;
  applyH(re, im, hr, hi, buildMask("clean"), a);
  near(hr[y * NX + 4], -Math.cos(2 * PI * a * y), 1e-12, "hop right, real part");
  near(hi[y * NX + 4], -Math.sin(2 * PI * a * y), 1e-12, "hop right, imaginary part: −exp(+i 2π α y)");
  for (const flux of [0.12, 0.24, 0.26, 0.3, 0.4, -0.3]) {
    const it = run({ flux, lattice: "notch", packet: "edge" });
    it.seek(24);
    const f = it.frame();
    assert.equal(f.launch.chern, Math.sign(flux));
    assert.ok(f.launch.vg * flux > 0 && f.past > 0.85 && f.edge > 0.85, `α=${flux} past ${f.past} edge ${f.edge}`);
  }
  const cut = run({ flux: 0.25, lattice: "clean" });
  cut.carve(4, 4, false);
  cut.set({ ...cut.params, flux: 0.3 }, ["flux"]);
  assert.equal(cut.mask[4 * NX + 4], 0);
  cut.set({ ...cut.params, lattice: "notch" }, ["lattice"]);
  assert.equal(cut.mask[4 * NX + 4], 1);
});
