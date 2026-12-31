// What js_side.mjs does for rest.py.
import { Directions, rubidium, soundAt } from "../../../js/fluid.js";
import { densityFor, gridFor } from "../../../demos/parts/fluid-run.js";
import { KinkSum, kernels } from "../../../demos/parts/path-sums.js";
import { SpinMap, levelsAt, meanOver, oscillator, spinState, superpose } from "../../../demos/parts/phase-space.js";
import { apart, darkness } from "../../../demos/parts/spectra.js";
import { light } from "../../../demos/kit/light.js";

/** Numbers, and pairs { re, im } of one or of many. */
const flat = (...all) => {
  const [re, im] = [[], []];
  for (const v of all.flat()) {
    if (typeof v === "number") { re.push(v); im.push(0); } else if (typeof v.re === "number") { re.push(v.re); im.push(v.im); } else if (v.re) { re.push(...v.re); im.push(...v.im); } else { re.push(...v); im.push(...Array.from(v, () => 0)); }
  }
  return [re, im];
};
const one = ([re, im]) => ({ re: [re].flat()[0], im: [im].flat()[0] });

export default ({ qm, wasm, c }) => ({
  plain: ({ overlap, R, density, size, t, m, hbar, axes }) => flat(qm.hom.classical(overlap, { reflectivity: R }), qm.hbt.filling({ density, length: qm.hbt.length({ size, t, m, hbar }), axes })),
  expect: ({ rho, A, psi }) => flat(qm.density.expect(c(rho), c(A)), qm.density.expect(c(psi), c(A))),
  qubit: ({ a, b, omega, delta, phase, t }) => {
    const v = qm.qubit.bloch(one(a), one(b));
    return flat(v, qm.qubit.rotate(v, { omega, delta, phase, t }), qm.qubit.p1(v), qm.qubit.rabi({ omega, delta, t }));
  },
  singlet: ({ a, b, V, four: [p, q, r, s] }) => {
    const all = qm.bell.probabilities(a, b, V), E = [[p, r], [p, s], [q, r], [q, s]].map(([x, y]) => qm.bell.correlation(x, y, V));
    return flat(all.pp, all.pm, all.mp, all.mm, qm.bell.correlation(a, b, V), qm.bell.chsh(E));
  },
  kron: ({ A, B, dims }) => { const K = qm.matrix.kron(c(A), c(B)); return flat(K, qm.density.partialTrace(K, { dims, keep: [0] }), qm.density.partialTrace(K, { dims, keep: [1] })); },
  sums: ({ n, length, center, f, a, b }) => {
    const g = qm.Grid.periodic({ n, length, center }), r = g.moments(c(a)), s = g.momentsK(c(b));
    return flat(g.integrate(c(f)), g.norm(c(a)), g.normalize(c(a)), g.overlap(c(a), c(b)), r.norm, r.mean, r.sigma, s.norm, s.mean, s.sigma);
  },
  trapezoid: ({ n, xMin, xMax, f }) => flat(qm.Grid.dirichlet({ n, xMin, xMax }).integrate(Float64Array.from(f))),
  sums2: ({ n, length, center, a, b, fx, fy, width }) => {
    const g = qm.Grid2D.periodic({ n, length, center }), s = g.marginals(c(a)), r = g.moments(c(a)), mask = qm.evolve2d.absorbingMask({ grid: g, width });
    const names = Object.keys(r).filter((k) => k !== "norm").sort((p, q) => p.slice(-1).localeCompare(q.slice(-1)) || p.localeCompare(q)); // mean and sigma of x, then of y
    return flat(g.product(Float64Array.from(fx), Float64Array.from(fy)), g.integrate(c(a)), g.norm(c(a)), g.overlap(c(a), c(b)), s.x, s.y, r.norm, names.map((k) => r[k]), mask.filter((_, q) => q >= n[1] && q % n[1]));
  },
  potential: ({ n, length, V, W, dt, psi }) => flat(qm.evolve2d.splitStep({ grid: qm.Grid2D.periodic({ n, length }), V: Float64Array.from(V), dt }).potential(Float64Array.from(W)).step(c(psi), 1)),
  fluid: ({ n, length, g, density, m, hbar, a, omega, side, height, edge, V, loop, psi, K, vortices, time }) => {
    const grid = qm.Grid2D.periodic({ n, length }), gas = qm.fluid.gas({ grid, g, density, m, hbar }), s = qm.fluid.flat({ a, omega, m, hbar }), at = Float64Array.from(V);
    const f = gas.flux(c(psi), [K], { V: at, loop: Float64Array.from(loop) });
    return flat(s.thickness, s.strength, s.g, qm.fluid.box({ grid, side, height, edge }), gas.energy(c(psi), { V: at }), ["held", "up", "pressure", "beams", "loop"].map((k) => f[k][0]),
      gas.imprint(c(psi), { vortices, side }), gas.settle(c(psi), { V: at, time }));
  },
  likeness: ({ vortices }) => flat(1 + qm.fluid.likeness(vortices)),
  zener: ({ depth, d, m, hbar, force }) => flat(qm.lattice.optical({ depth, d, m, hbar }).zener(force)),
  fisher: ({ psi }) => flat(qm.spin.squeezing(c(psi)).fisher),
  arrows: ({ kinks, spread, x, dt }) => flat(qm.paths.meanArrow({ kinks, spread }), qm.paths.action({ x, dt })),
  // The labs' own code from here on, which there is once.
  lab: ({ density, squeeze, healing, side, k }) => {
    if (wasm) return null;
    const s = rubidium({ density, squeeze }), g = gridFor(side);
    return flat(s.push, s.length, s.time, s.speed, s.energy, s.atoms, s.flat, rubidium({ density: densityFor({ healing, squeeze }), squeeze }).length, g.n, g.dx, g.dt, soundAt(k));
  },
  directions: ({ n, dx, k, even }) => (wasm ? null : flat(new Directions(n, dx, k).spectrum(Float64Array.from(even)))),
  slices: ({ slices, dt, trap, kinks, spread, x }) => {
    if (wasm) return null;
    const all = kernels(slices, dt, trap);
    return flat(all.map((v) => v.A), all.map((v) => v.B), qm.paths.meanArrow({ kinks, spread }), qm.paths.action({ x, dt }));
  },
  force: ({ hbar, detector, force, kinks }) => {
    if (wasm) return null;
    const lab = new KinkSum({ wall: "none", hbar, detector, separation: 1, width: 0.2, force });
    return flat(kinks.map((y) => { const [re, im] = lab.arrows[lab.kinks.findIndex((v) => Math.abs(v - y) < 1e-9)]; return { re, im }; }));
  },
  oscillator: ({ n, x, size, angle, r }) => (wasm ? null : flat(levelsAt(x, n), oscillator.coherent(n, size, angle), oscillator.squeezed(n, r), superpose([[1, 0, oscillator.bright(n, size, r)]]))),
  spin: ({ n, theta, phi, turn, psi }) => (wasm ? null : flat(spinState.coherent(n, theta, phi), spinState.aboutX(c(psi), turn))),
  sphere: ({ n, s, rows, columns, psi }) => {
    if (wasm) return null;
    const map = new SpinMap(n, { s, rows, columns });
    return flat(map.husimi(c(psi)), map.of(c(psi)));
  },
  ball: ({ at }) => { if (wasm) return null; const map = new Float64Array(65 * 128); map[at] = 1; return flat(meanOver(map, (v) => v)); },
  lines: ({ nm, thick, lines }) => (wasm ? null : flat(nm.map((v) => light(v)), thick.map(darkness), apart("Na", lines.map((v) => ({ nm: v }))))),
});
