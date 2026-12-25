// What js_side.mjs does for states.py.
export default ({ qm }) => ({
  oscillator: ({ a, n, x }) => {
    const h = qm.wells.harmonic(a), all = [...h.psi(n, Float64Array.from(x)), h.energy(n), ...Array.from({ length: 14 }, (_, j) => h.xMatrix(n, j))];
    return [all, all.map(() => 0)];
  },
  radial: ({ a, n, l, r }) => { const h = qm.hydrogen(a), all = [...h.radial(n, l, Float64Array.from(r)), h.energy(n)]; return [all, all.map(() => 0)]; },
  polar: ({ l, m, n, u, others }) => {
    const h = qm.hydrogen({ Z: 1.3 }), all = [...h.polar(l, m, Float64Array.from(u))].map((re) => ({ re, im: 0 }));
    for (const [l1, m1] of others) all.push(...h.positionMatrix([l1 + 2, l1, m1], [n, l, m]));
    return [all.map((z) => z.re), all.map((z) => z.im)];
  },
  finiteWell: ({ a, x }) => {
    const w = qm.wells.finite(a), all = [w.count];
    for (const s of w.boundStates()) all.push(s.gamma, s.E, s.kappa, ...w.psi(s.n, Float64Array.from(x)));
    return [all, all.map(() => 0)];
  },
  packet: ({ a, t, x, k }) => {
    const g = qm.packets.freeGaussian(a), at = Float64Array.from(x), psi = g.psi(at, t), phi = g.phi(Float64Array.from(k), t), density = g.density(at, t);
    return [[...psi.re, ...density, ...phi.re, g.sigma(t), g.meanX(t)], [...psi.im, ...density.map(() => 0), ...phi.im, 0, 0]];
  },
  box: ({ a, L, x, k }) => {
    const b = qm.fourier.box({ a }), all = [...b.psi(Float64Array.from(x)), ...b.phi(Float64Array.from(k)), ...Array.from({ length: 9 }, (_, i) => b.seriesCoeff(i - 3, L))];
    return [all, all.map(() => 0)];
  },
  superposed: ({ w, c: raw, x, t }) => {
    const s = qm.superpose({ basis: qm.wells.harmonic(w), coeffs: raw[0].map((re, i) => ({ re, im: raw[1][i] })) }), at = Float64Array.from(x);
    const map = s.psiMap(at, Float64Array.from(t)), one = s.psi(at, t[0]), rest = [s.meanEnergy, s.deltaEnergy, s.meanX(t[1]), s.beatPeriod(0, 1)];
    return [[...map.re, ...one.re, ...rest], [...map.im, ...one.im, ...rest.map(() => 0)]];
  },
  spinKernel: ({ j, s }) => { const all = Array.from(qm.spin.kernel(j, s)); return [all, all.map(() => 0)]; },
});
