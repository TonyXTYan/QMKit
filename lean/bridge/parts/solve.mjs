// What js_side.mjs does for solve.py.
export default ({ qm, c }) => ({
  nothing: () => null,
  uncertainty: ({ x, errors, P, b, c, even }) => {
    if (!qm.uncertainty) return null;
    const f = (...y) => c.map((v, o) => v + y.reduce((s, a, i) => s + P[o][i].reduce((t, p, k) => t + p * a ** (k + 1), 0) + b[o][i].slice(0, i).reduce((t, p, k) => t + p * a * y[k], 0), 0));
    let all;
    if (even) {
      let at = 0;
      const r = qm.uncertainty.propagate(f, x, errors, { method: "sampling", samples: 20, random: () => even[at++] });
      all = [...r.mean, ...r.covariance.flatMap((row) => [...row])];
    } else {
      const r = qm.uncertainty.propagate(f, x, errors, { method: "derivative" });
      all = [...r.value, ...r.sigma, ...r.sigmaError, ...r.covariance.flatMap((row) => [...row]), ...r.contributions.flatMap((row) => [...row])];
    }
    return [all, all.map(() => 0)];
  },
  hubbard: ({ atoms, sites, J, U, ring, psi, k, mu, t }) => {
    if (!qm.hubbard) return null;
    const chain = qm.hubbard.chain({ atoms, sites, J, U, ring }), ground = chain.ground(), wave = c(psi), later = chain.evolve(wave, t), both = chain.coherence(wave);
    const first = [...Array.from(chain.states, (n) => [...n]).flat(), ground.energy, ...ground.psi], middle = [...chain.numbers(wave), ...chain.variance(wave)];
    const last = [...chain.momentum(wave, Float64Array.from(k)), qm.hubbard.lobe(mu, { filling: 2 }), qm.hubbard.lobe(mu)];
    const no = (v) => v.map(() => 0);
    return [[...first, ...later.re, ...middle, ...both.re, ...last], [...no(first), ...later.im, ...no(middle), ...both.im, ...no(last)]];
  },
  solve2d: ({ n, length, V, region, m, hbar, count }) => {
    const { energies } = qm.solve2d.eigen({ V: Float64Array.from(V), grid: qm.Grid2D.periodic({ n, length }), region: region && Float64Array.from(region), m, hbar, count });
    return [Array.from(energies), Array.from(energies, () => 0)];
  },
  condensate: ({ n, length, V, g, m, hbar }) => {
    const r = qm.solve1d.condensate({ V: Float64Array.from(V), grid: qm.Grid.periodic({ n, length }), g, m, hbar }), all = [r.mu, r.energy, ...r.psi];
    return [all, all.map(() => 0)];
  },
});
