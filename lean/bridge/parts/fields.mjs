// What js_side.mjs does for fields.py.
export default ({ qm, c, out, bessel }) => ({
  nothing: () => null,
  ripple: ({ n, length, dt, psi, steps }) => out(qm.evolve2d.splitStep({ grid: qm.Grid2D.periodic({ n, length }), V: new Float64Array(n * n).fill(-1), dt, g: 1 }).step(c(psi), steps)),
  soundAt: ({ n, length, g, density, m, hbar, k, psi }) => {
    const gas = qm.fluid.gas({ grid: qm.Grid2D.periodic({ n, length }), g, density, m, hbar }), parts = gas.spectraAt(c(psi), k);
    const all = [...gas.frequency(k), ...k.flatMap((_, i) => [parts.sound[i], parts.vortical[i], parts.pressure[i]])];
    return [all, all.map(() => 0)];
  },
  vortices: ({ n, length, psi }) => {
    const all = qm.fluid.gas({ grid: qm.Grid2D.periodic({ n, length }) }).vortices(c(psi)).flatMap((v) => [v.x, v.y, v.sign]);
    return [all, all.map(() => 0)];
  },
  bessel: ({ z }) => {
    if (!bessel) return null;
    const all = [0, 2].flatMap((n) => z.map((v) => bessel(n, v)));
    return [all, all.map(() => 0)];
  },
  bands: ({ depth, d, m, hbar, k, force, n, length, psi, G }) => {
    const lat = qm.lattice.optical({ depth, d, m, hbar }), grid = qm.Grid.periodic({ n, length });
    const packet = lat.packet({ grid, x0: 0.3 * d, sigma: 0.7 * d, k0: 0.2 * G, band: 1 });
    const all = [...[0, 1, 2].flatMap((b) => [...lat.energy(k, b)]), ...[0, 1].flatMap((b) => [...lat.velocity(k, b)]), lat.blochPeriod(force), lat.swing(force),
      ...lat.populations(c(psi), grid, 3), ...lat.populations(packet, grid, 3)];
    return [all, all.map(() => 0)];
  },
  wigner: ({ n, length, hbar, p, psi }) => { const all = [...qm.phaseSpace.wigner({ psi: c(psi), grid: qm.Grid.periodic({ n, length }), p, hbar })]; return [all, all.map(() => 0)]; },
  cat: ({ alpha, phase, kappa, omega, m, hbar, t, x, p }) => {
    const one = qm.phaseSpace.cat({ alpha: { re: alpha[0], im: alpha[1] }, phase, kappa, omega, m, hbar }), b = one.amplitude(t);
    const all = [one.coherence(t), one.meanN(t), one.purity(t), b.re, b.im, ...one.density(x, t), ...one.wigner(x, p, t)];
    return [all, all.map(() => 0)];
  },
  edges: ({ n, length, a, b, width, flux, radius, center, hbar }) => {
    const grid = qm.Grid.periodic({ n, length }), [Ax, Ay] = qm.evolve2d.fluxTube({ grid: qm.Grid2D.periodic({ n, length }), flux, radius, center, hbar });
    const all = [...grid.coverage(a, b), ...qm.evolve1d.absorbingMask({ grid, width }).slice(1), ...Ax, ...Ay];
    return [all, all.map(() => 0)];
  },
  units: ({ v, power, m, length }) => [[qm.units.convert(v, power, qm.units.scaled({ m, length }), qm.units.SI)], [0]],
  conventions: ({ v, all }) => [all.map(([q, a, b]) => qm.conventions.convert(v, q, a, b)), all.map(() => 0)],
  others: ({ q, phi, hbar, size, x }) => {
    const f = qm.conventions.fourier({ name: "momentum", hbar }), got = f.fromCore(q, c(phi)), well = qm.conventions.infiniteWell({ size, layout: "centred" });
    const rest = [f.weight, ...[1, 2, 3, 4, 5, 6].flatMap((n) => [...well.psi(n, x)])];
    return [[...got.q, ...got.phi.re, ...rest], [...q.map(() => 0), ...got.phi.im, ...rest.map(() => 0)]];
  },
  coupled: ({ n, length, V, dt, g, m, hbar, psi }) => {
    const waves = qm.evolve1d.coupled({ grid: qm.Grid.periodic({ n, length }), V: V.map((row) => row.map(c)), dt, g, m, hbar }).step(psi.map(c), 3);
    return [waves.flatMap((f) => [...f.re]), waves.flatMap((f) => [...f.im])];
  },
  polylog: ({ z }) => { const all = [2, 3, 4].flatMap((s) => [...qm.condensate.polylog(s, z)]); return [all, all.map(() => 0)]; },
  trap: ({ set, t, hot, flight, share, x, y }) => {
    const trap = qm.condensate.trap(set), both = trap.column(x, y, { t, flight }), N = set.atoms;
    const all = [trap.fraction(t), ...trap.scales(flight), trap.fugacity(hot), ...[...both.thermal, ...both.core, trap.kTc, trap.chemical(share)].map((v) => v / N)];
    return [all, all.map(() => 0)];
  },
  pairs: ({ kind, delta, spread, rects, x, y, a, b }) => {
    const s = qm.ghost[kind]({ delta, spread });
    const all = [s.product, ...["position", "momentum"].flatMap((p) => [s.joint(p, a, b), s.click(p, rects), ...s.beam(p, x, y), ...s.image(p, rects, x, y)])];
    return [all, all.map(() => 0)];
  },
});
