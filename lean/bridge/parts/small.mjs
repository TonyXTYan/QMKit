// What js_side.mjs does for small.py.
export default ({ qm, c }) => ({
  grover: ({ items, marked, steps, looks }) => {
    const s = qm.grover.search({ items, marked }), out = [[s.angle, 0], [s.best, 0], [s.classical(looks), 0]];
    for (const k of steps) { const a = s.amplitudes(k); out.push([a.marked.re, a.marked.im], [a.rest.re, a.rest.im], [s.success(k), 0]); }
    return [out.map((z) => z[0]), out.map((z) => z[1])];
  },
  looks: ({ n, angle }) => [[qm.zeno.driven({ n, angle }), qm.zeno.population({ n, angle })], [0, 0]],
  decay: ({ rate, width, detuning, t, n, interval }) => {
    const d = qm.zeno.decay({ rate, width, detuning }), z = d.amplitude(t);
    return [[z.re, d.survival(t), d.golden, d.zenoTime, d.watched(t, n), d.watchedRate(interval)], [z.im, 0, 0, 0, 0, 0]];
  },
  ions: ({ coupling, detuning, nbar, heating, t, loops }) => {
    const g = qm.ions.gate({ coupling, detuning, nbar, heating }), plan = qm.ions.design({ coupling, loops }), p = g.populations(t), z = g.displacement(t);
    const all = [g.radius, g.loopTime, g.phase(t), g.blur(t), p.both0, p.odd, p.both1, g.fidelity(t), plan.detuning, plan.time];
    return [[z.re, ...all], [z.im, ...all.map(() => 0)]];
  },
  cavity: ({ g, delta, hbar, light, t, n }) => {
    const atom = qm.cavity.jaynesCummings({ g, delta, hbar });
    return [[atom.excited(c(light), t), atom.rabi(n), ...atom.levels(n)], [0, 0, 0, 0]];
  },
  hom: ({ overlap, reflectivity }) => {
    const all = ["bosons", "fermions"].flatMap((statistics) => { const p = qm.hom.probabilities(overlap, { reflectivity, statistics }); return [p.coincidence, p.first, p.second]; }).concat(qm.hom.visibility(overlap, { reflectivity }));
    return [all, all.map(() => 0)];
  },
  pairs: ({ delay, sigma, detuning, angle, purity, size, t, m, hbar, blur, axes }) => {
    const g2 = ["bosons", "fermions", "coherent"].map((statistics) => qm.hbt.g2(delay, { length: size, statistics, blur, axes }));
    return [[qm.hom.overlap(delay, { sigma, detuning, angle, purity }), qm.hbt.length({ size, t, m, hbar }), ...g2], [0, 0, 0, 0, 0]];
  },
  eraser: ({ separation, width, wavelength, distance, x, theta, phase, coherence }) => {
    const s = qm.eraser.slits({ separation, width, wavelength, distance }), both = s.joint(x, { theta, phase, coherence });
    return [[s.total(x), both.plus, both.minus, qm.eraser.visibility(theta, coherence), qm.eraser.distinguishability(theta)], [0, 0, 0, 0, 0]];
  },
  bell: ({ a, b, counts }) => { const all = [qm.bell.localCorrelation(a, b), ...qm.bell.estimate(counts).sigmaE]; return [all, all.map(() => 0)]; },
  density: ({ psi, mix, dims, keep, base, ends }) => {
    const d = qm.density, one = d.reduce(c(psi), { dims, keep }), part = d.partialTrace(c(mix), { dims, keep }), joined = d.concurrence({ re: psi[0].slice(0, 4), im: psi[1].slice(0, 4) });
    const all = [d.purity(part), d.entropy(part, { base }), joined, 1 + joined / ends];
    return [[...one.re, ...part.re, ...all], [...one.im, ...part.im, ...all.map(() => 0)]];
  },
  teleport: ({ v, quality, answer, arrive }) => {
    const all = [...qm.teleport.arrows(v, { quality }).flatMap((a) => Array.from(a)), ...qm.teleport.fix(arrive, answer), qm.teleport.fidelity(quality)];
    return [all, all.map(() => 0)];
  },
  register: ({ psi, answers, first, second }) => {
    const it = qm.teleport.register(c(psi), answers), rest = [...qm.teleport.swap(first, second).flat(), qm.teleport.intact(first, answers.length)];
    return [[...it.re, ...rest], [...it.im, ...rest.map(() => 0)]];
  },
  frames: ({ psi }) => { const once = qm.frames.change(c(psi)); return [[...once.re, qm.frames.purity(c(psi))], [...once.im, 0]]; },
  evolved: ({ H, psi, t, hbar }) => {
    const { values, vectors } = qm.matrix.eigh(c(H)), z = qm.matrix.evolve({ H: c(H), psi: c(psi), t, hbar });
    return [[...z.re, ...values, ...vectors.re], [...z.im, ...Array.from(values, () => 0), ...vectors.im]];
  },
  ramsey: ({ omega, delta, wait }) => [[1 + qm.qubit.ramsey({ omega, delta, wait })], [0]],
});
