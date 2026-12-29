// Runs one JavaScript implementation, js/qmkit.js or the loader of the WebAssembly build with its .wasm file, on the inputs that
// compare.py sends on stdin, and prints what it gives. The loader has no bare transform, so that case comes back as null there.
import { readFileSync, readdirSync } from "node:fs";
import { pathToFileURL } from "node:url";
const [script, wasm] = process.argv.slice(2);
const code = await import(pathToFileURL(script).href);
const qm = wasm ? await code.load(readFileSync(wasm)) : code;
const { Fluid, bessel, fastestFading, longestStep, steadyGains } = wasm ? {} : await import(new URL("fluid.js", pathToFileURL(script)).href); // only the demo has these
const part = (name) => (wasm ? {} : import(new URL(`../demos/parts/${name}.js`, pathToFileURL(script)).href)); // the labs' own code, once
const [collapse, slits, gravity, clock] = [await part("collapse"), await part("slit-paths"), await part("gravity"), await part("clock-schemes")];
const jobs = JSON.parse(readFileSync(0, "utf8"));
const c = (p) => ({ re: Float64Array.from(p[0]), im: Float64Array.from(p[1]) });
const out = (p) => [Array.from(p.re), Array.from(p.im)];
const does = {
  fft: ({ psi }) => { if (!qm.fft) return null; const p = c(psi); qm.fft(p.re, p.im); return out(p); },
  toK: ({ n, length, center, psi }) => out(qm.Grid.periodic({ n, length, center }).toK(c(psi))),
  fromK: ({ n, length, center, psi }) => out(qm.Grid.periodic({ n, length, center }).fromK(c(psi))),
  step1: ({ n, length, V, dt, m, hbar, steps, mask, psi }) =>
    out(qm.evolve1d.splitStep({ grid: qm.Grid.periodic({ n, length }), V, dt, m, hbar, mask }).step(c(psi), steps)),
  step2: ({ n, length, V, dt, m, hbar, steps, mask, A, psi }) => {
    const absorbed = new Float64Array(n[0] * n[1]);
    const p = qm.evolve2d.splitStep({ grid: qm.Grid2D.periodic({ n, length }), V, dt, m, hbar, mask, A }).step(c(psi), steps, absorbed);
    return [...out(p), Array.from(absorbed)];
  },
  arrow: ({ t1, t2, m, hbar, a, y, b }) => out(qm.paths.kinked({ t1, t2, m, hbar }).arrow(a, Float64Array.from(y), b)),
  levels: ({ n, end, V, m, hbar, count }) => {
    const { energies } = qm.solve1d.eigen({ V: Float64Array.from(V), grid: qm.Grid.dirichlet({ n, xMin: -end, xMax: end }), m, hbar, count });
    return [Array.from(energies), Array.from(energies, () => 0)];
  },
  shoot: ({ n, end, V, m, hbar, E }) => {
    const { psi, mismatch } = qm.solve1d.shoot({ V: Float64Array.from(V), grid: qm.Grid.dirichlet({ n, xMin: -end, xMax: end }), E, m, hbar });
    return [[...psi, mismatch], [...psi, 0].map(() => 0)];
  },
  scatter: ({ edges, V, m, hbar, E, x }) => {
    const { r, t, T, R, psi } = qm.scatter.piecewise({ edges, V, m, hbar }).solve(E), wave = psi(Float64Array.from(x));
    return [[r.re, t.re, T, R, ...wave.re], [r.im, t.im, 0, 0, ...wave.im]];
  },
  shor: ({ N, a, r, qubits, exponent, readings, offsets }) => {
    const { shor } = qm, register = shor.register({ period: r, qubits });
    const combs = readings.flatMap((c) => offsets.map((offset) => register.amplitude(c, { offset }))), chances = offsets.length ? readings.map((c) => register.probability(c)) : [];
    const whole = [shor.qubits({ modulus: N }), shor.order({ base: a, modulus: N }), shor.power({ base: a, exponent, modulus: N }),
      ...readings.flatMap((reading) => shor.convergents({ reading, qubits, modulus: N })).flat(), ...readings.map((reading) => shor.period({ reading, qubits, base: a, modulus: N }))];
    return [[...whole, ...combs.map((z) => z.re), ...chances], [...whole.map(() => 0), ...combs.map((z) => z.im), ...chances.map(() => 0)]];
  },
  opening: ({ t1, t2, m, hbar, a, b, y0, y1 }) => { const z = qm.paths.kinked({ t1, t2, m, hbar }).opening(a, b, y0, y1); return [z.re, z.im]; },
  feedback: ({ setting, gain, stiffness, dt, start, record, force }) => {
    const atom = qm.feedback.oscillator(setting), usual = atom.control({ gain }), other = atom.control({ gain, stiffness });
    const three = (v) => [v.xx, v.pp, v.xp], after = atom.stepper({ dt }).follow(start, { record, force });
    const all = [...three(atom.variances), atom.purity, atom.floor, usual.stiffness, usual.energy, ...three(other.wander), other.energy, after.x, after.p, ...three(after)];
    return [all, all.map(() => 0)];
  },
  monitor: ({ H, jumps, dt, efficiency, drives, hbar, rho, record, drive }) =>
    out(qm.lindblad.monitor({ H: c(H), jumps: jumps.map(c), dt, efficiency, drives: drives.map(c), hbar }).follow(c(rho), { record, drive })),
  gaps: ({ m, n, flags }) => {
    let short = m, long = n, time = 0;
    const result = [];
    for (let i = 0; i < m + n; i++) {
      const step = qm.fluid.nextGap(short, long, flags[time]);
      ({ short, long } = step);
      time += step.gap;
      result.push(step.gap);
    }
    result.push(short, long);
    return [result, result.map(() => 0)];
  },
  link: ({ before, after, reach, period, method }) => {
    const r = qm.fluid[method](before, after, { reach, period });
    const all = [r.before.length, r.after.length, ...r.before, ...r.after, ...r.links.flatMap(({ i, j, dx, dy }) => [i, j, dx, dy])];
    return [all, all.map(() => 0)];
  },
  worldlines: ({ phases, shape }) => {
    const { paths, ambiguous, masked } = qm.fluid.worldlines(phases, shape);
    const all = [1 + paths.length, ambiguous.length, masked.length, ...paths.map((p) => p.length), ...paths.flat(2), ...ambiguous.flat()];
    return [all, all.map(() => 0)];
  },
  fluid: ({ n, dx, dt, V, psi, steps, rate, last, every }) => {
    if (!Fluid) return null;
    const gas = new Fluid({ n, dx, dt, psi: c(psi) });
    gas.block(Float64Array.from(V));
    if (rate) gas.cool({ rate: (k) => (k < last ? rate : 0), every });
    gas.run(steps);
    return [[...gas.psi.re, ...gas.control], [...gas.psi.im, ...gas.control.map(() => 0)]];
  },
  limits: ({ dx, w, t }) => (Fluid ? [[longestStep(dx), fastestFading(w, t), fastestFading(w, t, true)], [0, 0, 0]] : null),
  dampedMode: (mode) => {
    const { q, p, loss } = qm.fluid.dampedMode(mode);
    return [[q, p, loss], [0, 0, 0]];
  },
  gas: ({ n, length, dt, time, rate, last, V, psi, then, k }) => {
    const grid = qm.Grid2D.periodic({ n, length });
    const gas = qm.fluid.gas({ grid });
    const loop = gas.loop({ rate: (q) => (q < last ? rate : 0), time });
    loop.look(Float64Array.from(then[0]));
    const after = qm.evolve2d.splitStep({ grid, V, dt, g: 1 }).step(c(psi), 3), parts = gas.spectra(c(psi));
    const rest = [...loop.look(Float64Array.from(then[1])), ...parts.sound, ...parts.vortical, ...parts.pressure, gas.longestStep, ...k.map((q) => gas.fastestFading(q, time))];
    return [[...after.re, ...rest], [...after.im, ...rest.map(() => 0)]];
  },
  gains: ({ w, t, known }) => (Fluid ? [steadyGains(w, t, known), [0, 0]] : null),
  spectra: ({ n, dx, dt, psi }) => {
    if (!Fluid) return null;
    const gas = new Fluid({ n, dx, dt, psi: c(psi) });
    const { sound, vortical, pressure } = gas.spectra(), whole = gas.energies();
    const all = [...sound, ...vortical, ...pressure, whole.sound, whole.vortical, whole.pressure];
    return [all, all.map(() => 0)];
  },
  collapse: ({ apart, radius, rc, flight }) => {
    if (wasm) return null;
    const all = apart.map((d) => (flight ? collapse.meanShare : collapse.share)(d, radius, rc));
    return [all, all.map(() => 0)];
  },
  slits: ({ set, at, t, from }) => {
    if (wasm) return null;
    const wave = new slits.SlitWave(set), time = t * wave.end;
    const all = [...at.map((y) => wave.velocity(y, time)), ...from.map((y) => wave.starts.below(y)), ...from.map((y) => wave.lands.below(wave.path(y).at(-1)[1]))];
    const psi = wave.psi(Float64Array.from(at), time);
    return [[...all, ...psi.re], [...all.map(() => 0), ...psi.im]];
  },
  gravity: ({ phases, keep, lost }) => {
    if (wasm) return null;
    const rho = gravity.pairOf(phases, keep), phase = gravity.joint(phases);
    const all = [gravity.entanglement(rho), gravity.known(phase, keep), +gravity.entangles(phase, lost), phase];
    return [[...rho.re, ...all], [...rho.im, ...all.map(() => 0)]];
  },
  clock: ({ n, upper, lead, squeeze, x, beat, slip, apart }) => {
    if (wasm) return null;
    const each = clock.rates(n), one = clock.overlap(lead, { upper, each }), ion = clock.SCHEMES.ion({ squeeze, trap: 20 }), three = clock.SCHEMES.three({ apart });
    const all = [...each, ion.overlap(x / (2 * Math.PI * ion.turns)).re, clock.ofThree(beat, slip), three.turns, three.beat];
    return [[one.re, ...all], [one.im, ...all.map(() => 0)]];
  },
};
const parts = new URL("parts/", import.meta.url);
for (const file of readdirSync(parts).filter((name) => name.endsWith(".mjs"))) {
  const more = await (await import(new URL(file, parts).href)).default({ qm, wasm, c, out, bessel, collapse, slits, gravity, clock });
  for (const [name, run] of Object.entries(more)) does[`${file.slice(0, -4)}.${name}`] = run;
}
const find = (name) => does[name] ?? does[name.split(".")[1]]; // a group's own, or one of those above
console.log(JSON.stringify(jobs.map(([name, args]) => find(name)(args))));
