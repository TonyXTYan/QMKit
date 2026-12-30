// The JavaScript suite: every oracle row and every property, once per JavaScript implementation.
//
//     node tests/js/library.test.mjs                 both: js/qmkit.js and the wasm build
//     QMKIT_JS=qmkit.js node tests/js/library.test.mjs
//
// A missing wasm build is skipped unless QMKIT_STRICT=1 (tools/check_all.sh sets it).

import { readFileSync, existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { test } from "node:test";
import assert from "node:assert/strict";
import { load } from "../../rust/qmkit-wasm/js/qmkit_wasm.js";

const root = join(dirname(fileURLToPath(import.meta.url)), "..", "..");
const wasmPath = join(root, "rust", "target", "wasm32-unknown-unknown", "release", "qmkit_wasm.wasm");

const impls = {
  "qmkit.js": async () => import(pathToFileURL(join(root, "js", "qmkit.js")).href),
  wasm: async () => {
    if (!existsSync(wasmPath)) return null;
    return load(readFileSync(wasmPath));
  },
};
const wanted = (process.env.QMKIT_JS ?? "qmkit.js,wasm").split(",");

test("the loader rejects earlier modules before exposing the vortex pair and beat weight", () => {
  // (module (func (export "qmkit_abi_version") (result i32) i32.const version))
  const name = new TextEncoder().encode("qmkit_abi_version");
  const previous = (version) => Uint8Array.of(
    0, 97, 115, 109, 1, 0, 0, 0, // magic and version
    1, 5, 1, 96, 0, 1, 127, // () → i32
    3, 2, 1, 0, // one function
    7, name.length + 4, 1, name.length, ...name, 0, 0,
    10, 6, 1, 4, 0, 65, version, 11,
  );
  for (const version of [22, 23, 24]) assert.throws(() => load(previous(version)), /ABI 2[234].*does not match this loader/);
});

// --- oracle ---------------------------------------------------------------------------------------------------------------
function parseCsv(text) {
  const lines = text.trim().split("\n");
  const head = lines[0].split(",");
  return lines.slice(1).map((line) => {
    const cells = [];
    let cur = "";
    let quoted = false;
    for (let i = 0; i < line.length; i++) {
      const ch = line[i];
      if (quoted) {
        if (ch === '"' && line[i + 1] === '"') { cur += '"'; i++; }
        else if (ch === '"') quoted = false;
        else cur += ch;
      } else if (ch === '"') quoted = true;
      else if (ch === ",") { cells.push(cur); cur = ""; }
      else cur += ch;
    }
    cells.push(cur);
    return Object.fromEntries(head.map((h, i) => [h, cells[i]]));
  });
}
const rows = parseCsv(readFileSync(join(root, "oracle", "oracle.csv"), "utf8"));

const flatten = ({ re, im }) => ({ re: re.flat(), im: im.flat() });
const stateOf = (rows) => ({ re: rows.map((z) => z[0]), im: rows.map((z) => z[1]) });

/** Of the modules on small systems: `func` without its _re or _im, and a value that may be complex. */
function small(qm, func, p) {
  const [module, name, more] = func.split(".");
  const entry = (m, i, j) => {
    const n = Math.sqrt(m.re.length);
    return { re: m.re[i * n + j], im: m.im[i * n + j] };
  };
  const place = (v, i) => ({ re: v.re[i], im: v.im[i] });
  const [H, jumps, psi, rho] = [p.H && flatten(p.H), p.jumps?.map(flatten), p.psi && stateOf(p.psi), p.rho && flatten(p.rho)];
  if (module === "matrix") {
    if (name === "evolve") return place(qm.matrix.evolve({ ...p, H, psi }), p.at);
    const { values, vectors } = qm.matrix.eigh(H);
    return more === "value" ? values[p.level] : entry(vectors, p.at, p.level);
  }
  if (module === "density") {
    if (name === "reduce") return entry(qm.density.reduce(psi, p), ...p.at);
    return name === "entropy" ? qm.density.entropy(rho, p) : qm.density[name](psi ?? rho);
  }
  if (module === "lindblad") {
    if (name === "evolve") return entry(qm.lindblad.evolve({ H, jumps, rho, times: [p.t], hbar: p.hbar })[0], ...p.at);
    if (name === "steady") return entry(qm.lindblad.steady({ H, jumps, hbar: p.hbar }), ...p.at);
    if (name === "monitor") {
      const watch = qm.lindblad.monitor({ H, jumps, dt: p.dt, efficiency: p.efficiency, drives: p.drives.map(flatten), hbar: p.hbar });
      const { state, record } = watch.step(psi ?? rho, { noise: p.noise, drive: p.drive });
      return more === "record" ? record[p.at] : entry(psi ? qm.density.pure(state) : state, ...p.at);
    }
    let drawn = 0;
    return qm.lindblad.trajectory({ H, jumps, psi, times: [8], random: () => p.draws[drawn++] ?? 0 }).clicks[p.click][more];
  }
  if (module === "fock") {
    if (name === "beat_weight") return qm.fock.beatWeight({ meanA: p.mean_a, meanB: p.mean_b, joint: p.joint })[more];
    if (name === "poisson") return qm.fock.poisson(p.mean, p.n);
    const out = name === "coherent" ? qm.fock.coherent(p.alpha, p.size) : qm.fock.beamSplitter(psi, p);
    return more === "lost" ? out.lost : place(out, name === "coherent" ? p.at : p.at[0] * p.sizes[1] + p.at[1]);
  }
  const atom = qm.cavity.jaynesCummings(p);
  return name === "level" ? atom.levels(p.n)[p.upper] : atom.excited(qm.fock.coherent(p.alpha, p.size), p.t);
}

/** Of a free field. */
function ofField(qm, name, p) {
  const f = qm.field.scalar(p);
  const [what, part] = name.split(".");
  if (what === "gap") return f.gap;
  if ("k" in p) return f[what](p.k);
  const given = ["phi", "pi", "normals"].filter((key) => key in p).map((key) => p[key]);
  if (p.psi) given.push({ re: p.psi.map(([re]) => re), im: p.psi.map(([, im]) => im) });
  const out = f[what === "zero_point" ? "zeroPoint" : what](...given, qm.Grid.periodic(p), ...("t" in p ? [p.t] : []));
  if (!("at" in p)) return out;
  return (part?.startsWith("psi_") ? out.psi[part.slice(4)] : part ? out[part] : out)[p.at];
}
/** Of atoms in six beams of light. */
function cooled(qm, name, { position, velocity, beam, axis, ...p }) {
  if (name.startsWith("coldest")) return qm.cooling.coldest(p)[name.slice(8)];
  const trap = qm.cooling.trap(p);
  return name === "rates" ? trap.rates(position, velocity)[beam] : name === "force" ? trap.force(position, velocity)[axis] : trap[name];
}

/** Of an oscillator that is watched and steered. */
function watched(qm, name, p) {
  const atom = qm.feedback.oscillator(p);
  if (name.startsWith("step")) {
    const [x, y, xx, pp, xp] = p.state;
    const out = atom.stepper(p).step({ x, p: y, xx, pp, xp }, p);
    return name === "step.record" ? out.record : out.state[p.of];
  }
  const v = name.startsWith("control") ? atom.control(p)[name.slice(8)] : atom[name];
  return "of" in p ? v[p.of] : v;
}

/** Of a flat quantum fluid. */
function ofFluid(qm, name, p) {
  const [head, more] = name.split(".");
  if (head === "vortex_pair") return qm.fluid.vortexPair(p)[more];
  if (head === "damped_mode") return qm.fluid.dampedMode(p)[more];
  if (head === "flat") return qm.fluid.flat(p)[more];
  if (head === "worldlines") {
    const result = qm.fluid.worldlines(p.phases, p.shape, p);
    if (more === "points") return result.paths.reduce((n, path) => n + path.length, 0);
    if (more === "dt") return result.paths.reduce((dt, path) => dt + path.at(-1)[2] - path[0][2], 0);
    return result[more].length;
  }
  if (head === "next_gap") return qm.fluid.nextGap(p.short, p.long, p.prefer_long)[more];
  if (head === "link" || head === "nearest") {
    const { links } = qm.fluid[head](p.before, p.after, p);
    return more === "count" ? links.length : links[0][more];
  }
  const n = p.psi ? [p.psi.re.length, p.psi.re[0].length] : p.n ?? [8, 4];
  const grid = qm.Grid2D.periodic({ n, length: p.length });
  const at = Array.isArray(p.at) ? p.at[0] * grid.ny + p.at[1] : p.at;
  if (head === "box") return qm.fluid.box({ ...p, grid })[at];
  const gas = qm.fluid.gas({ ...p, grid });
  const psi = p.psi && flatten(p.psi);
  const [V, loop, inside] = [p.V, p.loop, p.inside].map((f) => f?.flat() ?? null);
  const place = (f) => ({ re: f.re[at], im: f.im[at] });
  if (head === "spectra_at") return gas.spectraAt(psi, p.k, { inside })[more][0];
  if (head === "spectra") return gas.spectra(psi, { inside })[more][p.ring];
  if (head === "flux") return gas.flux(psi, [p.scale], { V, loop })[more][0];
  if (head === "vortices") return more === "count" ? gas.vortices(psi).length : gas.vortices(psi)[at][more];
  if (head === "frequency") return gas.frequency(p.k);
  if (head === "bogoliubov") return gas.bogoliubov(p.k)[more];
  if (head === "fastest_fading") return gas.fastestFading(p.k, p.time);
  if (head === "longest_step") return gas.longestStep;
  if (head === "energy") return gas.energy(psi, { V });
  if (head === "motion") return gas.motion(psi)[more];
  if (head === "imprint") return place(gas.imprint(psi, p));
  if (head === "settle") return place(gas.settle(psi, { V, time: p.time }));
  if (head !== "loop") return gas[head];
  const watch = gas.loop({ rate: (k) => p.rate * Math.exp(-k * k), time: p.time, most: p.most });
  const density = psi.re.map((v, q) => v * v + psi.im[q] ** 2);
  assert.ok(watch.look(density).every((v) => v === 0));
  const change = p.change.flat();
  return watch.look(density.map((v, q) => v + change[q]))[at];
}

/** Of condensates on a line, coupled levels and bosons on sites, likewise. */
function several(qm, func, p) {
  const [module, name, more] = func.split(".");
  const place = (v, i) => ({ re: v.re[i], im: v.im[i] });
  if (module === "condensate1d") {
    const out = qm.solve1d.condensate({ ...p, grid: qm.Grid.periodic({ n: p.V.length, length: p.length }) })[name];
    return name === "psi" ? out[p.at] : out;
  }
  if (module === "coupled1d") {
    const grid = qm.Grid.periodic({ n: p.start[0].length, length: p.length });
    return place(qm.evolve1d.coupled({ ...p, grid }).step(p.start, p.steps)[p.level], p.at);
  }
  if (module === "levels") {
    const terms = p.terms.map(flatten);
    const H = (x) => qm.matrix.sum(terms.map((T, k) => [x ** k, T]));
    if (name === "evolve") return place(qm.levels.evolve({ H, psi: stateOf(p.psi), times: [p.t], hbar: p.hbar })[0], p.at);
    const { values, vectors } = qm.levels.follow({ H, values: p.values });
    return more === "value" ? values[p.place][p.line] : place(vectors[p.place], p.at * terms[0].re.length ** 0.5 + p.line);
  }
  if (name === "lobe") return qm.hubbard.lobe(p.mu, p);
  const chain = qm.hubbard.chain(p);
  if (name === "evolve" || name === "numbers") {
    const psi = chain.evolve(chain.states.map((_, i) => (i ? 0 : 1)), p.t);
    return name === "evolve" ? place(psi, p.at) : chain.numbers(psi)[p.site];
  }
  const { energy, psi } = chain.ground();
  if (name === "energy") return energy;
  if (name === "ground") return psi[p.at];
  if (name === "variance") return chain.variance(psi)[p.site];
  return name === "coherence" ? place(chain.coherence(psi), p.at[0] * p.sites + p.at[1]) : chain.momentum(psi, p.k);
}

/** Of perturbation theory, likewise. */
function perturbed(qm, name, p) {
  const [H0, V] = [flatten(p.H0), flatten(p.V)];
  if (name.startsWith("mixing")) {
    const { amplitudes, parts } = qm.perturb.mixing(H0, V, p);
    return name === "mixing.part" ? parts[p.at] : amplitudes.re[p.at] ** 2 + amplitudes.im[p.at] ** 2;
  }
  const series = qm.perturb.expand(H0, V, p);
  if (name.startsWith("radius")) return qm.perturb.radius(series.energies)[name.slice(7)];
  const size = series.levels.length;
  if (name.startsWith("at.")) {
    const { values, vectors } = series.at(p.strength, { order: p.upto });
    const q = p.row * size + p.line;
    return name === "at.value" ? values[p.line] : vectors.re[q] ** 2 + vectors.im[q] ** 2;
  }
  if (name === "expand.energy") return series.energies[p.k];
  const { re, im } = series[name.slice(7)][p.k];
  const q = p.at[0] * size + p.at[1];
  return { re: re[q], im: im[q] };
}

/** Of what goes around a formula: units, errors and conventions. */
function around(qm, func, p) {
  const [module, name, more] = func.split(".");
  if (name === "convert") {
    const u = qm.units;
    const own = { recoil: (m, k, base) => u.recoil({ m, k, base: u[base] }), scaled: (m, length, base) => u.scaled({ m, length, base: u[base] }), relativistic: u.relativistic };
    const system = (given) => (Array.isArray(given) ? own[given[0]](...given.slice(1)) : ["SI", "EV_NM_FS", "ATOMIC", "LAB_ATOM"].includes(given) ? u[given] : given);
    return qm[module].convert(p.value, p.quantity, system(p.from), system(p.to));
  }
  if (module === "uncertainty") {
    const f = {
      well: (L, m) => qm.wells.infinite({ L, m }).energy(1), tunnel: (V0, a) => qm.scatter.barrier({ V0, a }).T(1), sum: (x, y) => x + 2 * y, product: (x, y) => x * y, cubic: (x, y) => x ** 3 + y * y,
    }[p.f];
    const errors = p.correlation ? qm.uncertainty.covariance(p.errors, [[1, p.correlation], [p.correlation, 1]]) : p.errors;
    const draws = (p.draws ?? []).values();
    const got = qm.uncertainty.propagate(f, p.values, errors, { method: p.method, samples: p.samples, random: () => draws.next().value })[name === "sigma_error" ? "sigmaError" : name];
    return "at" in p ? got[p.at] : got;
  }
  if (name === "fourier") {
    const F = qm.conventions.fourier({ name: p.name, sign: p.sign, hbar: p.hbar });
    const { k } = F.toCore([p.q], [0]);
    const { q, phi } = F.fromCore(k, qm.packets.freeGaussian({ sigma0: p.sigma0, x0: p.x0, k0: p.k0 }).phi(k));
    assert.ok(Math.abs(q[0] - p.q) < 1e-15);
    return { re: phi.re[0], im: phi.im[0] };
  }
  const { V0, size, layout, zero, m, hbar } = p;
  const well = qm.conventions[`${name}Well`]({ V0, size, layout, zero, m, hbar });
  return well[{ mean_x: "meanX", x_matrix: "xMatrix" }[more] ?? more](...["n", "i", "j", "x"].filter((key) => key in p).map((key) => p[key]));
}

function evaluate(qm, func, p) {
  if (["uncertainty", "conventions"].includes(func.split(".")[0]) || func === "units.convert") {
    const v = around(qm, func.replace(/_(re|im)$/, ""), p);
    return typeof v === "number" ? v : func.endsWith("_im") ? v.im : v.re;
  }
  if (["condensate1d", "coupled1d", "levels", "hubbard"].includes(func.split(".")[0])) {
    const v = several(qm, func.replace(/_(re|im)$/, ""), p);
    return typeof v === "number" ? v : func.endsWith("_im") ? v.im : v.re;
  }
  if (["matrix", "density", "lindblad", "fock", "cavity"].includes(func.split(".")[0])) {
    const v = small(qm, func.replace(/_(re|im)$/, "").replace("beam_splitter", "beamSplitter"), p);
    return typeof v === "number" ? v : func.endsWith("_im") ? v.im : v.re;
  }
  if (func.startsWith("cooling.")) return cooled(qm, func.slice(8), p);
  if (func.startsWith("perturb.")) {
    const v = perturbed(qm, func.slice(8).replace(/_(re|im)$/, ""), p);
    return typeof v === "number" ? v : func.endsWith("_im") ? v.im : v.re;
  }
  if (func === "condensate.slab_mode") return qm.condensate.slabMode(p)[p.of];
  if (func === "feedback.filtered_moments") return qm.feedback.filteredMoments(p)[p.of];
  if (func.startsWith("feedback.")) return watched(qm, func.slice(9), p);
  if (func.startsWith("field.")) return ofField(qm, func.slice(6), p);
  if (func.startsWith("fluid.")) {
    const v = ofFluid(qm, func.slice(6).replace(/_(re|im)$/, ""), p);
    return typeof v === "number" ? v : func.endsWith("_im") ? v.im : v.re;
  }
  const mh = {};
  if ("m" in p) mh.m = p.m;
  if ("hbar" in p) mh.hbar = p.hbar;
  if (func.startsWith("units.")) {
    const [, system, field] = func.split(".");
    return qm.units[system][{ m_e: "mE", m_u: "mU", k_B: "kB" }[field] ?? field];
  }
  switch (func) {
    case "infinite.energy": return qm.wells.infinite({ L: p.L, ...mh }).energy(p.n);
    case "infinite.sigma_x": return qm.wells.infinite({ L: p.L, ...mh }).sigmaX(p.n);
    case "infinite.sigma_p": return qm.wells.infinite({ L: p.L, ...mh }).sigmaP(p.n);
    case "infinite.x_matrix": return qm.wells.infinite({ L: p.L, ...mh }).xMatrix(p.i, p.j);
    case "infinite.psi": return qm.wells.infinite({ L: p.L, ...mh }).psi(p.n, p.x);
    case "infinite.uncertainty": {
      const w = qm.wells.infinite({ L: p.L, ...mh });
      return w.sigmaX(p.n) * w.sigmaP(p.n);
    }
    case "harmonic.energy": return qm.wells.harmonic({ omega: p.omega, ...mh }).energy(p.n);
    case "harmonic.sigma_x": return qm.wells.harmonic({ omega: p.omega, ...mh }).sigmaX(p.n);
    case "harmonic.psi": return qm.wells.harmonic({ omega: p.omega, ...mh }).psi(p.n, p.x);
    case "harmonic.x_matrix": return qm.wells.harmonic({ omega: p.omega, ...mh }).xMatrix(p.i, p.j);
    case "superpose_harmonic.mean_x":
      return qm.superpose({ basis: qm.wells.harmonic({ omega: p.omega, ...mh }), coeffs: p.coeffs }).meanX(p.t);
    case "finite.count": return qm.wells.finite({ V0: p.V0, a: p.a, ...mh }).count;
    case "finite.energy": return qm.wells.finite({ V0: p.V0, a: p.a, ...mh }).boundStates()[p.n - 1].E;
    case "finite.psi": return qm.wells.finite({ V0: p.V0, a: p.a, ...mh }).psi(p.n, p.x);
    case "barrier.T": return qm.scatter.barrier({ V0: p.V0, a: p.a, ...mh }).T(p.E);
    case "barrier.T_wide": return qm.scatter.barrier({ V0: p.V0, a: p.a, ...mh }).TWide(p.E);
    case "well.T": return qm.scatter.well({ V0: p.V0, a: p.a, ...mh }).T(p.E);
    case "step.T": return qm.scatter.step({ V0: p.V0, ...mh }).T(p.E);
    case "piecewise.T": return qm.scatter.piecewise({ edges: p.edges, V: p.V, ...mh }).solve(p.E).T;
    case "cat.wigner":
    case "cat.density":
    case "cat.mean_n":
    case "cat.purity": {
      const c = qm.phaseSpace.cat({ alpha: p.alpha, phase: p.phase, kappa: p.kappa, omega: p.omega, ...mh });
      if (func === "cat.wigner") return c.wigner([p.x], [p.p], p.t)[0];
      return func === "cat.density" ? c.density(p.x, p.t) : c[func === "cat.mean_n" ? "meanN" : "purity"](p.t);
    }
    case "hydrogen.energy": return qm.hydrogen({ Z: p.Z, k: p.k, ...mh }).energy(p.n);
    case "hydrogen.mean_r": return qm.hydrogen({ Z: p.Z, k: p.k, ...mh }).meanR(p.n, p.l);
    case "hydrogen.radial": return qm.hydrogen({ Z: p.Z, k: p.k, ...mh }).radial(p.n, p.l, p.r);
    case "hydrogen.polar": return qm.hydrogen().polar(p.l, p.m, p.u);
    case "hydrogen.x_matrix": return qm.hydrogen(p).positionMatrix(p.s1, p.s2)[0].re;
    case "hydrogen.z_matrix": return qm.hydrogen(p).positionMatrix(p.s1, p.s2)[2].re;
    case "qubit.rabi": return qm.qubit.rabi(p);
    case "qubit.ramsey": return qm.qubit.ramsey(p);
    case "qubit.rotate": return qm.qubit.rotate(p.v, p)["xyz".indexOf(p.axis)];
    case "bell.pp": return qm.bell.probabilities(p.a, p.b, p.visibility).pp;
    case "bell.local_correlation": return qm.bell.localCorrelation(p.a, p.b);
    case "eraser.plus":
    case "eraser.minus": return qm.eraser.slits(p).joint(p.x, p)[func.slice(7)];
    case "ghost.joint": return qm.ghost[p.kind](p).joint(p.plane, p.first, p.second);
    case "ghost.image": return qm.ghost[p.kind](p).image(p.plane, p.rects, [p.x], [p.y])[0];
    case "paths.kernel_re":
    case "paths.kernel_im": return qm.paths.free(p).kernel(p.a, p.b)[func.slice(-2)];
    case "paths.opening_re":
    case "paths.opening_im": return qm.paths.kinked(p).opening(p.a, p.b, p.y0, p.y1)[func.slice(-2)];
    case "paths.mean_arrow_re":
    case "paths.mean_arrow_im": return qm.paths.meanArrow(p)[func.slice(-2)];
    case "hom.coincidence": return qm.hom.probabilities(qm.hom.overlap(p.delay, p), p).coincidence;
    case "hom.overlap": return qm.hom.overlap(p.delay, p);
    case "hom.classical": return qm.hom.classical(p.overlap, p);
    case "frames.change":
    case "frames.purity": {
      const seen = qm.frames.change({ re: p.re.flat(), im: p.im.flat() });
      return func === "frames.purity" ? qm.frames.purity(seen) : seen.re[p.at[0] * p.re.length + p.at[1]];
    }
    case "lattice.energy":
    case "lattice.velocity": return qm.lattice.optical(p)[func.slice(8)](p.k, p.band);
    case "lattice.width":
    case "lattice.gap": return qm.lattice.optical(p)[func.slice(8)];
    case "lattice.bloch_period": return qm.lattice.optical(p).blochPeriod(p.force);
    case "lattice.swing":
    case "lattice.zener": return qm.lattice.optical(p)[func.slice(8)](p.force);
    case "grover.success": return qm.grover.search(p).success(p.steps);
    case "grover.classical": return qm.grover.search(p).classical(p.looks);
    case "grover.marked_re":
    case "grover.marked_im":
    case "grover.rest_re":
    case "grover.rest_im": return qm.grover.search(p).amplitudes(p.steps)[func.slice(7, -3)][func.slice(-2)];
    case "shor.probability": return qm.shor.register(p).probability(p.reading);
    case "shor.amplitude_re":
    case "shor.amplitude_im": return qm.shor.register(p).amplitude(p.reading, p)[func.slice(-2)];
    case "shor.chance": return qm.shor.chance(p);
    case "ions.both0":
    case "ions.odd":
    case "ions.both1": return qm.ions.gate(p).populations(p.t)[func.slice(5)];
    case "ions.fidelity": return qm.ions.gate(p).fidelity(p.t);
    case "ions.displacement_re":
    case "ions.displacement_im": return qm.ions.gate(p).displacement(p.t)[func.slice(-2)];
    case "ions.phase": return qm.ions.gate(p).phase(p.t);
    case "zeno.driven": return qm.zeno.driven(p);
    case "zeno.population": return qm.zeno.population(p);
    case "zeno.watched": return qm.zeno.decay(p).watched(p.t, p.n);
    case "zeno.amplitude_re":
    case "zeno.amplitude_im": return qm.zeno.decay(p).amplitude(p.t)[func.slice(-2)];
    case "hbt.filling": return qm.hbt.filling({ ...p, length: qm.hbt.length(p) });
    case "hbt.g2": return qm.hbt.g2(p.distance, { ...p, length: qm.hbt.length(p) });
    case "spin.rotation": return qm.spin.rotation(p)[p.at[0] * (2 * p.j + 1) + p.at[1]];
    case "spin.matrices_re":
    case "spin.matrices_im": return qm.spin.matrices(p.j)[p.axis][func.slice(-2)][p.at[0] * (2 * p.j + 1) + p.at[1]];
    case "spin.kernel": return qm.spin.kernel(p.j, p.s)[p.at];
    case "spin.evolve_re":
    case "spin.evolve_im":
    case "spin.moments.arrow":
    case "spin.moments.spread":
    case "spin.squeezing.mean":
    case "spin.squeezing.least":
    case "spin.squeezing.most":
    case "spin.squeezing.tilt":
    case "spin.squeezing.wineland":
    case "spin.squeezing.fisher": {
      const up = qm.spin.rotation({ j: p.n / 2, angle: Math.PI / 2 }).filter((_, i) => i % (p.n + 1) === 0);
      const state = qm.spin.evolve(up, p);
      if (func.startsWith("spin.evolve")) return state[func.slice(-2)][p.at];
      if (func.startsWith("spin.squeezing")) return qm.spin.squeezing(state)[func.slice(15)];
      return p.at.reduce((v, i) => v[i], qm.spin.moments(state)[func.slice(13)]);
    }
    case "spin.twist.mean":
    case "spin.twist.least":
    case "spin.twist.most":
    case "spin.twist.tilt":
    case "spin.twist.wineland": return qm.spin.twist(p)[func.slice(11)];
    case "fermi.integral": return qm.fermi.integral(p.order, p.u);
    case "fermi.chemical": return qm.fermi.trap(p).chemical(p.t);
    case "fermi.energy": return qm.fermi.trap(p).energy(p.t);
    case "fermi.occupation": return qm.fermi.trap(p).occupation(p.E, p.t);
    case "fermi.cloud": return qm.fermi.trap(p).cloud(p.t, p.flight)[0];
    case "fermi.column": return qm.fermi.trap(p).column([p.x], [p.y], p)[0];
    case "condensate.polylog": return qm.condensate.polylog(p.order, p.z);
    case "condensate.fraction": return qm.condensate.trap(p).fraction(p.t);
    case "condensate.core":
    case "condensate.thermal": return qm.condensate.trap(p).column([p.x], [p.y], p)[func.slice(11)][0];
    case "condensate.scales": return qm.condensate.trap(p).scales(p.flight)[p.along === "axial" ? 0 : 1];
    case "teleport.arrow": return qm.teleport.arrows(p.v, p)[p.answer]["xyz".indexOf(p.axis)];
    case "teleport.swap": return qm.teleport.swap(p.first, p.second)[p.answer]["xyz".indexOf(p.axis)];
    case "teleport.intact": return qm.teleport.intact(p.quality, p.qubits);
    case "teleport.register": {
      const { re, im } = qm.teleport.register({ re: p.re, im: p.im }, p.answers);
      const [i, j] = p.at;
      return p.part === "re" ? re[i] * re[j] + im[i] * im[j] : im[i] * re[j] - re[i] * im[j];
    }
    case "bragg.share":
    case "bragg.turn": {
      const { orders, re, im } = qm.bragg.pulse({ ...p, step: 0.005 }).amplitudes(p.offset);
      const at = (m) => [re, im].map((v) => v[orders.indexOf(m)]);
      if (func === "bragg.share") return at(p.m).reduce((s, v) => s + v * v, 0);
      const [[a, b], [c, d]] = [at(p.order), at(-p.order)];
      return Math.atan2(b * c - a * d, a * c + b * d);
    }
    case "gaussian.sigma": return qm.packets.freeGaussian({ sigma0: p.sigma0, ...mh }).sigma(p.t);
    case "gaussian.mean_x": return qm.packets.freeGaussian({ sigma0: p.sigma0, x0: p.x0, k0: p.k0, ...mh }).meanX(p.t);
    case "gaussian.psi_re":
    case "gaussian.psi_im": {
      const v = qm.packets.freeGaussian({ sigma0: p.sigma0, x0: p.x0, k0: p.k0, ...mh }).psi(p.x, p.t);
      return func.endsWith("re") ? v.re : v.im;
    }
    case "gaussian.phi_re":
    case "gaussian.phi_im": {
      const v = qm.packets.freeGaussian({ sigma0: p.sigma0, x0: p.x0, k0: p.k0, ...mh }).phi(p.k, p.t);
      return func.endsWith("re") ? v.re : v.im;
    }
    case "box.phi": return qm.fourier.box({ a: p.a }).phi(p.k);
    case "box.series_coeff": return qm.fourier.box({ a: p.a }).seriesCoeff(p.n, p.L);
    case "superpose.mean_energy": return qm.superpose({ basis: qm.wells.infinite({ L: p.L, ...mh }), coeffs: p.coeffs }).meanEnergy;
    case "superpose.delta_energy": return qm.superpose({ basis: qm.wells.infinite({ L: p.L, ...mh }), coeffs: p.coeffs }).deltaEnergy;
    case "superpose.mean_x": return qm.superpose({ basis: qm.wells.infinite({ L: p.L, ...mh }), coeffs: p.coeffs }).meanX(p.t);
    case "superpose.beat_period": return qm.superpose({ basis: qm.wells.infinite({ L: p.L, ...mh }), coeffs: p.coeffs }).beatPeriod(p.i, p.j);
    case "superpose.psi_map_re":
    case "superpose.psi_map_im":
      return qm.superpose({ basis: qm.wells.infinite({ L: p.L, ...mh }), coeffs: p.coeffs }).psiMap(p.x, p.t)[func.slice(-2)][p.at[0] * p.x.length + p.at[1]];
    case "solve1d.eigen":
    case "solve1d.shoot": {
      const grid = qm.Grid.dirichlet({ n: p.V.length, xMin: p.x_min, xMax: p.x_max });
      if (func === "solve1d.shoot") return qm.solve1d.shoot({ V: p.V, grid, E: p.E, ...mh }).mismatch;
      return qm.solve1d.eigen({ V: p.V, grid, count: p.level + 1, ...mh }).energies[p.level];
    }
    case "solve2d.eigen": {
      const grid = qm.Grid2D.periodic({ n: [p.V.length, p.V[0].length], length: p.length });
      return qm.solve2d.eigen({ V: p.V.flat(), grid, region: p.region?.flat(), count: p.level + 1, ...mh }).energies[p.level];
    }
    case "evolve1d.step_re":
    case "evolve1d.step_im": {
      const grid = qm.Grid.periodic({ n: p.V.length, length: p.length });
      return qm.evolve1d.splitStep({ grid, V: p.V, dt: p.dt, g: p.g, ...mh }).step(p.start, p.steps)[func.slice(-2)][p.at];
    }
    case "evolve2d.step_re":
    case "evolve2d.step_im": {
      const grid = qm.Grid2D.periodic({ n: [p.V.length, p.V[0].length], length: p.length });
      const A = p.A?.map((a) => a.flat());
      const out = qm.evolve2d.splitStep({ grid, V: p.V.flat(), dt: p.dt, ...(A && { A }), ...(p.g && { g: p.g }), ...mh }).step(p.start.flat(), p.steps);
      return out[func.slice(-2)][p.at[0] * grid.ny + p.at[1]];
    }
    case "evolve2d.flux_tube": {
      const grid = qm.Grid2D.periodic({ n: p.n, length: p.length });
      return qm.evolve2d.fluxTube({ ...p, grid })["xy".indexOf(p.axis)][p.at[0] * grid.ny + p.at[1]];
    }
    case "phase_space.wigner": {
      const grid = qm.Grid.periodic(p);
      const psi = qm.packets.freeGaussian({ sigma0: p.sigma0, x0: p.x0, k0: p.k0 }).psi(grid.x);
      return qm.phaseSpace.wigner({ psi, grid, p: [p.p], hbar: p.hbar })[p.at];
    }
    default: throw new Error(`no evaluator for ${func}`);
  }
}

// --- helpers -------------------------------------------------------------------------------------------------------------
const close = (a, b, rel, abs = 0) => Math.abs(a - b) <= abs + rel * Math.abs(b);
const maxAbsDiff = (a, b) => {
  let m = 0;
  for (let i = 0; i < a.re.length; i++) m = Math.max(m, Math.hypot(a.re[i] - b.re[i], a.im[i] - b.im[i]));
  return m;
};
function rng(seed) {
  let s = seed >>> 0;
  return () => {
    s = (s * 1664525 + 1013904223) >>> 0;
    return s / 2 ** 32 - 0.5;
  };
}
const norm2 = (g, p) => {
  let s = 0;
  for (let i = 0; i < p.re.length; i++) s += p.re[i] ** 2 + p.im[i] ** 2;
  return s;
};

const loaded = {};

// --- the suite ---------------------------------------------------------------------------------------------------------------
for (const name of wanted) {
  const qm = await impls[name]();
  if (!qm) {
    if (process.env.QMKIT_STRICT === "1") throw new Error(`${name} is not built`);
    test(`${name}: not built`, { skip: true }, () => {});
    continue;
  }
  loaded[name] = qm;

  test(`${name}: extreme masses keep representable mode frequencies and energies`, () => {
    const relative = (x, target) => assert.ok(Math.abs(x / target - 1) < 2e-14, `${x} vs ${target}`);
    const mode = qm.condensate.slabMode({ height: 1, coupling: 1e-200, density: 1, m: 1e200, k: 1e-100 });
    relative(mode.speed, 1e-200);
    relative(mode.omega, 1e-300);
    // Sound and recoil are each 3/8 of the smallest positive double.
    const k = 2 ** -537;
    const edge = qm.condensate.slabMode({ height: 1, coupling: 9 * k / 64, density: k, k: -k, hbar: 0.75 });
    assert.equal(edge.omega, Number.MIN_VALUE);
    const free = qm.condensate.slabMode({ height: 1, coupling: 0, density: 1, m: 1e308, k: 1e100, hbar: 1e210 });
    relative(free.omega, 5e101);
    const loop = { omega: 1e-100, gain: 1, bandwidth: 1, noise: 2e-200, m: 1e200 };
    const r = qm.feedback.filteredMoments(loop);
    relative(r.inferred, 1e-200);
    relative(r.potential, 5e-201);
    relative(r.kinetic, 0.5);
    relative(qm.feedback.filteredMoments({ ...loop, gain: 1e-200, omega: 1e100 }).inferred, 1);
  });

  test(`${name}: a planar mode and its energy under filtered feedback`, () => {
    const slab = { height: 2, coupling: 2, density: 1, k: 1 };
    const mode = qm.condensate.slabMode(slab);
    assert.equal(mode.speed, 1);
    assert.equal(mode.omega, qm.condensate.slabMode({ ...slab, height: 1, coupling: 1, k: -1 }).omega);
    assert.equal(qm.condensate.slabMode({ ...slab, profile: "sine" }).planar, 1.5);
    assert.equal(qm.condensate.slabMode({ ...slab, k: 0 }).omega, 0);
    const loop = { omega: mode.omega, gain: 0.5, bandwidth: 3, noise: 0.2 };
    const r = qm.feedback.filteredMoments(loop);
    assert.ok(Math.abs(r.total / r.inferred - 1.6) < 1e-14);
    assert.ok(Object.values(qm.feedback.filteredMoments({ ...loop, noise: 0 })).every((v) => v === 0));
    for (const bad of [{ height: 0 }, { k: NaN }, { profile: "other" }, { density: -1 }, { coupling: -1 }, { m: Infinity }]) {
      assert.throws(() => qm.condensate.slabMode({ ...slab, ...bad }), RangeError);
    }
    for (const bad of [{ omega: 0 }, { gain: -1 }, { bandwidth: Infinity }, { noise: -1 }, { m: 0 }]) {
      assert.throws(() => qm.feedback.filteredMoments({ ...loop, ...bad }), RangeError);
    }
  });

  test(`${name}: oracle (${rows.length} rows)`, () => {
    for (const row of rows) {
      const got = Number(evaluate(qm, row.func, JSON.parse(row.params)));
      const want = Number(row.expected);
      const tol = Number(row.atol) + Number(row.rtol) * Math.abs(want);
      assert.ok(Math.abs(got - want) <= tol, `${row.id}: got ${got}, want ${want} (diff ${(got - want).toExponential(3)}, tol ${tol.toExponential(1)})`);
    }
  });

  test(`${name}: grid axes`, () => {
    for (const n of [64, 100, 101, 128]) {
      const g = qm.Grid.periodic({ n, length: 10, center: 1 });
      assert.ok(close(g.x[0], -4, 1e-15) && close(g.x[1] - g.x[0], g.dx, 1e-12));
      assert.equal(g.k[Math.floor(n / 2)], 0);
      assert.ok(close(g.k[1] - g.k[0], (2 * Math.PI) / 10, 1e-12));
      const d = qm.Grid.dirichlet({ n, xMin: -1, xMax: 2 });
      assert.ok(close(d.dx, 3 / (n + 1), 1e-15) && close(d.x[n - 1], 2 - d.dx, 1e-14));
    }
  });

  test(`${name}: the integral of a complex function`, () => {
    // The sum of ψe^{−ikx} over x is the wavefunction's transform at k, with a real and an imaginary part.
    const near = (a, b) => assert.ok(Math.hypot(a.re - b.re, a.im - b.im) < 1e-12, `${a.re} + ${a.im}i, not ${b.re} + ${b.im}i`);
    const times = (a, b) => ({ re: a.re * b.re - a.im * b.im, im: a.re * b.im + a.im * b.re });
    const g = qm.Grid2D.periodic({ n: [128, 64], length: [30, 24] });
    const fx = qm.packets.freeGaussian({ sigma0: 1.3, x0: 0.9, k0: 0.8 });
    const fy = qm.packets.freeGaussian({ sigma0: 1.1, x0: -0.4, k0: -0.6 });
    const [a, b] = [fx, fy].map((f) => times(f.phi(0.5), { re: Math.sqrt(2 * Math.PI), im: 0 }));
    const turning = (f, x) => {
      const parts = Array.from(x, (v) => times(f.psi(v), { re: Math.cos(v / 2), im: -Math.sin(v / 2) }));
      return { re: Float64Array.from(parts, (z) => z.re), im: Float64Array.from(parts, (z) => z.im) };
    };
    const psi = turning(fx, g.gx.x);
    assert.ok(Math.abs(a.im) > 0.2);
    near(g.gx.integrate(psi), a);
    near(g.gx.integrate({ re: Array.from(psi.re), im: Array.from(psi.im) }), a);
    assert.ok(close(g.gx.integrate(psi.re), a.re, 1e-12));
    const both = g.product(psi, turning(fy, g.gy.x));
    near(g.integrate(both), times(a, b));
    assert.ok(close(g.integrate(both.im), times(a, b).im, 1e-12));
    const turned = ({ re, im }) => ({ re: im.map((v) => -2 * v), im: re.map((v) => 2 * v) });
    near(g.gx.overlap(psi, turned(psi)), { re: 0, im: 2 });
    near(g.overlap(both, turned(both)), { re: 0, im: 2 });
    const d = qm.Grid.dirichlet({ n: 10, xMin: 0, xMax: 1 });
    for (const f of [() => g.gx.integrate(psi.re.slice(1)), () => g.gx.integrate({ re: psi.re, im: psi.im.slice(1) }), () => d.integrate(new Float64Array(11)),
      () => g.integrate(psi), () => g.integrate(psi.re)]) assert.throws(f, RangeError);
  });

  test(`${name}: transforms are unitary and invert`, () => {
    const r = rng(7);
    for (const n of [8, 31, 64, 100, 255, 256, 300]) {
      const g = qm.Grid.periodic({ n, length: 7.5, center: 0.4 });
      const psi = { re: Float64Array.from({ length: n }, r), im: Float64Array.from({ length: n }, r) };
      const phi = g.toK(psi);
      assert.ok(close(norm2(g, phi) * g.dk, norm2(g, psi) * g.dx, 1e-12), `Parseval n=${n}`);
      assert.ok(maxAbsDiff(g.fromK(phi), psi) < 1e-12, `round trip n=${n}`);
    }
  });

  test(`${name}: transform of a Gaussian matches its closed form`, () => {
    for (const n of [256, 255]) {
      const g = qm.Grid.periodic({ n, length: 40, center: 0.7 });
      const pk = qm.packets.freeGaussian({ sigma0: 1.3, x0: 0.9, k0: 1.5 });
      const phi = g.toK(pk.psi(g.x));
      assert.ok(maxAbsDiff(phi, pk.phi(g.k)) < 1e-12);
      const m = g.momentsK(phi);
      assert.ok(close(m.mean, 1.5, 1e-10) && close(m.sigma, pk.sigmaK, 1e-10));
    }
  });

  test(`${name}: moments, overlaps, wells`, () => {
    const g = qm.Grid.periodic({ n: 512, length: 60 });
    const pk = qm.packets.freeGaussian({ sigma0: 2, x0: -3, k0: 0.5 });
    const m = g.moments(pk.psi(g.x));
    assert.ok(close(m.norm, 1, 1e-12) && close(m.mean, -3, 1e-12) && close(m.sigma, 2, 1e-12));
    const w = qm.wells.infinite({ L: 3 });
    const d = qm.Grid.dirichlet({ n: 400, xMin: 0, xMax: 3 });
    const o = d.overlap(w.psi(1, d.x), w.psi(2, d.x));
    assert.ok(Math.hypot(o.re, o.im) < 1e-12);
    const f = qm.wells.finite({ V0: 20, a: 1 });
    assert.equal(f.count, Math.ceil((2 * f.gamma0) / Math.PI));
    for (const V0 of [1e-4, 1e-12, 1e-16, 1e-20]) assert.ok(close(qm.wells.finite({ V0, a: 1 }).boundStates()[0].E, -2 * V0 ** 2, 4 * V0 + 1e-13), `a well that hardly holds: ${V0}`);
    for (const quarters of [1, 2, 3, 4]) {
      const just = qm.wells.finite({ V0: ((quarters * Math.PI) / 2) ** 2 / 2 * (1 + 2.3e-16), a: 1 }); // the last level just fits
      assert.ok(just.boundStates().every((s) => s.kappa > 0) && Number.isFinite(just.psi(just.count, 4)), `${quarters} quarter waves`);
    }
    const dd = qm.Grid.dirichlet({ n: 60000, xMin: -80, xMax: 80 });
    for (let i = 1; i <= f.count; i++) {
      for (let j = 1; j <= f.count; j++) {
        const a = f.psi(i, dd.x);
        const b = f.psi(j, dd.x);
        let s = 0;
        for (let q = 0; q < a.length; q++) s += a[q] * b[q];
        assert.ok(Math.abs(s * dd.dx - (i === j ? 1 : 0)) < 1e-6, `finite well <${i}|${j}>`);
      }
    }
  });

  test(`${name}: scattering closed forms agree with the transfer matrix`, () => {
    const r = rng(11);
    for (let trial = 0; trial < 200; trial++) {
      const V0 = 10 * (r() + 0.51);
      const a = 3 * (r() + 0.52);
      const E = 20 * (r() + 0.501);
      const s = qm.scatter.piecewise({ edges: [0, a], V: [0, V0, 0] }).solve(E);
      assert.ok(close(s.T, qm.scatter.barrier({ V0, a }).T(E), 1e-9, 1e-300) && close(s.T + s.R, 1, 1e-9));
      const s2 = qm.scatter.piecewise({ edges: [-a, a], V: [0, -V0, 0] }).solve(E);
      assert.ok(close(s2.T, qm.scatter.well({ V0, a }).T(E), 1e-9));
      const s3 = qm.scatter.piecewise({ edges: [0], V: [0, V0 - 10] }).solve(E);
      assert.ok(close(s3.T, qm.scatter.step({ V0: V0 - 10 }).T(E), 1e-9, 1e-15) && close(s3.T + s3.R, 1, 1e-9));
    }
    const sol = qm.scatter.piecewise({ edges: [-1, 0, 0.7], V: [0, -2, 3, 0.5] }).solve(1.4);
    for (const e of [-1, 0, 0.7]) {
      const lo = sol.psi(e - 1e-9);
      const hi = sol.psi(e + 1e-9);
      assert.ok(Math.hypot(lo.re - hi.re, lo.im - hi.im) < 1e-7);
    }
    const arr = sol.psi(Float64Array.of(-2, 0.3, 5));
    assert.equal(arr.re.length, 3);
    assert.throws(() => qm.scatter.well({ V0: 1, a: 1 }).T(0), RangeError);
  });

  test(`${name}: superposition, a 1/3 + 2/3 mix`, () => {
    const w = qm.wells.infinite({ L: 1 });
    const s = qm.superpose({ basis: w, coeffs: [1, Math.SQRT2] });
    const E1 = w.energy(1);
    assert.ok(close(s.probabilities[0], 1 / 3, 1e-14) && close(s.meanEnergy, 3 * E1, 1e-14));
    assert.ok(close(s.deltaEnergy, Math.SQRT2 * E1, 1e-13));
    const T = s.beatPeriod(1, 2);
    for (const t of [0, 0.3 * T, T]) {
      const want = 0.5 - ((32 * Math.SQRT2) / (27 * Math.PI ** 2)) * Math.cos((2 * Math.PI * t) / T);
      assert.ok(close(s.meanX(t), want, 1e-12));
    }
    const d = qm.Grid.dirichlet({ n: 3000, xMin: 0, xMax: 1 });
    assert.ok(close(d.moments(s.psi(d.x, 0.3 * T)).mean, s.meanX(0.3 * T), 1e-6));
    const fs = qm.superpose({ basis: qm.wells.finite({ V0: 10, a: 1 }), coeffs: [1, { re: 0, im: 1 }] });
    assert.throws(() => fs.meanX(0), RangeError);
  });

  test(`${name}: eigen solver converges at second order and matches wells`, () => {
    const w = qm.wells.infinite({ L: 1 });
    const errs = [];
    for (const n of [99, 199, 399]) {
      const d = qm.Grid.dirichlet({ n, xMin: 0, xMax: 1 });
      const r = qm.solve1d.eigen({ V: new Float64Array(n), grid: d, count: 3 });
      errs.push(Math.abs(r.energies[2] - w.energy(3)));
      r.states.forEach((psi, i) => {
        let s = 0;
        let worst = 0;
        const exact = w.psi(i + 1, d.x);
        for (let j = 0; j < n; j++) {
          s += psi[j] * psi[j];
          worst = Math.max(worst, Math.abs(psi[j] - exact[j]));
        }
        assert.ok(close(s * d.dx, 1, 1e-12) && worst < 0.05);
      });
    }
    assert.ok(errs[0] / errs[1] > 3.8 && errs[0] / errs[1] < 4.2);
    const d = qm.Grid.dirichlet({ n: 1500, xMin: -10, xMax: 10 });
    const r = qm.solve1d.eigen({ V: d.x.map((x) => 0.5 * x * x), grid: d, count: 4 });
    [0.5, 1.5, 2.5, 3.5].forEach((E, i) => assert.ok(close(r.energies[i], E, 1e-4)));
    const fw = qm.wells.finite({ V0: 10, a: 1 });
    const g = qm.Grid.dirichlet({ n: 1999, xMin: -8, xMax: 8 });
    const rf = qm.solve1d.eigen({ V: g.x.map((x) => (Math.abs(x) < 1 ? -10 : 0)), grid: g, count: fw.count });
    fw.boundStates().forEach((s, i) => assert.ok(Math.abs(rf.energies[i] - s.E) < 0.05));
  });

  test(`${name}: every level has a state of its own, however close the next one is`, () => {
    const own = (n, V, count) => {
      const grid = qm.Grid.dirichlet({ n, xMin: -5, xMax: 5 });
      const { energies, states } = qm.solve1d.eigen({ V: Float64Array.from(grid.x, V), grid, count });
      states.forEach((a, i) =>
        states.slice(0, i + 1).forEach((b, k) => {
          const overlap = a.reduce((sum, v, j) => sum + v * b[j], 0) * grid.dx;
          assert.ok(Math.abs(overlap - (i === k)) < 1e-12, `${n} points: states ${k} and ${i} have the overlap ${overlap}`);
        }));
      return energies;
    };
    // Two wells with a wall between them. Its left and right states differ by less than rounding from a height of about 200.
    for (const wall of [100, 400, 1e4]) {
      const [a, b] = own(199, (x) => (Math.abs(x) < 1 ? wall : 0), 6);
      assert.ok(b - a >= 0 && b - a < 1e-12);
    }
    own(299, (x) => ((((x + 5) * 10) | 0) % 10 < 3 ? 1e4 : 0), 20); // and ten in a row
    for (const wall of [1e8, 1e12, 1e16]) for (const n of [5, 9, 19]) own(n, (x) => (Math.round((x + 5) * (n + 1) / 10) % 2 ? 0 : wall), (n + 1) / 2); // points shut off from each other
    // The middle level of an empty box falls on the diagonal of the matrix to the last bit.
    for (const n of [1, 2, 3, 4, 5, 7, 40, 41]) own(n, () => 0, n);
  });

  test(`${name}: eigenstates on a plane, between walls of any shape`, () => {
    // In a box from one end of the grid to the other, the stencil has levels in closed form.
    for (const [n, length] of [[[24, 24], [3, 3]], [[20, 60], [1, 4]], [[5, 4], [1, 1]]]) {
      const grid = qm.Grid2D.periodic({ n, length });
      const [a, b] = n.map((k, i) => Array.from({ length: k - 1 }, (_, p) => (1.69 / (0.7 * (length[i] / k) ** 2)) * (1 - Math.cos((Math.PI * (p + 1)) / k))));
      const want = a.flatMap((u) => b.map((v) => u + v)).sort((u, v) => u - v);
      const count = Math.min(20, want.length);
      const r = qm.solve2d.eigen({ V: new Float64Array(grid.size), grid, m: 0.7, hbar: 1.3, count });
      r.energies.forEach((E, i) => assert.ok(Math.abs(E / want[i] - 1) < 1e-11, `level ${i}: ${E}, wanted ${want[i]}`));
      r.states.forEach((u, i) => r.states.forEach((v, j) => assert.ok(Math.abs(grid.overlap(u, v).re - (i === j)) < 1e-10)));
    }
    const h = 1 / 45;
    const disc = [2.404825557695773, 3.831705970207512, 3.831705970207512, 5.135622301840683, 5.135622301840683, 5.520078110286311].map((k) => (k * k) / 2);
    const half = [5, 10, 13, 17, 20, 25].map((k) => (k * Math.PI ** 2) / 2);
    for (const [step, inside, want] of [[2 * h, (x, y) => 1 - Math.hypot(x, y), disc], [h, (x, y) => Math.min(x + 0.5, y + 0.5, -(x + y) / Math.SQRT2), half]]) {
      const grid = qm.Grid2D.periodic({ n: 70, length: 70 * step, center: [0.31 * step, 0.17 * step] });
      const region = Float64Array.from({ length: grid.size }, (_, q) => inside(grid.x[Math.floor(q / 70)], grid.y[q % 70]));
      const { energies, states } = qm.solve2d.eigen({ V: new Float64Array(grid.size), grid, region, count: 6 });
      energies.forEach((E, i) => assert.ok(Math.abs(E / want[i] - 1) < (i ? 0.007 : 0.0015), `level ${i}: ${E}, wanted ${want[i]}`));
      for (const psi of states) assert.ok(close(grid.norm(psi), 1, 1e-12) && psi.every((v, q) => region[q] > 0 || v === 0));
    }
    const grid = qm.Grid2D.periodic({ n: [8, 6], length: 4 });
    const V = new Float64Array(48);
    for (const bad of [{ V: V.slice(1) }, { region: V.slice(1) }, { region: V }, { m: 0 }, { count: 0 }, { count: 36 }]) {
      assert.throws(() => qm.solve2d.eigen({ V, grid, ...bad }), RangeError, Object.keys(bad)[0]);
    }
    assert.throws(() => qm.solve2d.eigen({ V: new Float64Array(8), grid: qm.Grid.periodic({ n: 8, length: 1 }) }), RangeError);
  });

  test(`${name}: harmonic oscillator states and the ψ0 + ψ1 swing`, () => {
    const ho = qm.wells.harmonic({ omega: 2, m: 0.5, hbar: 1.3 });
    const d = qm.Grid.dirichlet({ n: 8000, xMin: -12 * ho.x0, xMax: 12 * ho.x0 });
    const ns = [0, 1, 7, 30];
    const st = ns.map((n) => ho.psi(n, d.x));
    for (let i = 0; i < ns.length; i++) {
      for (let j = 0; j < ns.length; j++) {
        const g = d.integrate(st[i].map((v, k) => v * st[j][k]));
        assert.ok(Math.abs(g - (i === j ? 1 : 0)) < 1e-9, `<${ns[i]}|${ns[j]}> = ${g}`);
      }
    }
    assert.ok(close(ho.sigmaX(0) * ho.sigmaP(0), 0.65, 1e-14));
    assert.throws(() => ho.energy(-1), RangeError);
    const w = qm.wells.harmonic({ omega: 3 });
    const s = qm.superpose({ basis: w, coeffs: [1, 1] });
    assert.ok(close(s.meanEnergy, 3, 1e-14));
    assert.ok(close(s.meanX(0), w.x0 / Math.SQRT2, 1e-14));
    assert.ok(close(s.meanX(Math.PI / 3), -w.x0 / Math.SQRT2, 1e-12));
  });

  test(`${name}: a slow decay and close looks keep their digits`, () => {
    // Where the rate, or what one look finds gone, is lost beside 1. The values are mpmath's, with 80 digits.
    const near = (got, want, by) => assert.ok(Math.abs(got / want - 1) < by, `${got}, not ${want}`);
    const { decay } = qm.zeno;
    near(decay({ rate: 1e-12, width: 1 }).amplitude(1e12).re, 0.60653065971278506, 1e-14);
    near(decay({ rate: 1e-9, width: 2, detuning: -3000 }).survival(5e15), 0.10836813025204759, 1e-11);
    for (const [rate, width, detuning, interval, want] of [[0.5, 1, 0, 1e-3, 2.4991669790417188e-4], [1e-12, 1, 0, 1, 3.6787944117146191e-13],
      [1, 1, 5, 1e-7, 4.9999998333332373e-8], [1e-9, 2, -3000, 1e-3, 4.4218312328891555e-13], [1, 1, 0, 1e-10, 4.9999999998333335e-11]]) {
      const d = decay({ rate, width, detuning });
      near(d.watchedRate(interval), want, 1e-11);
      near(d.watched(1e9 * interval, 1e9), Math.exp(-1e9 * interval * want), 1e-10);
    }
    assert.equal(decay({ rate: 3, width: 1 }).watched(0, 5), 1);
    // A level that swings back and forth many times before it decays.
    for (const rate of [0.6, 7, 1e6, 2 ** 104]) assert.ok([0.1, 1, 2.7].every((t) => Math.abs(decay({ rate, width: 1 }).amplitude(t).im) < 1e-15));
    const fast = decay({ rate: 2 ** 105, width: 1 });
    near(fast.survival(1), Math.exp(-1) * Math.cos(2 ** 52) ** 2, 1e-9);
    near(fast.watched(1, 1), fast.survival(1), 1e-9);
  });

  test(`${name}: high states do not vanish`, () => {
    // Where a Gaussian, a factorial or a power alone is 0 or infinite. The values are mpmath's, with 60 digits or more.
    const ho = qm.wells.harmonic({ omega: 1 });
    for (const [n, x, want] of [[1000, 40, 0.17225052073279226983], [1000, 39, -0.12534735198805574693], [2000, 60.5, -0.047914834383356318152],
      [5000, -70.25, -0.0011406003494685790334]]) assert.ok(close(ho.psi(n, x), want, 1e-11), `oscillator ${n}, ${x}: ${ho.psi(n, x)}`);
    const d = qm.Grid.dirichlet({ n: 20000, xMin: -55, xMax: 55 });
    assert.ok(Math.abs(d.integrate(ho.psi(1000, d.x).map((v) => v * v)) - 1) < 1e-10);
    const h = qm.hydrogen();
    for (const [n, l, r, want] of [[100, 99, 1e4, 2.3747727337966815135e-6], [100, 60, 9e3, 1.6339991056696856978e-7],
      [400, 399, 1.6e5, 5.2483759432948114609e-8], [400, 3, 2.5e5, 3.0001453397358349793e-9]]) {
      assert.ok(close(h.radial(n, l, r), want, 1e-11), `hydrogen ${n}, ${l}: ${h.radial(n, l, r)}`);
    }
    for (const [l, m, u, want] of [[2500, 900, 0.93, -0.45980766206068064027], [3000, -1000, 0.94, -1.1119164334222027167]]) {
      assert.ok(close(h.polar(l, m, u), want, 1e-11), `angle ${l}, ${m}: ${h.polar(l, m, u)}`);
    }
    // The states with many nodes swing fast. ⟨n l|r|n l−1⟩ = −(3/2) n √(n² − l²).
    for (const [n, l] of [[100, 99], [200, 1], [400, 4], [400, 200]]) {
      assert.ok(close(h.rMatrix(n, l, n, l), h.meanR(n, l), 1e-10), `<r> of ${n}, ${l}: ${h.rMatrix(n, l, n, l)}`);
      const z = -1.5 * n * Math.sqrt(n * n - l * l) * (l / Math.sqrt((2 * l - 1) * (2 * l + 1)));
      assert.ok(close(h.positionMatrix([n, l, 0], [n, l - 1, 0])[2].re, z, 1e-10), `<z> of ${n}, ${l}`);
    }
    // Far outside, where the state is smaller than the smallest number, it is still 0.
    for (const v of [...ho.psi(1000, [-1e200, -1e3, 1e3, 1e200]), ...h.radial(100, 99, [0, 1e-300, 1e7, 1e300])]) assert.ok(v === 0, `${v}`);
  });

  test(`${name}: shooting brackets the infinite-well levels`, () => {
    const w = qm.wells.infinite({ L: 1 });
    const d = qm.Grid.dirichlet({ n: 400, xMin: 0, xMax: 1 });
    const V = new Float64Array(400);
    for (const n of [1, 2, 3]) {
      const lo = qm.solve1d.shoot({ V, grid: d, E: w.energy(n) * 0.99 }).mismatch;
      const hi = qm.solve1d.shoot({ V, grid: d, E: w.energy(n) * 1.01 }).mismatch;
      assert.ok(lo * hi < 0);
    }
    assert.ok(Math.abs(qm.solve1d.shoot({ V, grid: d, E: w.energy(2) }).mismatch) < 1e-6);
  });

  test(`${name}: split-step evolution`, () => {
    const g = qm.Grid.periodic({ n: 1024, length: 80 });
    const pk = qm.packets.freeGaussian({ sigma0: 1, x0: -10, k0: 2 });
    const free = qm.evolve1d.splitStep({ grid: g, V: new Float64Array(g.n), dt: 0.01 }).step(pk.psi(g.x), 300);
    assert.ok(maxAbsDiff(free, pk.psi(g.x, 3)) < 1e-10);

    const h = qm.Grid.periodic({ n: 512, length: 40 });
    const V = h.x.map((x) => 0.15 * x * x);
    const psi0 = qm.packets.freeGaussian({ sigma0: 1, x0: 3 }).psi(h.x);
    const fwd = qm.evolve1d.splitStep({ grid: h, V, dt: 0.01 }).step(psi0, 200);
    assert.ok(close(h.norm(fwd), 1, 1e-12));
    const back = qm.evolve1d.splitStep({ grid: h, V, dt: -0.01 }).step(fwd, 200);
    assert.ok(maxAbsDiff(back, psi0) < 1e-11);
    const ref = qm.evolve1d.splitStep({ grid: h, V, dt: 0.0005 }).step(psi0, 4000);
    const e1 = maxAbsDiff(qm.evolve1d.splitStep({ grid: h, V, dt: 0.02 }).step(psi0, 100), ref);
    const e2 = maxAbsDiff(qm.evolve1d.splitStep({ grid: h, V, dt: 0.01 }).step(psi0, 200), ref);
    assert.ok(e1 / e2 > 3.5 && e1 / e2 < 4.5, `Strang order: ratio ${e1 / e2}`);
  });

  test(`${name}: split-step rejects fields and waves of the wrong shape`, () => {
    const grid = qm.Grid.periodic({ n: 4, length: 4 });
    const V = new Float64Array(4), mask = new Float64Array(4).fill(0.5);
    const opts = { grid, V, dt: 0.01 };
    const stepper = qm.evolve1d.splitStep({ ...opts, mask });
    const good = new Float64Array(4).fill(1);
    for (const bad of [new Float64Array(3), new Float64Array(5), [[1], [1], [1], [1]]]) {
      assert.throws(() => qm.evolve1d.splitStep({ ...opts, V: bad }), RangeError);
      assert.throws(() => qm.evolve1d.splitStep({ ...opts, mask: bad }), RangeError);
      assert.throws(() => stepper.step(bad), RangeError);
      assert.throws(() => stepper.step({ re: bad, im: good }), RangeError);
      assert.throws(() => stepper.step({ re: good, im: bad }), RangeError);
      assert.throws(() => qm.evolve1d.coupled({ ...opts, V: [[0]], mask: bad }), RangeError);
      assert.throws(() => qm.evolve1d.coupled({ ...opts, V: [[0]] }).step([{ re: good, im: bad }]), RangeError);
    }
    // Equal total packed length is still wrong when the two components are of different lengths.
    assert.throws(() => stepper.step({ re: [1, 1, 1], im: [0, 0, 0, 0, 0] }), RangeError);
    for (const v of stepper.step({ re: good, im: good }, 2).re) assert.ok(close(v, 0.25, 1e-12));
  });

  test(`${name}: a packet on a barrier transmits about T`, () => {
    const g = qm.Grid.periodic({ n: 4096, length: 800 });
    const V0 = 1;
    const a = 1;
    const k0 = 1.2;
    const V = g.x.map((x) => (x > 0 && x < a ? V0 : 0));
    const mask = qm.evolve1d.absorbingMask({ grid: g, width: 40 });
    const pk = qm.packets.freeGaussian({ sigma0: 25, x0: -150, k0 });
    const psi = qm.evolve1d.splitStep({ grid: g, V, dt: 0.05, mask }).step(pk.psi(g.x), 4000);
    let tr = 0;
    for (let j = 0; j < g.n; j++) if (g.x[j] > a) tr += psi.re[j] ** 2 + psi.im[j] ** 2;
    assert.ok(Math.abs(tr * g.dx - qm.scatter.barrier({ V0, a }).T((k0 * k0) / 2)) < 0.01);
  });

  // --- 2D ---
  const packet2d = (g, t, [sx, x0, kx], [sy, y0, ky]) =>
    g.product(
      qm.packets.freeGaussian({ sigma0: sx, x0, k0: kx }).psi(g.x, t),
      qm.packets.freeGaussian({ sigma0: sy, x0: y0, k0: ky }).psi(g.y, t),
    );

  test(`${name}: Grid2D measures and cell coverage`, () => {
    const g = qm.Grid2D.periodic({ n: [64, 128], length: [24, 30], center: [0.5, 0] });
    const psi = packet2d(g, 0, [1.2, -4, 2], [1.5, 1, -1]);
    const m = g.moments(psi);
    for (const [key, v] of Object.entries({ norm: 1, meanX: -4, sigmaX: 1.2, meanY: 1, sigmaY: 1.5 })) {
      assert.ok(close(m[key], v, 1e-8), key);
    }
    const fx = qm.packets.freeGaussian({ sigma0: 1.2, x0: -4, k0: 2 }).density(g.x);
    g.marginals(psi).x.forEach((v, i) => assert.ok(Math.abs(v - fx[i]) < 1e-9));
    // x is the first axis: element i * ny + j belongs to (x_i, y_j).
    assert.ok(close(psi.re[20 * 128 + 70] ** 2 + psi.im[20 * 128 + 70] ** 2,
      fx[20] * qm.packets.freeGaussian({ sigma0: 1.5, x0: 1 }).density(g.y[70]), 1e-12));
    const o = g.overlap(psi, psi);
    assert.ok(close(o.re, g.norm(psi) ** 2, 1e-12) && Math.abs(o.im) < 1e-14);
    assert.ok(close(g.norm(g.normalize({ re: psi.re.map((v) => 3 * v), im: psi.im.map((v) => 3 * v) })), 1, 1e-12));
    assert.ok(close(g.gx.integrate(g.gx.coverage(-1.3, 2.17)), 3.47, 1e-13));
    assert.throws(() => g.gx.coverage(1, 1), RangeError);
    assert.throws(() => g.norm(new Float64Array(10)), RangeError);
  });

  test(`${name}: 2D free packet matches its closed form`, () => {
    for (const [n, length] of [[[128, 64], [56, 44]], [[64, 256], [36, 64]]]) {
      const g = qm.Grid2D.periodic({ n, length });
      const px = [1, -1, 1];
      const py = [1.5, 1, -1];
      const psi = qm.evolve2d.splitStep({ grid: g, V: new Float64Array(g.size), dt: 0.02 }).step(packet2d(g, 0, px, py), 25);
      assert.ok(maxAbsDiff(psi, packet2d(g, 0.5, px, py)) < 1e-9);
    }
  });

  test(`${name}: 2D norm, reversibility and Strang order`, () => {
    const g = qm.Grid2D.periodic({ n: 64, length: 20 });
    const V = new Float64Array(g.size);
    for (let i = 0; i < 64; i++) {
      for (let j = 0; j < 64; j++) {
        const [x, y] = [g.x[i], g.y[j]];
        V[i * 64 + j] = 0.3 * x * x + 0.2 * y * y + 2 * Math.exp(-((x - 1) ** 2) - y * y);
      }
    }
    const psi0 = packet2d(g, 0, [1, -2, 1], [1, 0.5, 0]);
    const run = (dt, steps, psi = psi0) => qm.evolve2d.splitStep({ grid: g, V, dt }).step(psi, steps);
    const fwd = run(0.01, 100);
    assert.ok(close(g.norm(fwd), g.norm(psi0), 1e-12));
    assert.ok(maxAbsDiff(run(-0.01, 100, fwd), psi0) < 1e-11);
    const ref = run(0.002, 500);
    const ratio = maxAbsDiff(run(0.02, 50), ref) / maxAbsDiff(fwd, ref);
    assert.ok(ratio > 3.5 && ratio < 4.6, `Strang order: ratio ${ratio}`);
  });

  test(`${name}: cyclotron motion in a uniform field`, () => {
    const g = qm.Grid2D.periodic({ n: [128, 64], length: [32, 20] });
    const [B, m, v] = [1.5, 1.2, 2];
    const A = [new Float64Array(g.size), new Float64Array(g.size)];
    for (let i = 0, q = 0; i < g.nx; i++) for (let j = 0; j < g.ny; j++, q++) [A[0][q], A[1][q]] = [(-B * g.y[j]) / 2, (B * g.x[i]) / 2];
    const V = new Float64Array(g.size);
    const psi0 = packet2d(g, 0, [0.8, 0, m * v], [0.8, 0, 0]);
    const s = qm.evolve2d.splitStep({ grid: g, V, dt: 0.01, m, A });
    const psi = s.step(s.step(psi0, 60), 60);
    const at = g.moments(psi);
    const w = B / m;
    assert.ok(Math.abs(at.meanX - (v / w) * Math.sin(1.2 * w)) < 1e-4);
    assert.ok(Math.abs(at.meanY + (v / w) * (1 - Math.cos(1.2 * w))) < 1e-4);
    assert.ok(maxAbsDiff(qm.evolve2d.splitStep({ grid: g, V, dt: -0.01, m, A }).step(psi, 120), psi0) < 1e-11);
    const free = qm.evolve2d.splitStep({ grid: g, V, dt: 0.01, m }).step(psi0, 30);
    assert.ok(maxAbsDiff(qm.evolve2d.splitStep({ grid: g, V, dt: 0.01, m, A: [V, V] }).step(psi0, 30), free) < 1e-12);
    assert.throws(() => qm.evolve2d.splitStep({ grid: g, V, dt: 0.01, A: [V] }), RangeError);
    assert.throws(() => qm.evolve2d.splitStep({ grid: g, V, dt: 0.01, A: [V, V.slice(1)] }), RangeError);
  });

  test(`${name}: half a flux quantum behind a shield darkens the axis, and a whole one changes nothing`, () => {
    const g = qm.Grid2D.periodic({ n: 128, length: [32, 30] });
    const V = new Float64Array(g.size);
    const turn = new Float64Array(g.size);
    for (let i = 0, q = 0; i < 128; i++) {
      for (let j = 0; j < 128; j++, q++) {
        const [x, y] = [g.x[i], g.y[j]];
        V[q] = 60 / (1 + Math.exp((Math.hypot(x, y) - 2) / 0.3));
        turn[q] = ((Math.atan2(y, x) + 2 * Math.PI) % (2 * Math.PI)) - Math.PI;
      }
    }
    const packet = packet2d(g, 0, [1.2, -5, 3], [2.2, 0, 0]);
    const mask = qm.evolve2d.absorbingMask({ grid: g, width: 4 });
    const dens = [0, 0.5, 1].map((flux) => {
      const A = qm.evolve2d.fluxTube({ grid: g, flux, radius: 0.6 });
      const [c, s] = [turn.map((a) => Math.cos(flux * a)), turn.map((a) => Math.sin(flux * a))];
      const psi = { re: packet.re.map((r, q) => r * c[q] - packet.im[q] * s[q]), im: packet.re.map((r, q) => r * s[q] + packet.im[q] * c[q]) };
      const out = qm.evolve2d.splitStep({ grid: g, V, dt: 0.02, mask, A }).step(psi, 175);
      return out.re.map((r, q) => r * r + out.im[q] ** 2);
    });
    const peak = Math.max(...dens[0]);
    dens[2].forEach((v, q) => assert.ok(Math.abs(v - dens[0][q]) < 4e-3 * peak));
    const axis = (d) => g.x.reduce((sum, x, i) => sum + (x > 3 && x < 9 ? d[i * 128 + 64] : 0), 0);
    assert.ok(axis(dens[1]) < 1e-3 * axis(dens[0]));
    assert.throws(() => qm.evolve2d.fluxTube({ grid: g, flux: 1, radius: 0 }), RangeError);
  });

  test(`${name}: phase space, hydrogen, the qubit and the Bell test`, () => {
    const g = qm.Grid.periodic({ n: 256, length: 24 });
    const c = qm.phaseSpace.cat({ alpha: { re: 1.5, im: -0.6 }, phase: 0.8 });
    const [a0, b0] = [1.5 * Math.SQRT2, -0.6 * Math.SQRT2];
    const parts = Array.from(g.x, (x) => {
      const [u, v] = [Math.exp(-((x - a0) ** 2) / 2), Math.exp(-((x + a0) ** 2) / 2)];
      return [u * Math.cos(b0 * x) + v * Math.cos(0.8 - b0 * x), u * Math.sin(b0 * x) + v * Math.sin(0.8 - b0 * x)];
    });
    const psi = g.normalize({ re: Float64Array.from(parts, (z) => z[0]), im: Float64Array.from(parts, (z) => z[1]) });
    const p = Float64Array.from({ length: 41 }, (_, j) => (j - 20) / 4);
    const W = qm.phaseSpace.wigner({ psi, grid: g, p });
    c.wigner(g.x, p).forEach((v, q) => assert.ok(Math.abs(v - W[q]) < 1e-10));
    c.density(g.x).forEach((v, i) => assert.ok(Math.abs(v - psi.re[i] ** 2 - psi.im[i] ** 2) < 1e-10));
    assert.throws(() => qm.phaseSpace.cat({ alpha: 0, phase: Math.PI }), RangeError);
    assert.throws(() => qm.phaseSpace.wigner({ psi, grid: g, p: [99] }), RangeError);
    const edge = Math.PI / (2 * g.dx);                                    // the largest momentum goes with ħ
    assert.throws(() => qm.phaseSpace.wigner({ psi, grid: g, p: [0.6 * edge], hbar: 0.5 }), RangeError);
    assert.equal(qm.phaseSpace.wigner({ psi, grid: g, p: [1.4 * edge], hbar: 1.5 }).length, g.n);

    const h = qm.hydrogen();
    const at = h.psi([3, 2, -1], [0.5], [-1.1], [2]);
    const r = Math.hypot(0.5, 1.1, 2);
    const size = h.radial(3, 2, r) * h.polar(2, -1, 2 / r);
    assert.ok(Math.abs(at.re[0] - size * Math.cos(Math.atan2(-1.1, 0.5))) < 1e-15 && Math.abs(at.im[0] + size * Math.sin(Math.atan2(-1.1, 0.5))) < 1e-15);
    assert.ok(close(h.positionMatrix([2, 1, 0], [1, 0, 0])[2].re, (128 * Math.SQRT2) / 243, 1e-12));
    assert.throws(() => h.radial(2, 2, 1), RangeError);
    assert.throws(() => h.psi([1, 0, 1], 0, 0, 0), RangeError);

    const north = [0, 0, 1];
    const pulse = { omega: 2, delta: 0.7, t: Math.PI / 4 };
    const twice = qm.qubit.rotate(qm.qubit.rotate(qm.qubit.rotate(north, pulse), { delta: 0.7, t: 3 }), pulse);
    assert.ok(Math.abs(qm.qubit.p1(twice) - qm.qubit.ramsey({ omega: 2, delta: 0.7, wait: 3 })) < 1e-13);
    assert.ok(Math.abs(qm.qubit.p1(qm.qubit.rotate(north, pulse)) - qm.qubit.rabi(pulse)) < 1e-13);
    assert.deepEqual(Array.from(qm.qubit.bloch(1, { re: 0, im: 1 })), [0, 1, 0]);

    const quarter = Math.PI / 4;
    const pairs = [[0, quarter], [0, 3 * quarter], [2 * quarter, quarter], [2 * quarter, 3 * quarter]];
    assert.ok(close(qm.bell.chsh(pairs.map((s) => qm.bell.correlation(...s))), 2 * Math.SQRT2, 1e-12));
    assert.ok(close(qm.bell.chsh(pairs.map((s) => qm.bell.localCorrelation(...s))), 2, 1e-12));
    const e = qm.bell.estimate([[1, 5, 4, 0], [6, 1, 1, 7], [0, 0, 0, 0], [2, 3, 4, 5]]);
    [-0.8, 11 / 15, 0, 0].forEach((v, i) => assert.ok(Math.abs(e.E[i] - v) < 1e-15));
    assert.ok(close(e.sigmaE[2], Math.sqrt(1 / 3), 1e-15) && close(e.sigmaS, Math.hypot(...e.sigmaE), 1e-15));
    assert.throws(() => qm.bell.estimate([[1, 1, 1, 1]]), RangeError);
    assert.throws(() => qm.bell.correlation(0, 1, 2), RangeError);
  });

  test(`${name}: the eraser never signals, and ghost images belong to their beams`, () => {
    const slits = qm.eraser.slits({ separation: 0.4, width: 0.1, wavelength: 8.1e-4, distance: 1000 });
    assert.ok(close(slits.fringe, 2.025, 1e-14));
    const x = Float64Array.from({ length: 801 }, (_, i) => (i - 400) / 20);
    const all = slits.total(x);
    for (const [theta, phase, coherence] of [[0, 0, 1], [Math.PI / 2, 1, 1], [2, 4, 0.3]]) {
      const { plus, minus } = slits.joint(x, { theta, phase, coherence });
      assert.ok(plus.every((p, i) => p >= 0 && Math.abs(p + minus[i] - all[i]) < 1e-16));
      const [V, D] = [qm.eraser.visibility(theta, coherence), qm.eraser.distinguishability(theta)];
      assert.ok(V * V + D * D <= 1 + 1e-15);
    }
    assert.ok(close(slits.joint(0.7, { theta: 1 }).plus, slits.total(0.7) / 2 * (1 + Math.sin(1) * Math.cos((2 * Math.PI * 0.7) / 2.025)), 1e-13));
    assert.throws(() => qm.eraser.slits({ separation: 1, width: 2 }), RangeError);
    assert.throws(() => slits.joint(0, { theta: 1, coherence: 2 }), RangeError);

    const at = Float64Array.from({ length: 161 }, (_, i) => (i - 80) / 10);
    const wide = [[-99, 99, -99, 99]];
    const object = [[-0.9, -0.3, -1, 1], [0.3, 0.9, -1, 0.5]];
    for (const [kind, product] of [["entangled", 0.15], ["classical", 1], ["thermal", null]]) {
      const s = qm.ghost[kind]({ delta: 0.3, spread: 1 });
      if (product) assert.ok(close(s.product, product, 1e-12));
      else assert.ok(s.product > 1);
      const beam = s.beam("position", at, at);
      assert.ok(close(beam.reduce((a, b) => a + b, 0) / 100, 1, 1e-10));
      s.image("position", wide, at, at).forEach((v, i) => assert.ok(Math.abs(v - beam[i]) < 1e-15));
      assert.ok(close(s.image("position", object, at, at).reduce((a, b) => a + b, 0) / 100, s.click("position", object), 1e-9));
      const weights = s.parts("momentum").reduce((a, p) => a + p.weight, 0);
      assert.ok(close(weights, 1, 1e-14));
    }
    const s = qm.ghost.entangled({ delta: 0.3, spread: 1 });
    assert.ok(s.joint("momentum", [1, -1], [-1, 1]) > 100 * s.joint("momentum", [1, -1], [1, -1]));
    assert.throws(() => s.beam("time", at, at), RangeError);
    assert.throws(() => s.click("position", []), RangeError);
    assert.throws(() => qm.ghost.classical({ delta: 3, spread: 1 }), RangeError);
  });

  test(`${name}: paths, two photons and quantum reference frames`, () => {
    const k = qm.paths.kinked({ t1: 0.8, t2: 1.7, m: 1.2, hbar: 0.4 });
    const want = k.whole.kernel(0.3, -0.9);
    const all = k.opening(0.3, -0.9, -Infinity, Infinity);
    assert.ok(close(all.re, want.re, 0, 1e-14) && close(all.im, want.im, 0, 1e-14));
    assert.ok(close(k.action(0.3, k.straight(0.3, -0.9) + k.zone, -0.9), k.whole.action(0.3, -0.9) + Math.PI * 0.4, 1e-13));
    // A sum of arrows across an opening is its closed form.
    const y = Float64Array.from({ length: 4000 }, (_, i) => -0.5 + (i + 0.5) / 2000);
    const sum = k.arrow(0.3, y, -0.9).re.reduce((s, v) => s + v / 2000, 0);
    assert.ok(close(sum, k.opening(0.3, -0.9, -0.5, 1.5).re, 1e-5));
    assert.ok(close(qm.paths.action({ x: [0, 1, 0.5], dt: 0.5, m: 2, V: [1, 2, 3] }), 2 * 1.25 - 0.5 * (1.5 + 2.5), 1e-14));
    const { hom, frames } = qm;
    assert.equal(hom.probabilities(1).coincidence, 0);
    assert.equal(hom.probabilities(1, { statistics: "fermions" }).coincidence, 1);
    assert.equal(hom.classical(1), 0.5);
    assert.ok(close(hom.visibility(0.6, { reflectivity: 0.3 }), 1 - hom.probabilities(0.6, { reflectivity: 0.3 }).coincidence / hom.probabilities(0, { reflectivity: 0.3 }).coincidence, 1e-13));
    const n = 16;
    const psi = { re: Float64Array.from({ length: n * n }, (_, i) => Math.sin(i * i)), im: Float64Array.from({ length: n * n }, (_, i) => Math.cos(3 * i)) };
    assert.deepEqual(frames.change(frames.change(frames.change(psi))), psi);
    const two = new Float64Array(n * n); // A at −2 or 2, B at 1
    two[6 * n + 9] = two[10 * n + 9] = 1;
    const seen = frames.change(two);
    assert.ok(close(frames.purity(two), 1, 1e-14) && close(frames.purity(seen), 0.5, 1e-14));
    assert.ok(seen.re[11 * n + 10] === 1 && seen.re[7 * n + 6] === 1);
    for (const f of [() => qm.paths.kinked({ t1: 0, t2: 1 }), () => k.opening(0, 0, 1, 1), () => qm.paths.action({ x: [1], dt: 1 }), () => qm.paths.action({ x: [1, 2], dt: 1, V: [1] }),
      () => qm.paths.meanArrow({ kinks: -1, spread: 1 }), () => hom.overlap(0, { sigma: 0 }), () => hom.probabilities(1.2), () => hom.probabilities(1, { statistics: "anyons" }),
      () => frames.change([1, 2, 3]), () => frames.purity(new Float64Array(9)), () => frames.purity(new Float64Array(16))]) assert.throws(f, RangeError);
  });

  test(`${name}: Bloch oscillation, Zener tunnelling and the Zeno effect`, () => {
    const PI = Math.PI;
    const l = qm.lattice.optical({ depth: PI * PI });
    const force = (0.25 * l.gap ** 2) / 4;
    const grid = qm.Grid.periodic({ n: 1024, length: 64 });
    const psi = l.packet({ grid, sigma: 2.5 });
    assert.ok(close(l.populations(psi, grid)[0], 1, 1e-12));
    // The lowest crystal momentum of an even number of cells is −π/d. Rounding must not take it for +π/d, whose plane waves have other numbers.
    for (const d of [0.35, 0.7, 1.1, 1.7]) {
      for (const cells of [2, 6, 10, 18]) {
        const at = qm.lattice.optical({ depth: (5 * PI * PI) / d ** 2, d }), on = qm.Grid.periodic({ n: 32 * cells, length: cells * d });
        // So wide a packet has this momentum alone, and is a state of the lattice, with the energy of the band there.
        const only = at.packet({ grid: on, sigma: 3 * cells * d, k0: PI / d }), phi = on.toK(only), V = at.potential(on.x), E = at.energy(PI / d);
        const moved = on.fromK({ re: phi.re.map((v, i) => (v * on.k[i] ** 2) / 2), im: phi.im.map((v, i) => (v * on.k[i] ** 2) / 2) });
        const left = on.norm({ re: moved.re.map((v, i) => v + (V[i] - E) * only.re[i]), im: moved.im.map((v, i) => v + (V[i] - E) * only.im[i]) });
        assert.ok(left < 1e-9 * at.depth, `${cells} cells of ${d}: ${left}`);
      }
    }
    const V = l.potential(grid.x).map((v, i) => v - force * grid.x[i]);
    const step = qm.evolve1d.splitStep({ grid, V, dt: l.blochPeriod(force) / 1200 });
    const half = step.step(psi, 600);
    const end = step.step(half, 600);
    assert.ok(close(grid.moments(half).mean, l.swing(force), 0.06));
    assert.ok(close(1 - l.populations(end, grid, 1)[0], l.zener(force), 0, 0.004));
    const h = 1e-5;
    assert.ok(close(l.velocity(0.9, 1), (l.energy(0.9 + h, 1) - l.energy(0.9 - h, 1)) / (2 * h), 1e-7));
    const { zeno } = qm;
    assert.ok(zeno.driven({ n: 1 }) < 1e-30 && close(zeno.driven({ n: 1000 }), Math.exp((-PI * PI) / 4000), 1e-6));
    assert.ok(close(zeno.population({ n: 3, angle: PI }), (1 + 0.5 ** 3) / 2, 1e-14));
    const d = zeno.decay({ rate: 1, width: 200 });
    assert.ok(close(d.watchedRate(5e-6), 100 * 5e-6, 1e-2) && close(d.survival(2), Math.exp(-2), 0.02));
    assert.ok(close(zeno.decay({ rate: 0.5, width: 1 }).amplitude(3).re, 2.5 * Math.exp(-1.5), 1e-12));
    for (const f of [() => qm.lattice.optical({ depth: -1 }), () => l.energy(0, 13), () => l.zener(0), () => l.packet({ grid: qm.Grid.periodic({ n: 64, length: 8.5 }) }),
      () => l.populations(psi, grid, 0), () => zeno.driven({ n: 0 }), () => zeno.decay({ rate: 0, width: 1 }), () => d.watchedRate(0)]) assert.throws(f, RangeError);
  });

  test(`${name}: atoms that bunch, spins that are squeezed, a condensate and teleportation`, () => {
    const { hbt, spin, condensate, teleport } = qm;
    assert.deepEqual(["bosons", "fermions", "coherent"].map((statistics) => hbt.g2(0, { length: 1, statistics })), [2, 0, 1]);
    assert.ok(close(hbt.g2(0, { length: 1, blur: 0.5, axes: 2 }), 1.5, 1e-14) && close(hbt.filling({ density: 1 / (2 * Math.PI), length: 1, axes: 2 }), 1, 1e-14));
    const d = spin.rotation({ j: 1, angle: Math.PI / 2 });
    [0.25, 0.5, 0.25].forEach((v, i) => assert.ok(close(d[3 * i] ** 2, v, 1e-14)));
    assert.ok(close(spin.kernel(10).reduce((a, b) => a + b, 0), 1, 1e-12));
    const t = spin.twist({ n: 40, angle: 0.1 });
    assert.ok(t.wineland < 0.2 && t.least * t.most > 1, "quieter than the standard limit one way, and louder by more the other way");
    assert.ok(spin.twist({ n: 1000, angle: 0.9 }).wineland === Infinity && close(spin.twist({ n: 2, angle: Math.PI / 2 }).wineland, 0.5, 1e-12));
    const psi = spin.twisted({ n: 40, angle: 0.1 });
    assert.ok(close(psi.re.reduce((a, v, i) => a + v * v + psi.im[i] ** 2, 0), 1, 1e-12));
    spin.kernel(10, -1).forEach((v, i) => assert.ok(close(v, i ? 0 : 1, 0, 1e-13)));
    [7, -21, 35, -35, 21, -7, 1].forEach((v, i) => assert.ok(close(spin.kernel(3, 1)[i], v, 1e-12)));
    const start = spin.twisted({ n: 40, angle: 0 });
    const along = spin.evolve(start, { t: 0.1, twist: [[0, 0, 0], [0, 0, 0], [0, 0, 1]] });
    const seen40 = spin.squeezing(along);
    for (const key in t) assert.ok(close(seen40[key], t[key], 1e-10), key);
    const two = spin.squeezing(spin.evolve(start, { t: 0.04, twist: [[0, 0, 0], [0, 0, 1], [0, 1, 0]] }));
    assert.ok(two.wineland < 0.1 && two.fisher > 10 && close(two.tilt, 0, 0, 1e-9), "two axes do better, always along z");
    const { arrow, spread } = spin.moments([0, 0, 1, 0, 0]);
    assert.ok(arrow.every((v) => Math.abs(v) < 1e-14) && close(spread[0][0], 3, 1e-12) && spread[2][2] < 1e-14);
    const trap = condensate.trap({ atoms: 1e5, axial: 0.25, radial: 1, a: 0.002 });
    const [x, y] = [0, 1].map((i) => Float64Array.from({ length: 200 }, (_, k) => ((k + 0.5) / 100 - 1) * 8 * trap.cloud(0.5, 9)[i]));
    const cell = (x[1] - x[0]) * (y[1] - y[0]);
    const seen = trap.column(x, y, { t: 0.5, flight: 9 });
    const atoms = (a) => a.reduce((s, v) => s + v, 0) * cell;
    assert.ok(close(atoms(seen.core) / 1e5, trap.fraction(0.5), 1e-2) && close(atoms(seen.thermal) + atoms(seen.core), 1e5, 1e-2));
    assert.ok(trap.core(0.5)[0] > trap.core(0.5)[1] && trap.core(0.5, 100)[0] < trap.core(0.5, 100)[1], "the aspect ratio turns over");
    const v = [0.6, 0, -0.8];
    teleport.arrows(v).forEach((a, i) => assert.deepEqual(teleport.fix(a, i).map((c) => c + 0), v));
    const sent = spin.twisted({ n: 7, angle: 0.4 });
    const back = teleport.register(teleport.register(sent, [3, 1, 2]), [3, 1, 2]);
    assert.ok(sent.re.every((x, i) => close(back.re[i], x, 1e-14, 1e-15) && close(back.im[i], sent.im[i], 1e-14, 1e-15)), "the same half turns again");
    assert.ok([0, 1, 2].every((k) => Math.abs(teleport.swap(0.9, 0.7).reduce((s, row) => s + row[k], 0)) < 1e-15) && teleport.intact(1, 12) === 1);
    for (const f of [() => hbt.g2(0, { length: 1, statistics: "anyons" }), () => hbt.g2(0, { length: 1, blur: -1 }), () => hbt.length({ size: 0, t: 1 }), () => spin.rotation({ j: 0.3, angle: 1 }),
      () => spin.kernel(-1), () => spin.kernel(1, 2), () => spin.moments([0, 0]), () => spin.squeezing([1]), () => spin.evolve([1, 0], {}), () => spin.evolve([1, 0], { t: 1e9, field: [1, 0, 0] }),
      () => spin.evolve([1, 0], { t: 1, twist: [[0, 1, 0], [0, 0, 0], [0, 0, 0]] }), () => spin.evolve([1, 0], { t: 1, field: [1, 0] }), () => spin.twist({ n: 1, angle: 1 }), () => condensate.trap({ atoms: 1, axial: 0, radial: 1 }), () => trap.fraction(0), () => trap.scales(-1), () => trap.cloud(0.5, -1), () => trap.column([0], [0], { t: 2, flight: -1 }),
      () => condensate.polylog(1, 0.5), () => condensate.polylog(2, 2), () => teleport.arrows([1, 1, 1]), () => teleport.arrows([1]), () => teleport.fix(v, 4), () => teleport.fidelity(2), () => teleport.intact(1, 0), () => teleport.swap(2, 1),
      () => teleport.register(sent, [0, 1]), () => teleport.register(sent, [0, 1, 4]), () => teleport.register([1], [])]) assert.throws(f, RangeError);
  });

  test(`${name}: a Fermi gas`, () => {
    const { fermi, condensate } = qm;
    for (const order of [2, 3]) for (const u of [-3, -0.2, 0.4, 6]) {
      assert.ok(close((fermi.integral(order + 1, u + 1e-4) - fermi.integral(order + 1, u - 1e-4)) / 2e-4, fermi.integral(order, u), 1e-7), "each order is the slope of the next");
    }
    const gas = fermi.trap({ atoms: 1e5, axial: 0.25, radial: 1, m: 0.8, hbar: 1.3 });
    assert.ok(gas.chemical(0) === gas.EF && gas.energy(0) === 0.75 * gas.EF);
    assert.deepEqual([...gas.occupation([0, gas.EF, 2 * gas.EF], 0)], [1, 0.5, 0]);
    for (const t of [0.05, 0.2, 0.5, 1, 4]) assert.ok(gas.energy(t) > gas.EF * Math.max(0.75, 3 * t) && gas.chemical(t) < gas.EF, "never below absolute zero's, nor below a classical gas's");
    assert.ok(close(gas.chemical(0.02) / gas.EF, 1 - (Math.PI * 0.02) ** 2 / 3, 2e-6));
    for (const t of [0, 0.1, 1.2]) {
      const [x, y] = [0, 1].map((i) => Float64Array.from({ length: 300 }, (_, k) => ((k + 0.5) / 150 - 1) * 9 * gas.cloud(t, 9)[i]));
      const seen = gas.column(x, y, { t, flight: 9 });
      assert.ok(close(seen.reduce((s, v) => s + v, 0) * (x[1] - x[0]) * (y[1] - y[0]), 1e5, 1e-5), "no atom is lost");
    }
    const bosons = condensate.trap({ atoms: 1e5, axial: 0.25, radial: 1, m: 0.8, hbar: 1.3 });
    const [few, more] = [gas.column([0], [0], { t: 3 })[0], bosons.column([0], [0], { t: (3 * gas.EF) / bosons.kTc }).thermal[0]];
    assert.ok(few < more && more < 1.01 * few, "hot, both are the same cloud, and the bosons' is a little denser");
    for (const f of [() => fermi.trap({ atoms: 0, axial: 1, radial: 1 }), () => gas.chemical(-1), () => gas.energy(Infinity), () => gas.edge(-1), () => gas.cloud(1, -1), () => gas.occupation(1, -1), () => gas.column([0], [0], { t: -1 }),
      () => fermi.integral(1, 0), () => fermi.integral(2, NaN)]) assert.throws(f, RangeError);
  });

  test(`${name}: what the 2D mask absorbs is counted exactly`, () => {
    const g = qm.Grid2D.periodic({ n: 64, length: 24 });
    const mask = qm.evolve2d.absorbingMask({ grid: g, width: [6, 4] });
    const s = qm.evolve2d.splitStep({ grid: g, V: new Float64Array(g.size), dt: 0.02, mask });
    const psi0 = g.normalize(packet2d(g, 0, [1.2, 0, 3], [1.5, 0, 1]));
    const lost = new Float64Array(g.size);
    const psi = s.step(s.step(psi0, 150, lost), 100, lost);
    const left = g.norm(psi) ** 2;
    assert.ok(left < 0.2 && close(left + g.integrate(lost), 1, 1e-12));
    assert.ok(maxAbsDiff(s.step(psi0, 3), s.step(s.step(s.step(psi0)))) < 1e-14);
    const flat = new Float64Array(12 * 16);
    assert.throws(() => qm.evolve2d.splitStep({ grid: qm.Grid2D.periodic({ n: [12, 16], length: 8 }), V: flat, dt: 0.1 }), RangeError);
    assert.throws(() => qm.evolve2d.splitStep({ grid: g, V: flat, dt: 0.1 }), RangeError);
  });

  // Matrices as lists, row by row, and what is needed to check them.
  const entries = (m, f) => Array.from({ length: m.re.length }, (_, q) => f(m, q));
  const farthest = (a, b) => Math.max(...entries(a, (_, q) => Math.hypot(a.re[q] - b.re[q], a.im[q] - (b.im?.[q] ?? 0))));
  const same = (a, b, tol = 1e-12) => assert.ok(farthest(a, b) < tol, `${farthest(a, b)}`);
  const near = (a, b, rel, abs) => b.forEach((v, i) => assert.ok(close(a[i], v, rel, abs), `[${i}] ${a[i]}, not ${v}`));
  const one = (n) => ({ re: Float64Array.from({ length: n * n }, (_, q) => (q % (n + 1) === 0 ? 1 : 0)), im: new Float64Array(n * n) });
  const diagonal = (list) => list.flatMap((v, i) => list.map((_, j) => (i === j ? v : 0)));
  /** Numbers in [0, 1) that are the same every time. */
  const dice = (seed) => () => {
    seed = (seed * 48271) % 2147483647;
    return seed / 2147483647;
  };
  const some = (random, n) => ({ re: Float64Array.from({ length: n * n }, () => random() - 0.5), im: Float64Array.from({ length: n * n }, () => random() - 0.5) });

  test(`${name}: eigenvectors of Hermitian matrices, and what evolves under them`, () => {
    const { matrix, fock, qubit } = qm;
    const random = dice(7);
    for (const n of [1, 2, 3, 9, 60]) {
      const a = some(random, n);
      const H = matrix.sum([[1, a], [1, matrix.dagger(a)]]);
      for (const M of [H, H.re, matrix.sum([[1e200, H]])]) {
        const { values, vectors } = matrix.eigh(M);
        assert.ok(values.every((v, i) => !i || v >= values[i - 1]));
        same(matrix.multiply(matrix.dagger(vectors), vectors), one(n), 1e-13);
        const size = Math.max(...values.map(Math.abs)) || 1;
        same(matrix.sum([[1 / size, matrix.multiply(M, vectors)]]), matrix.multiply(vectors, diagonal(Array.from(values, (v) => v / size))), 1e-13);
      }
      const psi = { re: a.re.slice(0, n), im: a.im.slice(0, n) };
      const [start, part, all] = matrix.evolve({ H, psi, t: [0, 0.4, 1.1], hbar: 1.3 });
      same(start, psi);
      same(matrix.evolve({ H, psi: part, t: 0.7, hbar: 1.3 }), all);
    }
    const [x, y, z] = [[0, 1, 1, 0], { re: [0, 0, 0, 0], im: [0, -1, 1, 0] }, [1, 0, 0, -1]];
    const pair = matrix.eigh(matrix.sum([x, y, z].map((s) => [1, matrix.kron(s, s)])));
    near(pair.values, [-3, 1, 1, 1], 0, 1e-14);
    same(matrix.multiply(matrix.dagger(pair.vectors), pair.vectors), one(4), 1e-14);
    near(matrix.eigh(y).values, [-1, 1], 0, 1e-15);
    const turned = matrix.evolve({ H: [0.3, 0.55, 0.55, -0.3], psi: [1, 0], t: 2 });
    assert.ok(close(turned.re[1] ** 2 + turned.im[1] ** 2, qubit.rabi({ omega: 1.1, delta: 0.6, t: 2 }), 1e-13));
    assert.equal(matrix.sum([[{ re: 0, im: 2 }, x]]).im[1], 2);
    for (const bad of [() => matrix.eigh([0, 1, 0, 0]), () => matrix.eigh([1, 2, 3]), () => matrix.eigh([]), () => matrix.eigh([NaN]), () => matrix.evolve({ H: z, psi: [1, 0, 0], t: 1 }),
      () => matrix.evolve({ H: z, psi: [0, 0], t: 1 }), () => matrix.multiply(z, [1]), () => matrix.sum([]), () => matrix.eigh({ re: [1], im: [] })]) assert.throws(bad, RangeError);
    assert.deepEqual(Array.from(fock.lower(2).re), [0, 1, 0, 0]);
  });

  test(`${name}: one part of a state, and how mixed it is`, () => {
    const { density, matrix } = qm;
    const psi = { re: [1, 2, 0, 1, 0, 1].map((v) => v / 4), im: [0, 0, 3 / 4, 0, 0, 0] };
    same(density.reduce(psi, { dims: [2, 3], keep: [0] }), { re: [14, 1, 1, 2].map((v) => v / 16), im: [0, 3, -3, 0].map((v) => v / 16) });
    same(density.partialTrace(density.pure(psi), { dims: [2, 3], keep: 1 }), { re: [2, 2, 1, 2, 4, 0, 1, 0, 10].map((v) => v / 16), im: [0, 0, -3, 0, 0, -6, 3, 6, 0].map((v) => v / 16) });
    assert.ok(close(density.purity(density.reduce(psi, { dims: [2, 3], keep: 0 })), 0.859375, 1e-14));
    const random = dice(3);
    const all = some(random, 5);
    const state = { re: all.re.slice(0, 24), im: all.im.slice(0, 24) };
    same(density.reduce(state, { dims: [2, 3, 4], keep: [2, 0] }), density.partialTrace(density.pure(state), { dims: [2, 3, 4], keep: [2, 0] }), 1e-13);
    same(density.reduce(state, { dims: [2, 3, 4], keep: [0, 1, 2] }), density.pure(state), 1e-14);
    const A = some(random, 3);
    const [a, b] = [density.expect(state, matrix.kron(matrix.kron(one(2), A), one(4))), density.expect(density.reduce(state, { dims: [2, 3, 4], keep: 1 }), A)];
    assert.ok(Math.hypot(a.re - b.re, a.im - b.im) < 1e-13);
    assert.ok(close(density.entropy(density.reduce([2, 1, 1, 2], { dims: [2, 2], keep: 0 })), 0.4689955935892812, 1e-13));
    assert.ok(close(density.entropy(one(8), { base: 8 }), 1, 1e-14) && close(density.concurrence([2, 1, 1, 2]), 0.6, 1e-14));
    for (const bad of [() => density.reduce(psi, { dims: [2, 2], keep: 0 }), () => density.reduce(psi, { dims: [2, 3], keep: [] }), () => density.reduce(psi, { dims: [2, 3], keep: [1, 1] }),
      () => density.reduce(psi, { dims: [2, 3], keep: 2 }), () => density.expect([1, 0], one(3)), () => density.purity([0, 0, 0, 0]), () => density.entropy(one(2), { base: 1 }), () => density.concurrence([1, 0])]) {
      assert.throws(bad, RangeError);
    }
  });

  test(`${name}: a superposition's density over many places, and Numerov in a potential that is not flat`, () => {
    const it = qm.superpose({ basis: qm.wells.infinite({ L: 1 }), coeffs: [1, { re: 0, im: 1 }] });
    const places = [0.1, 0.35, 0.8];
    const psi = it.psi(places, 0.3);
    it.density(places, 0.3).forEach((v, i) => assert.ok(close(v, psi.re[i] ** 2 + psi.im[i] ** 2, 1e-13)));
    // V = 30x between walls at 0 and 1: the lowest energy is where a combination of Airy functions is 0 at both, 18.0828 by mpmath.
    const grid = qm.Grid.dirichlet({ n: 399, xMin: 0, xMax: 1 });
    const V = grid.x.map((x) => 30 * x);
    const miss = (E) => qm.solve1d.shoot({ V, grid, E }).mismatch;
    let [lo, hi] = [10, 25];
    for (let i = 0; i < 60; i++) [lo, hi] = miss((lo + hi) / 2) * miss(lo) > 0 ? [(lo + hi) / 2, hi] : [lo, (lo + hi) / 2];
    assert.ok(close(lo, 18.08281359139873, 1e-8), `${lo}`);
  });

  test(`${name}: what does not fit is refused, and does not come back as a number`, () => {
    const three = [0.1, 0.2, 0.3];
    const flat = new Float64Array(8);
    const line = qm.Grid.periodic({ n: 8, length: 1 });
    const plane = qm.Grid2D.periodic({ n: 16, length: 1 });
    const spoilt = (v) => new Float64Array(256).fill(v).fill(NaN, 100, 101);
    for (const bad of [() => qm.scatter.barrier({ V0: 6, a: 0.5 }).T(three), () => qm.wells.infinite({ L: 1 }).energy([1, 2, 3]),
      () => qm.evolve1d.splitStep({ grid: line, V: flat, dt: 0.1 }).step(new Float64Array(5)), () => qm.evolve1d.splitStep({ grid: line, V: flat, dt: 0.1 }).step(new Float64Array(12)),
      () => qm.evolve1d.splitStep({ grid: line, V: flat, dt: 0.1, mask: new Float64Array(5) }).step(flat),
      () => qm.solve2d.eigen({ grid: plane, V: spoilt(0), count: 1 }), () => qm.solve2d.eigen({ grid: plane, V: new Float64Array(256), region: spoilt(1), count: 1 })]) {
      assert.throws(bad, RangeError);
    }
  });

  test(`${name}: loss, heat, steady states and single runs`, () => {
    const { density, fock, lindblad, matrix, phaseSpace } = qm;
    const lower = fock.lower(2);
    const nothing = new Float64Array(4);
    same(lindblad.evolve({ H: nothing, jumps: [lower], rho: [0.5, 0.5, 0.5, 0.5], times: [1] })[0], { re: [1 - Math.exp(-1) / 2, Math.exp(-0.5) / 2, Math.exp(-0.5) / 2, Math.exp(-1) / 2] });
    for (const [omega, delta] of [[1, 0], [1, 1], [3, 0]]) {
      const H = [delta / 2, omega / 2, omega / 2, -delta / 2];
      const rho = lindblad.steady({ H, jumps: [lower] });
      assert.ok(close(rho.re[3], omega ** 2 / 4 / (delta ** 2 + 0.25 + omega ** 2 / 2), 1e-10));
      same(lindblad.evolve({ H, jumps: [lower], rho: [1, 0], times: [60] })[0], rho, 1e-10);
    }
    same(lindblad.steady({ H: nothing, jumps: [matrix.sum([[Math.sqrt(1.5), lower]]), matrix.sum([[Math.sqrt(0.5), matrix.dagger(lower)]])] }), { re: [0.75, 0, 0, 0.25] }, 1e-12);
    // A cat state that leaks, as phaseSpace has it in closed form.
    const [plus, minus] = [1.5, -1.5].map((alpha) => fock.coherent(alpha, 30));
    const cat = density.pure(plus.re.map((v, n) => v + minus.re[n]));
    const total = density.expect(cat, one(30)).re;
    const rho = lindblad.evolve({ H: new Float64Array(900), jumps: [fock.lower(30)], rho: matrix.sum([[1 / total, cat]]), times: [0.5] })[0];
    const closed = phaseSpace.cat({ alpha: 1.5, kappa: 1 });
    assert.ok(close(density.expect(rho, diagonal(Array.from({ length: 30 }, (_, n) => n))).re, closed.meanN(0.5), 1e-11) && close(density.purity(rho), closed.purity(0.5), 1e-11));
    // An atom in a cavity, 40 states: it stays a density matrix, in steps too, and the steady state stays put.
    const [s, a] = fock.modes([2, 20]);
    const swap = matrix.multiply(matrix.dagger(a), s);
    const H = matrix.sum([[0.5, swap], [0.5, matrix.dagger(swap)], [{ re: 0, im: 0.4 }, a], [{ re: 0, im: -0.4 }, matrix.dagger(a)]]);
    const jumps = [s, matrix.sum([[0.8, a]])];
    const start = Float64Array.from({ length: 40 }, (_, i) => (i === 21 ? 1 : 0));
    const [early, late] = lindblad.evolve({ H, jumps, rho: start, times: [1, 3] });
    const stepper = lindblad.stepper({ H, jumps, dt: 0.5 });
    same(stepper.step(early, 4), late);
    same(stepper.step(stepper.step(early, 3)), late);
    assert.ok(close(density.expect(late, one(40)).re, 1, 1e-13) && Math.min(...matrix.eigh(late).values) > -1e-13);
    const still = lindblad.steady({ H, jumps });
    same(lindblad.evolve({ H, jumps, rho: still, times: [2] })[0], still);
    for (const [energy, kicks] of [[nothing, [[1, 0, 0, -1]]], [[0, 1, 1, 0], []], [new Float64Array(16), [matrix.kron(lower, one(2))]],
      [matrix.kron([0, 1, 1, 0], [0, 1, 1, 0]), [matrix.sum([[0.3, matrix.kron([1, 0, 0, -1], one(2))]]), matrix.sum([[0.4, matrix.kron(one(2), [1, 0, 0, -1])]])]],
      // An axis where both starts have the same populations, so that only a count tells.
      [nothing, [[Math.cos(1), (1 - Math.SQRT2) / (1 + Math.SQRT2), (1 - Math.SQRT2) / (1 + Math.SQRT2), -Math.cos(1)]]]]) {
      assert.throws(() => lindblad.steady({ H: energy, jumps: kicks }), /more than one/);
    }
    // Slow rates are no steady states, however many there are: levels that each leak into the first, far slower than the last does.
    for (const [levels, slow] of [[10, 1e-9], [22, 5e-10]]) {
      const falls = Array.from({ length: levels - 1 }, (_, k) => Float64Array.from({ length: levels ** 2 }, (_, q) => (q === k + 1 ? Math.sqrt(k === levels - 2 ? 1 : slow) : 0)));
      assert.ok(close(lindblad.steady({ H: new Float64Array(levels ** 2), jumps: falls }).re[0], 1, 1e-6));
    }
    // Single runs: when each click comes, how the state leans while there is none, and their average.
    const run = (draws, times, more = {}) => lindblad.trajectory({ H: nothing, jumps: [lower], psi: [1, 1], times, random: () => draws.shift(), ...more });
    let out = run([0.6], [1]);
    assert.ok(out.clicks.length === 0 && close(out.states[0].re[1] ** 2, 1 / (1 + Math.E), 1e-13));
    out = run([0.7, 0.4, 0], [0.5, 1]);
    assert.ok(out.clicks.length === 1 && out.clicks[0].jump === 0 && close(out.clicks[0].t, -Math.log(0.4), 1e-13) && close(out.states[1].re[0], 1, 1e-14));
    assert.equal(run([1 - 2 ** -53], [100], { psi: [1, 0] }).clicks.length, 0);
    out = run([0], [700, 5000], { psi: [0, 1] }); // with 0 drawn there is no click, however little is left of the norm
    assert.ok(out.clicks.length === 0 && out.states.every(({ re, im }) => close(Math.hypot(re[1], im[1]), 1, 1e-13)));
    const random = dice(11);
    const drive = { H: [0.5, 0.5, 0.5, -0.5], jumps: [lower, matrix.sum([[0.6, matrix.dagger(lower)]])] };
    const mean = matrix.sum(Array.from({ length: 2000 }, () => [1 / 2000, density.pure(lindblad.trajectory({ ...drive, psi: [1, 0], times: [2], random }).states[0])]));
    same(mean, lindblad.evolve({ ...drive, rho: [1, 0], times: [2] })[0], 0.045);
    const ok = { H: nothing, jumps: [], rho: [1, 0], times: [1] };
    for (const bad of [{ times: [2, 1] }, { times: [-1] }, { jumps: [[1]] }, { rho: [1, 0, 0] }, { rho: [0, 0] }, { hbar: 0 }, { H: [0, 1, 0, 0] }, { jumps: [[1e200, 0, 0, 1e200]] }]) {
      assert.throws(() => lindblad.evolve({ ...ok, ...bad }), RangeError, Object.keys(bad)[0]);
    }
    for (const bad of [() => lindblad.stepper({ ...ok, dt: 0 }), () => lindblad.stepper({ ...ok, dt: 1 }).step([1, 0], -1), () => run([1], [1]), () => run([NaN], [1])]) assert.throws(bad, RangeError);
  });

  test(`${name}: watched all the time and steered`, () => {
    const { density, feedback, fock, lindblad, matrix } = qm;
    const random = dice(5);
    const some = (size) => ({ re: Array.from({ length: 16 }, () => size * (random() - 0.5)), im: Array.from({ length: 16 }, () => size * (random() - 0.5)) });
    const hermitian = (A) => matrix.sum([[0.5, A], [0.5, matrix.dagger(A)]]);
    const [H, L, F, B] = [hermitian(some(4)), some(1), hermitian(some(4)), some(1)];
    const rho = matrix.multiply(B, matrix.dagger(B));
    const start = matrix.sum([[1 / density.expect(rho, one(4)).re, rho]]);
    // The mean over every noise there can be, by Gauss and Hermite's rule for five points, is the master equation to dt².
    const far = [0, Math.sqrt(5 - Math.sqrt(10)), Math.sqrt(5 + Math.sqrt(10))];
    const points = [[0, 8 / 15], ...[1, -1].flatMap((s) => [[s * far[1], (7 + 2 * Math.sqrt(10)) / 60], [s * far[2], (7 - 2 * Math.sqrt(10)) / 60]])];
    const off = [0.08, 0.04].map((dt) => {
      const watch = lindblad.monitor({ H, jumps: [L], dt, efficiency: 0.7, drives: [F] });
      const mean = matrix.sum(points.map(([xi, w]) => [w, watch.step(start, { noise: xi, drive: 0.6 }).state]));
      const exact = lindblad.evolve({ H: matrix.sum([[1, H], [0.6, F]]), jumps: [L], rho: start, times: [dt] })[0];
      return Math.max(...mean.re.map((v, q) => Math.hypot(v - exact.re[q], mean.im[q] - exact.im[q])));
    });
    assert.ok(off[1] < 1e-4 && off[0] / off[1] > 5, `${off}`);
    // A state stays one where all is seen, and a record leads to the same state again.
    for (const [jumps, noise] of [[[L, F], [0.3, -2]], [[], []]]) { // with nobody watching, or nothing to watch
      const quiet = lindblad.monitor({ H, jumps, dt: 0.05, efficiency: 0 }).step(start, { noise });
      assert.ok(quiet.record.every((v) => v === 0));
      const [plain] = lindblad.evolve({ H, jumps, rho: start, times: [0.05] });
      quiet.state.re.forEach((v, q) => assert.ok(Math.hypot(v - plain.re[q], quiet.state.im[q] - plain.im[q]) < 1e-12));
    }
    // A large part of a jump that tells nothing moves the record alone, however far the likelihoods go.
    const none = { re: [0, 0, 0, 0], im: [0, 0, 0, 0] };
    for (const rho of [[1, 0], [0.7, 0.1, 0.1, 0.3]]) {
      for (const by of [0, 1]) {
        const [plain, moved] = [0, 20].map((c) => lindblad.monitor({ H: none, jumps: [{ re: [c, by, by, c], im: [0, 0, 0, 0] }], dt: 1 }));
        const [a, b] = [plain, moved].map((watch) => watch.step(rho, { noise: [0.3] }));
        assert.ok(close(b.record[0] - a.record[0], 40, 1e-11));
        for (const state of [b.state, moved.follow(rho, { record: b.record })]) {
          state.re.forEach((v, q) => assert.ok(Math.hypot(v - a.state.re[q], state.im[q] - a.state.im[q]) < 1e-9));
        }
      }
    }
    assert.throws(() => lindblad.monitor({ H: none, jumps: [{ re: [0, 1e5, 1e5, 0], im: [0, 0, 0, 0] }], dt: 1 }).step([1, 0], { noise: 0 }), /too long/);
    const sharp = lindblad.monitor({ H, jumps: [L, F], dt: 0.05 });
    const out = sharp.step([1, 0, 2, 0], { noise: [0.4, -1.1] });
    assert.ok(out.state.re.length === 4 && close(out.state.re.reduce((s, v, i) => s + v * v + out.state.im[i] ** 2, 0), 1, 1e-13));
    same(sharp.follow([1, 0, 2, 0], { record: out.record }), out.state, 1e-13);
    same(sharp.step(density.pure([1, 0, 2, 0]), { noise: [0.4, -1.1] }).state, density.pure(out.state), 1e-12);
    // The oscillator: where its filter settles, what the loop makes of it, and the best strength.
    const atom = feedback.oscillator({ strength: 0.4, efficiency: 0.5, heating: 0.1, omega: 1.2, m: 0.8, hbar: 1.1 });
    const steps = atom.stepper({ dt: 0.02 });
    let state = atom.thermal(3);
    for (let k = 0; k < 1500; k++) state = steps.step(state, { noise: 0 }).state;
    for (const k of ["xx", "pp", "xp"]) assert.ok(close(state[k], atom.variances[k], 2e-3));
    const { xx, pp, xp } = atom.variances;
    assert.ok(close(Math.sqrt(xx * pp - xp * xp), 1.1 / 2 / atom.purity, 1e-13) && atom.floor < atom.control({ gain: 5 }).energy && atom.control({ gain: 5 }).energy < atom.control({ gain: 1 }).energy);
    const once = steps.step({ ...state, x: 1 }, { noise: -0.8, force: 0.3 });
    const again = steps.follow({ ...state, x: 1 }, { record: once.record, force: 0.3 });
    for (const k in again) assert.ok(close(again[k], once.state[k], 1e-13));
    const floors = [0.01, 0.3, 30].map((strength) => feedback.oscillator({ strength, heating: 0.3 }).floor);
    assert.ok(floors[1] < floors[0] && floors[1] < floors[2]);
    const ok = { H: [0, 0, 0, 1], jumps: [fock.lower(2)], dt: 0.1 };
    for (const bad of [{ dt: 0 }, { efficiency: 1.1 }, { efficiency: [1, 1] }, { drives: [[0, 1, 0, 0]] }, { drives: [one(3)] }, { hbar: 0 }]) assert.throws(() => lindblad.monitor({ ...ok, ...bad }), RangeError);
    const watch = lindblad.monitor(ok);
    for (const bad of [{ noise: [1, 2] }, { noise: NaN }, {}, { noise: 1, drive: [1] }]) assert.throws(() => watch.step([1, 0], bad), RangeError);
    for (const bad of [{ strength: 0 }, { efficiency: 0 }, { heating: -1 }, { omega: 0 }]) assert.throws(() => feedback.oscillator({ strength: 1, ...bad }), RangeError);
    const calm = atom.thermal();
    for (const bad of [() => atom.stepper({ dt: 0 }), () => atom.thermal(-1), () => atom.control({ gain: 0 }), () => atom.control({ gain: 1, stiffness: -2 }), () => atom.energy({ ...calm, xx: calm.xx / 2 }), () => steps.step(calm, {})]) {
      assert.throws(bad, RangeError);
    }
  });

  test(`${name}: light that slows atoms and holds them`, () => {
    const { cooling } = qm;
    const trap = cooling.trap({ detuning: -1.3, saturation: 0.8, gradient: 0.6, waist: 7, k: 1.7 });
    const [f, g] = [trap.force([1.1, -0.4, 0.7], [0.2, 0.5, -0.3]), trap.force([-1.1, 0.4, -0.7], [-0.2, -0.5, 0.3])];
    f.forEach((v, i) => assert.ok(close(v, -g[i], 1e-13)));
    const best = cooling.coldest({ saturation: 0.8 });
    assert.ok(close(cooling.trap({ detuning: best.detuning, saturation: 0.8 }).kT, best.kT, 1e-14));
    assert.ok(cooling.trap({ detuning: 0.9 * best.detuning, saturation: 0.8 }).kT > best.kT);
    assert.equal(cooling.coldest().kT, 0.5);
    assert.equal(cooling.trap({ detuning: 0.7, saturation: 0.5 }).kT, Infinity);
    for (const bad of [() => cooling.trap({ detuning: -1, saturation: 0 }), () => cooling.trap({ saturation: 1 }), () => cooling.trap({ detuning: -1, saturation: 1, waist: 0 }),
      () => trap.rates([0, 0], [0, 0, 0]), () => trap.force([0, 0, 0], [0, NaN, 0]), () => cooling.coldest({ saturation: -1 })]) assert.throws(bad, RangeError);
  });

  test(`${name}: the beat of two distinct modes keeps their correlations`, () => {
    const { fock, matrix } = qm;
    const beat = (meanA, meanB, joint) => fock.beatWeight({ meanA, meanB, joint });
    // Leave the top level of each ladder empty for a temporary creation.
    const [a, b] = fock.modes([4, 4]);
    const hop = matrix.multiply(matrix.dagger(a), b);
    const up = matrix.multiply(matrix.dagger(hop), hop);
    const down = matrix.multiply(hop, matrix.dagger(hop));
    for (let i = 0; i < 3; i++) for (let j = 0; j < 3; j++) {
      const index = (4 * i + j) * 17;
      const p = beat(i, j, i * j);
      assert.ok(Math.abs(p.weight - (up.re[index] + down.re[index]) / 2) < 1e-14);
      assert.equal(p.intensity, (i + 0.5) * (j + 0.5));
    }
    assert.equal(beat(0.5, 0.5, 0.5).weight, 1);
    assert.equal(beat(0.5, 0.5, 0).weight, 0.5);
    for (const n of [Number.MIN_VALUE, Number.MAX_VALUE]) {
      assert.deepEqual(beat(n, n, 0), { weight: n, intensity: n + 0.25, offset: 0.25 });
    }
    for (const bad of [[0, 1, 1], [1, 0, 1], [1, 1, -1], [-1, 1, 0], [NaN, 1, 0], [1, 1, Infinity], [1, true, 1], [1, 1], [1e308, 1e308, 1e308]]) {
      assert.throws(() => beat(...bad), RangeError);
    }
  });

  test(`${name}: number states, a beam splitter, fermions and an atom in a cavity`, () => {
    const { cavity, density, fock, hom, matrix } = qm;
    const a = fock.lower(5);
    same(matrix.sum([[1, matrix.multiply(a, matrix.dagger(a))], [-1, matrix.multiply(matrix.dagger(a), a)]]), { re: diagonal([1, 1, 1, 1, -4]) }, 1e-14);
    assert.ok(close(fock.poisson(4, 4), 0.1953668148131647, 1e-13) && close(fock.poisson(100, Array.from({ length: 400 }, (_, n) => n)).reduce((x, y) => x + y), 1, 1e-13));
    const light = fock.coherent({ re: 1, im: -0.5 }, 6);
    assert.ok(close(light.re.reduce((sum, v, n) => sum + v * v + light.im[n] ** 2, light.lost), 1, 1e-14) && close(fock.coherent(2, 10).lost, 0.00813224279693403, 1e-13));
    const mean = density.expect(fock.coherent({ re: 1, im: -0.5 }, 30), fock.lower(30));
    assert.ok(close(mean.re, 1, 1e-13) && close(mean.im, -0.5, 1e-13));
    const [first, second] = fock.modes([2, 3]);
    same(first, matrix.kron(fock.lower(2), one(3)));
    same(second, matrix.kron(one(2), fock.lower(3)));
    const out = fock.beamSplitter([0, 0, 0, 0, 1, 0, 0, 0, 0], { sizes: [3, 3], theta: Math.PI / 4 });
    const seen = out.re.map((v, i) => v * v + out.im[i] ** 2);
    const pair = hom.probabilities(1);
    assert.ok(close(seen[6], pair.first, 1e-14) && Math.abs(seen[4] - pair.coincidence) < 1e-15 && close(seen[2], pair.second, 1e-14) && out.lost === 0);
    const [b, c] = fock.modes([9, 9]);
    const hop = matrix.multiply(matrix.dagger(b), c);
    const mix = matrix.sum([[{ re: Math.cos(0.7), im: Math.sin(0.7) }, hop], [{ re: Math.cos(0.7), im: -Math.sin(0.7) }, matrix.dagger(hop)]]);
    const start = Float64Array.from({ length: 81 }, (_, q) => (q === 3 * 9 + 2 ? 0.6 : q === 9 + 4 ? 0.8 : 0));
    same(fock.beamSplitter(start, { sizes: [9, 9], theta: 0.6, phase: 0.7 }), matrix.evolve({ H: mix, psi: start, t: 0.6 }), 1e-13);
    const small = fock.beamSplitter([0, 0, 0, 1], { sizes: [2, 2], theta: 0.6 });
    assert.ok(close(small.lost + small.re.reduce((sum, v, i) => sum + v * v + small.im[i] ** 2, 0), 1, 1e-14) && small.lost > 0.4);
    const f = fock.fermions(3);
    f.forEach((x, i) => f.forEach((y, j) => {
      const flip = matrix.dagger(y);
      same(matrix.sum([[1, matrix.multiply(x, flip)], [1, matrix.multiply(flip, x)]]), i === j ? one(8) : { re: new Float64Array(64) }, 1e-15);
    }));
    const atom = cavity.jaynesCummings({ g: 1 });
    near(atom.excited(fock.coherent(4, 80), [0.2, 8, 26]), [0.46721210653767, 0.5000004704416, 0.7779741122716], 0, 1e-12);
    const [low, high] = atom.levels(3);
    assert.ok(close(high - low, 4, 1e-14) && close(cavity.jaynesCummings({ g: 1, delta: 3, hbar: 2 }).rabi(3), 5, 1e-14));
    for (const bad of [() => fock.lower(0), () => fock.poisson(-1, 1), () => fock.poisson(1, -1), () => fock.coherent(1, 0.5), () => fock.modes([]), () => fock.beamSplitter([1, 0], { sizes: [2], theta: 1 }),
      () => fock.fermions(9), () => cavity.jaynesCummings({ g: 0 }), () => atom.levels(-1), () => atom.excited([0], 1)]) assert.throws(bad, RangeError);
  });

  test(`${name}: condensates on a line`, () => {
    const { solve1d, evolve1d, packets } = qm;
    const grid = qm.Grid.periodic({ n: 256, length: 24 });
    const V = grid.x.map((x) => (x * x) / 2);
    for (const [g, mu, energy, top] of [[0, 0.5, 0.5, 1 / Math.sqrt(Math.PI)], [1, 0.86994381, 0.68948703, 0.50274868], [10, 3.10724309, 1.94712722, 0.30176567], [100, 14.13428709, 8.50852676, 0.14116532]]) {
      const c = solve1d.condensate({ V, grid, g });
      assert.ok(close(c.mu, mu, 0, 1e-8) && close(c.energy, energy, 0, 1e-8) && close(c.psi[128] ** 2, top, 0, 1e-8), `${g}: ${c.mu} ${c.energy}`);
      assert.ok(Math.abs(2 * c.kinetic - 2 * c.potential + c.interaction) < 1e-9 * c.energy && close(grid.norm(c.psi), 1, 1e-13));
      const end = evolve1d.splitStep({ grid, V, dt: 0.002, g }).step(c.psi, 500);
      assert.ok(c.psi.every((v, i) => Math.abs(v - Math.hypot(end.re[i], end.im[i])) < 2e-6));
    }
    // Atoms that attract hold themselves together, and move without spreading.
    const [m, hbar] = [0.7, 1.3];
    const drawn = solve1d.condensate({ V: new Float64Array(256), grid, g: -4, m, hbar });
    // Two deep wells far apart: with ever so little attraction the atoms are still all in one of them.
    const near = qm.Grid.periodic({ n: 128, length: 16 });
    const drop = solve1d.condensate({ V: near.x.map((x) => (x * x - 9) ** 2 / 2), grid: near, g: -1e-5 }).psi;
    const right = drop.reduce((sum, v, i) => sum + (near.x[i] > 0 ? v * v * near.dx : 0), 0);
    assert.ok(Math.max(right, 1 - right) > 0.999, `${right}`);
    assert.ok(close(drawn.mu, (-m * 16) / (8 * hbar * hbar), 0, 1e-6) && close(solve1d.condensate({ V: new Float64Array(256), grid, g: 3 }).mu, 1 / 8, 1e-12));
    const line = qm.Grid.periodic({ n: 512, length: 60 });
    const start = { re: line.x.map((x) => Math.cos(x) / Math.cosh(x + 5) / Math.SQRT2), im: line.x.map((x) => Math.sin(x) / Math.cosh(x + 5) / Math.SQRT2) };
    const kept = evolve1d.splitStep({ grid: line, V: new Float64Array(512), dt: 0.002, g: -2 }).step(start, 2000);
    assert.ok(line.x.every((x, i) => Math.abs(1 / Math.cosh(x + 1) / Math.SQRT2 - Math.hypot(kept.re[i], kept.im[i])) < 1e-4));
    // Steps one at a time are the same steps, with a mask too, which here comes between two halves that are one otherwise.
    const mask = evolve1d.absorbingMask({ grid, width: 6 });
    const wave = packets.freeGaussian({ sigma0: 1, x0: 6, k0: 3 }).psi(grid.x);
    const s = evolve1d.splitStep({ grid, V, dt: 0.01, mask, g: 5 });
    let one = wave;
    for (let i = 0; i < 40; i++) one = s.step(one);
    assert.ok(maxAbsDiff(one, s.step(wave, 40)) < 1e-13);
    for (const bad of [() => solve1d.condensate({ V: [1, 2], grid, g: 1 }), () => solve1d.condensate({ V, grid, g: NaN }), () => solve1d.condensate({ V, grid, g: 1, m: 0 }),
      () => solve1d.condensate({ V, grid: qm.Grid.dirichlet({ n: 256, xMin: 0, xMax: 1 }), g: 1 }), () => evolve1d.splitStep({ grid, V, dt: 1, g: Infinity })]) assert.throws(bad, RangeError);
  });

  test(`${name}: perturbation theory`, () => {
    const { fock, matrix, perturb } = qm;
    const diagonal = (list) => Float64Array.from({ length: list.length ** 2 }, (_, q) => (q % (list.length + 1) ? 0 : list[q / (list.length + 1)]));
    // Two levels: ½ − √(¼ + s²v²). It reaches as far as s = i/2v.
    const two = perturb.expand([0, 0, 0, 1], [0, 0.5, 0.5, 0], { level: 0, order: 40 });
    near(two.energies.slice(0, 7), [0, 0, -1 / 4, 0, 1 / 16, 0, -1 / 32], 0, 1e-15);
    near([two.at(0.4).values[0], two.at(0.4, { order: 2 }).values[0]], [0.5 - Math.sqrt(0.25 + 0.04), -0.04], 0, 1e-14);
    const { radius, angle, error } = perturb.radius(two.energies);
    assert.ok(Math.abs(radius - 1) < 5e-4 && Math.abs(angle - Math.PI / 2) < 1e-6 && error < 5e-4);
    // An oscillator with x⁴: the numbers of Bender and Wu.
    const n = 36;
    const a = fock.lower(n + 6);
    const x = matrix.sum([[Math.SQRT1_2, a], [Math.SQRT1_2, matrix.dagger(a)]]);
    const square = matrix.multiply(x, x);
    const fourth = matrix.multiply(square, square).re.filter((_, q) => q % (n + 6) < n && q < n * (n + 6));
    const levels = Array.from({ length: n }, (_, k) => k + 0.5);
    near(perturb.expand(diagonal(levels), fourth, { level: 0, order: 5 }).energies, [0.5, 3 / 4, -21 / 8, 333 / 16, -30885 / 128, 916731 / 256], 1e-12, 0);
    // Two equal levels and one near them, in a V with phases: together they give what the matrix has.
    const [H0, V] = [diagonal([-1, 0.5, 0.5, 0.55, 2]), matrix.sum([[0.3, fock.lower(5)], [0.3, matrix.dagger(fock.lower(5))], [{ re: 0, im: 0.2 }, fock.lower(5)], [{ re: 0, im: -0.2 }, matrix.dagger(fock.lower(5))]])];
    const group = perturb.expand(H0, V, { level: 1, order: 10, within: 0.1 });
    assert.deepEqual([Array.from(group.levels), group.order, group.h.length, group.states[3].re.length], [[1, 2, 3], 10, 11, 15]);
    const [got, want] = [group.at(0.1), matrix.eigh(matrix.sum([[1, H0], [0.1, V]]))];
    near(got.values, want.values.slice(1, 4), 0, 1e-9);
    near(got.vectors.re, want.vectors.re.filter((_, q) => q % 5 > 0 && q % 5 < 4), 0, 1e-8);
    near(got.vectors.im, want.vectors.im.filter((_, q) => q % 5 > 0 && q % 5 < 4), 0, 1e-8);
    const { levels: others, amplitudes, parts } = perturb.mixing(H0, V, { level: 0 });
    assert.deepEqual(Array.from(others), [1, 2, 3, 4]);
    near([parts.reduce((s, v) => s + v, 0)], [perturb.expand(H0, V, { level: 0 }).energies[2]], 1e-12, 0);
    near(amplitudes.re, perturb.expand(H0, V, { level: 0 }).states[1].re.slice(1), 0, 1e-14);
    assert.deepEqual(perturb.radius(perturb.expand([0, 0, 0, 1], [1, 0, 0, 2], { level: 0, order: 10 }).energies), { radius: Infinity, angle: 0, error: 0 });
    for (const bad of [() => perturb.expand(H0, V, { level: 5 }), () => perturb.expand(H0, V, { level: 0, order: 201 }), () => perturb.expand(H0, V, { level: 0, within: -1 }), () => perturb.expand([0, 1, 0, 1], [0, 0, 0, 0], { level: 0 }),
      () => perturb.expand(H0, [0, 1, 1, 0], { level: 0 }), () => perturb.mixing(H0, V, { level: 1 }), () => perturb.radius([1, 2, 3]), () => two.at(0.1, { order: 41 }), () => two.at(NaN)]) assert.throws(bad, RangeError);
  });
  test(`${name}: waves on coupled levels, and levels under a changing matrix`, () => {
    const { evolve1d, levels, matrix, spin } = qm;
    const grid = qm.Grid.periodic({ n: 64, length: 16 });
    const wave = qm.packets.freeGaussian({ sigma0: 1, x0: -1, k0: 1.2 }).psi(grid.x);
    const V = grid.x.map((x) => (x * x) / 2);
    const nothing = new Float64Array(64);
    const mh = { m: 0.7, hbar: 1.3 };
    assert.ok(maxAbsDiff(evolve1d.coupled({ grid, V: [[V]], dt: 0.01, g: 2, ...mh }).step([wave], 50)[0], evolve1d.splitStep({ grid, V, dt: 0.01, g: 2, ...mh }).step(wave, 50)) < 1e-12);
    const c = { re: 0.3, im: -0.2 };
    const H = { re: [0.4, 0.3, 0.3, -0.1], im: [0, -0.2, 0.2, 0] };
    const free = evolve1d.splitStep({ grid, V: nothing, dt: 0.02 }).step(wave, 40);
    const two = evolve1d.coupled({ grid, V: [[0.4, c], [{ re: 0.3, im: 0.2 }, { re: new Float64Array(64).fill(-0.1), im: nothing }]], dt: 0.02 }).step([wave, nothing], 40);
    const turned = matrix.evolve({ H, psi: [1, 0], t: 0.8 });
    two.forEach((w, i) => assert.ok(maxAbsDiff(w, { re: free.re.map((v, j) => v * turned.re[i] - free.im[j] * turned.im[i]), im: free.re.map((v, j) => v * turned.im[i] + free.im[j] * turned.re[i]) }) < 1e-12));

    const J = spin.matrices(1.5);
    same(matrix.sum([[1, matrix.multiply(J.x, J.y)], [-1, matrix.multiply(J.y, J.x)]]), { re: J.z.im, im: J.z.re }, 1e-14);
    const [w, field] = [1.7, 0.9];
    const round = (t) => matrix.sum([[field * Math.cos(w * t), J.x], [field * Math.sin(w * t), J.y], [0.4, J.z]]);
    const still = matrix.evolve({ H: matrix.sum([[field, J.x], [0.4 - w, J.z]]), psi: [1, 0, 0, 0], t: 6 });
    const [first, end] = levels.evolve({ H: round, psi: [1, 0, 0, 0], times: [0, 6] });
    same(first, { re: [1, 0, 0, 0] }, 1e-15);
    const turn = [1.5, 0.5, -0.5, -1.5].map((v) => -w * 6 * v);
    same(end, { re: turn.map((a, i) => Math.cos(a) * still.re[i] - Math.sin(a) * still.im[i]), im: turn.map((a, i) => Math.sin(a) * still.re[i] + Math.cos(a) * still.im[i]) }, 1e-8);
    const [last] = levels.evolve({ H: (t) => [t, 0.5, 0.5, -t], psi: [1, 0], times: [20], start: -20 });
    assert.ok(close(last.re[0] ** 2 + last.im[0] ** 2, 0.4785264192, 0, 1e-8) && close(last.re.reduce((sum, v, i) => sum + v * v + last.im[i] ** 2, 0), 1, 1e-12));

    const places = [-1, -0.3, 0.4, 1];
    for (const [off, now] of [[0, [1, -1]], [1e-6, [-1, 1]]]) near(levels.follow({ H: (x) => [x, off, off, -x], values: places }).values[3], now, 0, 1e-9);
    const { vectors } = levels.follow({ H: (a) => [Math.cos(a), Math.sin(a), Math.sin(a), -Math.cos(a)], values: Array.from({ length: 9 }, (_, i) => (i * Math.PI) / 4) });
    same(vectors[8], { re: vectors[0].re.map((v) => -v) }, 1e-12);
    const jump = levels.follow({ H: (x) => (x <= 0 ? [0, 0, 0, 1] : [0.5, 0.5, 0.5, 0.5]), values: [-1, 0, 1] }); // it jumps at 0, where numbers can get as close as they like
    for (const v of jump.values) near([...v].sort((a, b) => a - b), [0, 1], 0, 1e-12);
    near(levels.follow({ H: (x) => [x, 0.1, 0.1, -x], values: [-1, 1, 1e16] }).values[1], [-Math.hypot(1, 0.1), Math.hypot(1, 0.1)], 1e-12); // the last step is no reason to look less closely at the first
    for (const far of [1e14, 1e16, 1e300]) near(levels.follow({ H: (x) => [Math.tanh(x), 0.1, 0.1, -Math.tanh(x)], values: [-1, far] }).values[1], [-Math.hypot(1, 0.1), Math.hypot(1, 0.1)], 1e-12); // nor is the size of a step
    const S = spin.matrices(2);
    const kept = levels.follow({ H: (x) => matrix.sum([[(x * x) / 2 - 2, S.z], [0.5, S.x]]), values: Array.from({ length: 81 }, (_, i) => i / 10 - 4) });
    kept.values.forEach((v, i) => near(v, [-2, -1, 0, 1, 2].map((q) => q * Math.hypot((i / 10 - 4) ** 2 / 2 - 2, 0.5)), 0, 1e-12));
    for (const bad of [() => evolve1d.coupled({ grid, V: [[0, 1], [2, 0]], dt: 1 }), () => evolve1d.coupled({ grid, V: [[0, 1]], dt: 1 }), () => evolve1d.coupled({ grid, V: [], dt: 1 }), () => evolve1d.coupled({ grid, V: [[[1, 2]]], dt: 1 }),
      () => evolve1d.coupled({ grid, V: [[0]], dt: 1 }).step([wave, wave]), () => spin.matrices(0.3), () => levels.evolve({ H: round, psi: [1, 0], times: [1] }), () => levels.evolve({ H: round, psi: [1, 0, 0, 0], times: [1, 0] }),
      () => levels.evolve({ H: round, psi: [1, 0, 0, 0], times: [1], step: 0 }), () => levels.evolve({ H: () => [0, 1, 0, 0], psi: [1, 0], times: [1] }), () => levels.follow({ H: round, values: [] }),
      () => levels.follow({ H: round, values: [NaN] })]) assert.throws(bad, RangeError);
    assert.throws(() => levels.evolve({ H: () => { throw new TypeError("mine"); }, psi: [1, 0], times: [1] }), { name: "TypeError", message: "mine" }); // what H throws comes out as it is
  });

  test(`${name}: levels from a late start`, () => {
    // A clock may count from 1970. The steps are then shorter than what it can tell apart, and still have to add up (issue 60).
    const { levels, matrix } = qm;
    const counted = (H, left = 50000) => (t) => { assert.ok(left-- > 0, "no end to the steps"); return H(t); };
    const [psi, late] = [{ re: [0.6, 0], im: [0, 0.8] }, 1.7e9];
    const H = { re: [0.3, 0.4, 0.4, -0.2], im: [0, -0.5, 0.5, 0] };
    const times = [late, late + 2 ** -22, late + 1e-6, late + 2e-5, late + 1e-3];
    levels.evolve({ H: counted(() => H), psi, times, start: late }).forEach((got, i) => same(got, matrix.evolve({ H, psi, t: times[i] - late }), 1e-14));
    same(levels.evolve({ H: counted(() => H), psi, times: [late + 2], start: late })[0], matrix.evolve({ H, psi, t: 2 }), 1e-12);
    same(levels.evolve({ H: counted(() => [0, 0, 0, 0]), psi, times: [times[1]], start: late })[0], psi, 1e-16);

    // A field that goes round fast, for which the steps have to be tried again: the same from 1000 on as from 0.
    const w = 1e5;
    const field = (start) => counted((t) => {
      const [c, s] = [0.45 * w * Math.cos(w * (t - start)), 0.45 * w * Math.sin(w * (t - start))];
      return { re: [0.2 * w, c, c, -0.2 * w], im: [0, -s, s, 0] };
    });
    for (const [start, by] of [[1000, 1e-8], [late, 1e-3]]) {
      const [got] = levels.evolve({ H: field(start), psi: [1, 0], times: [start + 1e-4], start });
      same(got, levels.evolve({ H: field(0), psi: [1, 0], times: [start + 1e-4 - start] })[0], by);
    }
    // Nor does a start long ago blur what is short now.
    const begins = counted((t) => (t > 0 ? [0, 1, 1, 0] : [0, 0, 0, 0]));
    levels.evolve({ H: begins, psi: [1, 0], times: [0, 1e-3, 1], start: -1e16 }).forEach((got, i) => same(got, { re: [Math.cos([0, 1e-3, 1][i]), 0], im: [0, -Math.sin([0, 1e-3, 1][i])] }, 1e-14));
    assert.throws(() => levels.evolve({ H: counted(() => H), psi, times: [2], start: 1, step: 1e-17 }), RangeError);
  });

  test(`${name}: bosons on a few sites`, () => {
    const { hubbard } = qm;
    const row = hubbard.chain({ atoms: 2, sites: 2, U: 4 });
    assert.deepEqual(row.states.map((s) => Array.from(s)), [[2, 0], [1, 1], [0, 2]]);
    assert.ok(close(row.ground().energy, 2 - Math.sqrt(8), 1e-14));
    const chances = (psi) => Array.from(psi.re, (v, i) => v * v + psi.im[i] ** 2);
    const [late, early] = row.evolve([1, 0, 0], [1, 0.5]).map(chances);
    near(early, [0.7140334, 0.2439204, 0.0420462], 0, 1e-7);
    near(late, [0.7851304, 0.0237271, 0.1911426], 0, 1e-7);
    near(chances(row.evolve([1, 0, 0], 0.5)), early, 0, 1e-14);
    for (const [size, U, energy, variance, beside, oneEach] of [[4, 0, -8, 0.75, 1, 0.09375], [4, 4, -3.97651301, 0.3381432, 0.83520732, 0.405071], [4, 20, -0.81831833, 0.02128913, 0.20873545, 0.957858], [5, 4, -4.82215149, 0.3437735, 0.82598865, 0.30778]]) {
      const chain = hubbard.chain({ atoms: size, sites: size, U, ring: true });
      const { energy: low, psi } = chain.ground();
      const at = chain.states.findIndex((s) => s.every((n) => n === 1));
      assert.ok(close(low, energy, 0, 1e-8) && close(chain.coherence(psi).re[1], beside, 0, 1e-8) && close(psi[at] ** 2, oneEach, 0, 1e-6));
      near(chain.variance(psi), Array(size).fill(variance), 0, 1e-8);
      near(chain.numbers(psi), Array(size).fill(1), 0, 1e-12);
      const k = Array.from({ length: size }, (_, q) => (2 * Math.PI * q) / size);
      const spread = chain.momentum(psi, k);
      assert.ok(close(spread.reduce((a, b) => a + b), size, 1e-12) && close(chain.momentum(psi, k[1]), spread[1], 0, 1e-13));
    }
    assert.ok(close(hubbard.lobe(Math.SQRT2 - 1), 3 - 2 * Math.SQRT2, 1e-14));
    near(hubbard.lobe([0.5, 1.5, 2.5], { filling: 2 }), [0, 0.1, 0], 0, 1e-15);
    for (const bad of [() => hubbard.chain({ atoms: 0, sites: 1 }), () => hubbard.chain({ atoms: 1, sites: 1.5 }), () => hubbard.chain({ atoms: 1, sites: 2, J: -1 }), () => hubbard.chain({ atoms: 1, sites: 2, U: NaN }), () => hubbard.chain({ atoms: 9, sites: 9 }), () => hubbard.chain({ atoms: 1, sites: 201 }),
      () => row.numbers([1, 0]), () => row.evolve([0, 0, 0], 1), () => row.evolve([1, 0, 0], NaN), () => row.momentum([1, 0], 0), () => hubbard.lobe(0.5, { filling: 0 })]) assert.throws(bad, RangeError);
  });

  test(`${name}: psiMap rows are psi, with a full revival and a mirrored one`, () => {
    const w = qm.wells.infinite({ L: 2 });
    const s = qm.superpose({ basis: w, coeffs: [0.3, 0, { re: 0, im: 1 }, -0.5, 0.7] });
    const x = Float64Array.from({ length: 41 }, (_, i) => i / 20);
    const T = (2 * Math.PI) / w.energy(1);
    const t = [0, 0.137, T / 2, T];
    const map = s.psiMap(x, t);
    const row = (r) => ({ re: map.re.slice(r * 41, (r + 1) * 41), im: map.im.slice(r * 41, (r + 1) * 41) });
    t.forEach((v, r) => assert.ok(maxAbsDiff(row(r), s.psi(x, v)) < 1e-12));
    assert.ok(maxAbsDiff(row(3), row(0)) < 1e-11);
    const mirror = { re: row(0).re.reverse().map((v) => -v), im: row(0).im.reverse().map((v) => -v) };
    assert.ok(maxAbsDiff(row(2), mirror) < 1e-11);
  });

  test(`${name}: units, by their labels, their constants and published numbers`, () => {
    const u = qm.units;
    const same = (got, want, rel = 1e-11) => assert.ok(Math.abs(got / want - 1) < rel, `${got}, not ${want}`);
    const rb = u.recoil({ m: 86.909180527, k: (2 * Math.PI) / 0.780241209686, base: u.LAB_ATOM });
    for (const system of [u.SI, u.EV_NM_FS, u.ATOMIC, u.LAB_ATOM, u.relativistic("eV"), u.relativistic("TeV"), rb, u.scaled({ m: 3, length: 0.7 })]) {
      if (system !== rb && system.name !== "scaled") for (const q of ["mass", "length", "time", "energy", "temperature"]) same(u.convert(1, q, system, system[q]), 1);
      for (const [field, q, unit] of [["hbar", "action", "hbar"], ["h", "action", "h"], ["c", "velocity", "c"], ["mE", "mass", "m_e"], ["mU", "mass", "u"], ["kB", [1, 2, -2, -1], "k_B"]]) {
        same(u.convert(system[field], q, system, unit), 1);
      }
    }
    same(u.convert(1, "time", u.ATOMIC, "s"), 2.4188843265864e-17, 1e-13);
    same(u.convert(1, "length", u.relativistic("MeV"), "fm"), 197.3269804, 1e-9);
    same(u.convert(1, "energy", rb, "h kHz"), 3.771, 1e-4);
    assert.deepEqual([...u.convert([1, 2.5], "time", "s", "ms")], [1000, 2500]);
    assert.deepEqual([u.NATURAL.scale, u.NATURAL.mU, ...u.NATURAL.ones], [null, null, "hbar", "m"]);
    const c = u.convert;
    for (const bad of [() => c(1, "energy", u.NATURAL, "eV"), () => u.scaled({ m: 1, length: 1, base: u.NATURAL }), () => u.scaled({ m: 0, length: 1 }), () => u.recoil({ m: 1, k: 1, base: "SI" }), () => u.relativistic("J"),
      () => c(1, "length", "nm", "s"), () => c(1, "length", "furlong", "m"), () => c(1, "length", "toString", "m"), () => c(1, "length", "", "m"), () => c(1, "length", "m/", "m"), () => c(1, "frequency", "1/s/s", "Hz"), () => c(1, "length", "m^1.5", "m"),
      () => c(1, "size", "m", "m"), () => c(1, "toString", "m", "m"), () => c(1, [1, 0], "kg", "g"), () => c(1, [0, NaN, 0, 0], "m", "m"), () => c(1, "length", null, "m"), () => c(1, "length", "^2", "m")]) assert.throws(bad, RangeError);
  });

  test(`${name}: errors through a calculation`, () => {
    const { propagate, covariance } = qm.uncertainty;
    let seed = 1;
    const random = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
    const small = propagate(Math.exp, 0, 0.05);
    assert.equal(small.method, "derivative");
    assert.ok(Math.abs(small.sigma - 0.05) < 1e-7 && small.sigmaError > 0.00216 && small.sigmaError < 0.00219);
    const s = 0.8;
    const large = propagate(Math.exp, 0, s, { random, samples: 20000 });
    const spread = Math.sqrt(Math.exp(s * s) * Math.expm1(s * s));
    assert.ok(large.method === "sampling" && !large.linear && Math.abs(large.sigma - spread) < 5 * large.sigmaError);
    assert.ok(Math.abs(large.low / Math.exp(-s) - 1) < 0.03 && Math.abs(large.high / Math.exp(s) - 1) < 0.03);
    for (const [f, x, e] of [[(x) => x * x, 0, 1], [(x, y) => x * y, [0, 0], [1, 1]], [(x) => (x > 0.5 ? 1 : 0), 0, 1]]) {
      assert.equal(propagate(f, x, e, { random }).method, "sampling");
      assert.equal(propagate(f, x, e, { method: "derivative" }).linear, false);
    }
    const root = (x) => {
      if (x < 0) throw new RangeError("below 0");
      return Math.sqrt(x);
    };
    assert.equal(propagate(root, 1, 0.6, { method: "derivative" }).sigmaError, Infinity);
    const cov = covariance([0.1, 0.2], [[1, 0.5], [0.5, 1]]);
    const both = propagate((x, y) => [x + y, x - y], [1, 2], cov);
    [[0.07, -0.03], [-0.03, 0.03]].forEach((row, i) => row.forEach((v, j) => assert.ok(Math.abs(both.covariance[i][j] - v) < 1e-14)));
    const back = propagate((a, b) => [(a + b) / 2, (a - b) / 2], both.value, both.covariance);
    cov.forEach((row, i) => row.forEach((v, j) => assert.ok(Math.abs(back.covariance[i][j] - v) < 1e-14)));
    // An offset hides no error, and neither does a correlation that is almost perfect.
    const lifted = propagate((x) => 1e14 + x * x, 0, 1, { random });
    assert.ok(lifted.method === "sampling" && !lifted.linear && Math.abs(lifted.sigma - Math.SQRT2) < 0.3, `sigma ${lifted.sigma}`);
    assert.ok(Math.abs(propagate((x) => x, 1e15, 1).sigma - 1) < 1e-3 && propagate((x) => Math.sin(x) ** 2 + Math.cos(x) ** 2, 1, 0.3).method === "derivative");
    assert.throws(() => propagate((x) => x, 1e16, 1), { name: "RangeError", message: /nearer origin/ });
    const many = new Array(1000).fill(1); // half a million pairs, which sampling has no use for
    assert.ok(Math.abs(propagate((...x) => x.reduce((a, b) => a + b), many, many, { method: "sampling", samples: 100, random }).sigma / Math.sqrt(1000) - 1) < 0.3);
    const drawn = (top) => propagate((x) => top + x * x, 0, 1, { method: "sampling", samples: 20000, random: () => 0.5 }).sigma;
    assert.ok(Math.abs(drawn(1e14) / drawn(0) - 1) < 0.01, `sigma ${drawn(1e14)} for ${drawn(0)}`);
    assert.deepEqual([propagate(() => 1e14, 0, 1).method, propagate(() => 1e14, 0, 1).sigma], ["derivative", 0]);
    const r = 1 - 1e-12;
    assert.ok(Math.abs(propagate((x, y) => x - y, [0, 0], [[1, r], [r, 1]], { method: "derivative" }).sigma / Math.sqrt(2 * (1 - r)) - 1) < 1e-3);
    assert.ok(propagate((x, y) => x - 3 * y, [0, 0], [[9, 3], [3, 1]]).sigma < 1e-15);
    const one = propagate((x) => 2 * x, 1, 0.1, { method: "sampling", random });
    assert.deepEqual([one.linear, one.nonlinearity, one.contributions], [null, null, null]);
    const f = (x) => x;
    for (const bad of [() => propagate(f, 1, -1), () => propagate(f, 1, [1, 1]), () => propagate(f, [], []), () => propagate(f, NaN, 1), () => propagate(f, 1, 1, { method: "best" }), () => propagate(f, 1, 1, { tolerance: -1 }), () => propagate(f, 1, 1, { samples: 5 }),
      () => propagate(() => ({ re: 1, im: 1 }), 1, 1), () => propagate(() => [], 1, 1), () => propagate(() => NaN, 1, 1), () => propagate((x) => (x > 1 ? [1, 1] : [1]), 1, 1), () => propagate((x, y) => x + y, [1, 1], [[1, 2], [2, 1]]),
      () => propagate((x, y) => x + y, [1, 1], [[1, 0.5], [0, 1]]), () => propagate((x, y) => x + y, [1, 1], [[1], [0, 1]]), () => propagate(f, 1, 1, { method: "sampling", random: () => 1 }), () => covariance([1, 1], [[1, 2], [2, 1]]), () => covariance([1, 1], [[1, 0]]),
      () => covariance([1, -1], [[1, 0], [0, 1]]), () => covariance([1, 1], [[2, 0], [0, 1]])]) assert.throws(bad, RangeError);
    assert.throws(() => propagate(() => { throw new TypeError("mine"); }, 1, 1), /mine/);
  });

  test(`${name}: textbook conventions`, () => {
    const { convert, fourier, infiniteWell, finiteWell } = qm.conventions;
    const g = qm.Grid.periodic({ n: 256, length: 40, center: 0.7 });
    const psi = qm.packets.freeGaussian({ sigma0: 1.3, x0: 0.9, k0: 1.5 }).psi(g.x);
    for (const name of ["symmetric", "one_sided", "forward", "cycles", "momentum"]) {
      for (const sign of [-1, 1]) {
        const F = fourier({ name, sign, hbar: 1.7 });
        const { q, phi } = F.fromCore(g.k, g.toK(psi));
        let [re, im] = [0, 0];
        g.x.forEach((x, i) => {
          const angle = -F.scale * q[140] * x;
          re += psi.re[i] * Math.cos(angle) - psi.im[i] * Math.sin(angle);
          im += psi.re[i] * Math.sin(angle) + psi.im[i] * Math.cos(angle);
        });
        assert.ok(Math.hypot(phi.re[140] - F.factor * g.dx * re, phi.im[140] - F.factor * g.dx * im) < 1e-12 && Math.sign(F.scale) === -sign);
        const total = phi.re.reduce((sum, v, i) => sum + v * v + phi.im[i] ** 2, 0) * Math.abs(q[1] - q[0]) * F.weight;
        assert.ok(Math.abs(total - 1) < 1e-12);
        const home = F.toCore(q, phi);
        assert.ok(maxAbsDiff(home.phi, g.toK(psi)) < 1e-14 && Math.abs(home.k[3] - g.k[3]) < 1e-13);
      }
    }
    assert.deepEqual(fourier({ factor: 0.5, scale: 3 }).fromCore(1.5, 0), { q: 0.5, phi: 0 });
    const w = infiniteWell({ size: 1.6, layout: "centred" });
    [Math.cos, Math.sin, Math.cos, Math.sin].forEach((f, i) => assert.ok(Math.abs(w.psi(i + 1, 0.3) - Math.sqrt(2 / 1.6) * f(((i + 1) * Math.PI * 0.3) / 1.6)) < 1e-14));
    assert.ok(Math.abs(w.meanX(2)) < 1e-15 && w.xMatrix(1, 2) > 0 && w.psi(1, 0.81) === 0 && w.psi(1, [0, 0.81]).length === 2);
    const [rim, bottom] = ["rim", "bottom"].map((zero) => finiteWell({ V0: 30, size: 0.8, layout: "half_width", zero }));
    assert.ok(Math.abs(bottom.energy(2) - rim.energy(2) - 30) < 1e-12 && rim.energy(2) === qm.wells.finite({ V0: 30, a: 0.8 }).energy(2) && bottom.left === -0.8);
    assert.ok(Math.abs(convert(convert(1.7, "decay", "half_life", "linewidth"), "decay", "linewidth", "half_life") - 1.7) < 1e-15);
    for (const bad of [() => convert(1, "colour", "a", "b"), () => convert(1, "size", "radius", "width"), () => convert(1, "size", "width", "toString"), () => convert(0, "decay", "population", "lifetime"), () => fourier({ name: "mine" }), () => fourier({ sign: 0 }),
      () => fourier({ hbar: 0 }), () => fourier({ factor: -1 }), () => fourier({ factor: NaN }), () => fourier({ scale: 0 }), () => infiniteWell({ size: 1, layout: "left" }), () => infiniteWell({ size: 0 }), () => finiteWell({ V0: 1, size: 1, zero: "top" }), () => rim.energy(99)]) {
      assert.throws(bad, RangeError);
    }
  });

  test(`${name}: vortex worldlines resolve a transient pair when the middle frame is kept`, () => {
    const { worldlines } = qm.fluid;
    const circle = [-1, 0, 1].flatMap(t => [-0.5, 0.5].flatMap(y => [-1, 0, 1].map(x => Math.atan2(y, x*x + t*t - 0.4))));
    assert.deepEqual(worldlines(circle, [3, 2, 3]), { ambiguous: [], masked: [], paths: [
      [[0.5, 0.5, 1], [1, 0.5, 0.5], [1.5, 0.5, 1], [1, 0.5, 1.5], [0.5, 0.5, 1]],
    ] });
    assert.deepEqual(worldlines([...circle.slice(0, 6), ...circle.slice(-6)], [3, 2, 2]).paths, []);
    const seam = Float64Array.from({ length: 8 * 8 * 3 }, (_, i) =>
      Math.atan2(Math.sin(Math.PI * ((i >> 3) % 8 - 0.5) / 4), Math.sin(Math.PI * (i % 8 - (i >> 6) + 0.5) / 4)));
    const { paths, ambiguous, masked } = worldlines(seam, [8, 8, 3], { periodic: true });
    assert.deepEqual([ambiguous, masked], [[], []]);
    assert.deepEqual(paths[0], [[7.5, 0.5, 0], [0, 0.5, 0.5], [0.5, 0.5, 1], [1, 0.5, 1.5], [1.5, 0.5, 2]]);
    assert.deepEqual(paths.map(p => p.at(-1)[2] - p[0][2]), [2, 2, -2, -2]);
  });

  test(`${name}: worldlines leave uncertain cells open and reject malformed grids`, () => {
    const { worldlines } = qm.fluid, plane = [0, 1.4, -1.4, 3], shape = [2, 2, 2];
    const result = worldlines([...plane, ...plane, NaN, Math.PI, 0, 0, ...plane, ...plane], [2, 2, 5]);
    assert.deepEqual(result, { ambiguous: [], masked: [[0, 0, 1], [0, 0, 2]], paths: [
      [[0.5, 0.5, 0], [0.5, 0.5, 1]], [[0.5, 0.5, 3], [0.5, 0.5, 4]],
    ] });
    const seven = Array(7).fill(0);
    for (const phases of [[...seven, Math.PI - 5e-13], [...plane, ...plane.map(x => -x)]]) {
      assert.deepEqual(worldlines(phases, shape), { paths: [], masked: [], ambiguous: [[0, 0, 0]] });
    }
    assert.deepEqual(worldlines([...seven, Math.PI - 2e-12], shape).ambiguous, []);
    for (const bad of [Infinity, -3.15, null, "1"]) assert.throws(() => worldlines([...seven, bad], shape), RangeError);
    for (const bad of [null, [2, 2], [4, 2, 1], [3, 2, 2], [2.5, 2, 2]]) assert.throws(() => worldlines([...plane, ...plane], bad), RangeError);
    for (const periodic of [true, 1]) assert.throws(() => worldlines([...plane, ...plane], shape, { periodic }), RangeError);
  });

  test(`${name}: vortex links need a single choice in both directions`, () => {
    const { link } = qm.fluid, a = { x: 0, y: 0, sign: 1 }, b = { ...a, x: 1 }, c = { ...a, x: 1.25 };
    assert.deepEqual(link([a, c], [b], { reach: 1 }), { links: [], before: [1, 1], after: [2] });
    assert.deepEqual(link([b], [c, a], { reach: 1 }), { links: [], before: [2], after: [1, 1] });
    assert.deepEqual(link([], [], { reach: 1 }), { links: [], before: [], after: [] });
    assert.deepEqual(link([a], [{ ...a, sign: -1 }, c], { reach: 1 }), { links: [], before: [0], after: [0, 0] });
    assert.deepEqual(link([a], [{ ...b, x: -9 }], { reach: 1, period: [10, 4] }).links, [{ i: 0, j: 0, dx: 1, dy: 0 }]);
    for (const period of [[2, 4], [5, -1], [6], [4, Infinity]]) assert.throws(() => link([], [], { reach: 1, period }), RangeError);
    for (const v of [{ ...a, sign: 0 }, { ...a, y: NaN }]) assert.throws(() => link([], [v], { reach: 1 }), RangeError);
    for (const reach of [0, -1, NaN, Infinity]) assert.throws(() => link([], [], { reach }), RangeError);
  });

  test(`${name}: choosing gaps uses exactly the available intervals`, () => {
    const { nextGap } = qm.fluid;
    let short = 3, long = 2, time = 0;
    for (const prefer of [false, true, true, true, true]) {
      const step = nextGap(short, long, prefer);
      time += step.gap;
      ({ short, long } = step);
      assert.equal(time + short + 2 * long, 7);
    }
    assert.equal(time, 7);
    assert.deepEqual(nextGap(short, long, false), { gap: 0, short: 0, long: 0 });
    assert.deepEqual(nextGap(0, 2 ** 32 - 1, false), { gap: 2, short: 0, long: 2 ** 32 - 2 });
    for (const bad of [-1, 0.5, true, 2 ** 32, "1"]) assert.throws(() => nextGap(bad, 1, false), RangeError);
    assert.throws(() => nextGap(1, 1, 1), RangeError);
  });

  test(`${name}: nearest requires strict minima at both ends, including across a seam`, () => {
    const { nearest } = qm.fluid, a = { x: 0, y: 0, sign: 1 }, b = { ...a, x: 1 }, c = { ...a, x: 9 };
    const opts = { reach: 1, period: [10, 4] };
    assert.deepEqual(nearest([a], [b, c], opts), { links: [], before: [2], after: [1, 1] });
    assert.deepEqual(nearest([b, c], [a], opts), { links: [], before: [1, 1], after: [2] });
    // Both squared distances are 85, even if a scaled hypot rounds them differently.
    assert.deepEqual(nearest([a], [{ ...a, x: 7, y: 6 }, { ...a, x: 9, y: 2 }], { reach: 10 }).links, []);
    const p = { ...a, x: 9.75 };
    assert.deepEqual(nearest([b, c, p], [a], opts), {
      links: [{ i: 2, j: 0, dx: 0.25, dy: 0 }], before: [1, 1, 1], after: [3],
    });
    assert.deepEqual(nearest([p, b, p], [a], opts).links, []);
    assert.deepEqual(nearest([a], [{ ...a, sign: -1 }, b], opts).links, [{ i: 0, j: 1, dx: 1, dy: 0 }]);
    assert.deepEqual(nearest([], [a], opts), { links: [], before: [], after: [0] });
    assert.throws(() => nearest([a], [{ ...b, sign: 0 }], opts), RangeError);
    assert.throws(() => nearest([], [], { reach: 2, period: [10, 4] }), RangeError);
  });

  test(`${name}: a Bogoliubov mode carries the density response of a uniform gas`, () => {
    const gas = qm.fluid.gas({ grid: qm.Grid2D.periodic({ n: 8, length: 8 }), g: 0.9, density: 1.2, m: 0.8, hbar: 1.1 });
    const ks = [0.1, 1, 10];
    const { u, v, structure } = gas.bogoliubov(ks);
    ks.forEach((k, i) => {
      assert.ok(close(u[i] ** 2 - v[i] ** 2, 1, 1e-13));
      assert.ok(close((u[i] - v[i]) ** 2, structure[i], 1e-13));
      assert.ok(close(gas.hbar * gas.frequency(k) * structure[i], (gas.hbar * k) ** 2 / (2 * gas.m), 1e-13));
    });
    for (const bad of [0, -1, [1, NaN], Infinity]) assert.throws(() => gas.bogoliubov(bad), RangeError);
  });

  test(`${name}: a flat quantum fluid`, () => {
    const g = qm.Grid2D.periodic({ n: 64, length: 64, center: [3, -5] });
    const gas = qm.fluid.gas({ grid: g, g: 2, density: 0.5 });
    const V = qm.fluid.box({ grid: g, side: 48, height: 5 });
    const rest = gas.settle(V.map((v) => Math.sqrt(Math.max(0.5 * (1 - v), 0))), { V, time: 12 });
    const want = [{ x: -7.3, y: 6.2, sign: 1 }, { x: 12.4, y: -14.6, sign: -1 }, { x: 18, y: 9.1, sign: -1 }];
    const inside = V.map((v) => (v < 0.02 ? 1 : 0));
    const start = gas.imprint(rest, { vortices: want, side: 48 });
    const byX = (list) => list.toSorted((a, b) => a.x - b.x);
    const found = byX(gas.vortices(start, { inside }));
    assert.equal(found.length, 3);
    found.forEach((v, i) => assert.ok(v.sign === want[i].sign && Math.hypot(v.x - want[i].x, v.y - want[i].y) < 0.1));
    assert.ok(close(qm.fluid.likeness(want), 2 / 3, 1e-14));
    // The loop takes energy out, and the vortices stay. A potential put in leaves the stepper it came from as it was.
    let psi = gas.settle(start, { V, time: 3 });
    const first = gas.energy(psi, { V });
    const open = qm.evolve2d.splitStep({ grid: g, V, dt: 0.25, g: 2 });
    const density = (f) => f.re.map((v, q) => v * v + f.im[q] ** 2);
    const watch = gas.loop({ rate: (k) => 0.05 * Math.exp(-((k / 0.75) ** 6)), time: 0.5 });
    let stepper = open;
    const [once, norm] = [open.step(psi, 2), g.norm(psi)];
    for (let i = 0; i < 60; i++) {
      psi = stepper.step(psi, 2);
      stepper = stepper.potential(watch.look(density(psi)).map((v, q) => v + V[q]));
    }
    assert.ok(gas.energy(psi, { V }) < first - 0.01 && gas.vortices(psi, { inside }).length === 3 && close(g.norm(psi), norm, 1e-11));
    const same = open.step(gas.settle(start, { V, time: 3 }), 2);
    assert.ok(same.re.every((v, q) => v === once.re[q]));
    // Its parts, its budget, its signs on a closed sheet, and its bad input.
    const h = qm.Grid2D.periodic({ n: [32, 64], length: [20, 30] });
    const free = qm.fluid.gas({ grid: h, g: 0.9, density: 1.2, m: 0.8, hbar: 1.1 });
    const wave = (a, b, by) => Float64Array.from({ length: h.size }, (_, q) => by * Math.cos((2 * Math.PI * (a * Math.floor(q / 64) * 2 + b * (q % 64))) / 64 + a - b));
    const field = { re: wave(1, 0, 0.1).map((v, q) => 1.1 + v + wave(1, 2, 0.08)[q]), im: wave(0, 1, 0.1).map((v, q) => v + wave(2, -1, 0.05)[q]) };
    const phase = Float64Array.from({ length: h.size }, (_, q) => 2 * Math.PI * (Math.floor(q / 64) / 32 - (q % 64) / 64));
    const plane = { re: phase.map(Math.cos), im: phase.map(Math.sin) };
    const motion = free.motion(plane);
    assert.ok(close(motion.vx, 1.1 * h.gx.dk / 0.8, 1e-13) && close(motion.vy, -1.1 * h.gy.dk / 0.8, 1e-13));
    assert.ok(motion.internal < 1e-24 && close(motion.bulk, motion.kinetic, 1e-13));
    const parts = free.spectra(field);
    const sum = ["vortical", "sound", "pressure", "squeezed"].reduce((s, part) => s + parts[part].reduce((t, v) => t + v, 0), 0) * parts.k[1];
    assert.ok(close(sum, free.energy(field), 1e-7), `${sum} against ${free.energy(field)}`);
    // A hill in the phase makes a flow without vortices, whose spectrum is known.
    const s = 1.6;
    const hill = Float64Array.from({ length: h.size }, (_, q) => 0.3 * Math.exp(-(h.gx.x[Math.floor(q / 64)] ** 2 + h.gy.x[q % 64] ** 2) / (2 * s * s)));
    const at = free.spectraAt({ re: hill.map((v) => Math.sqrt(1.2) * Math.cos(v)), im: hill.map((v) => Math.sqrt(1.2) * Math.sin(v)) }, [0.1, 1, 1.7]);
    at.k.forEach((k, i) => assert.ok(close(at.sound[i], ((1.2 * 1.1 ** 2) / 0.8) * Math.PI * s ** 4 * 0.09 * k ** 3 * Math.exp(-((k * s) ** 2)), 1e-6) && Math.abs(at.vortical[i]) < 1e-7));
    const [U, W, dt] = [wave(1, 1, 0.2), wave(2, 1, 0.1), 0.004];
    const budget = free.flux(field, [0.4, 0.9], { V: U, loop: W });
    const held = [-dt, dt].map((step) => free.flux(qm.evolve2d.splitStep({ grid: h, V: U.map((v, q) => v + W[q]), dt: step, m: 0.8, hbar: 1.1, g: 0.9 }).step(field), [0.4, 0.9]).held);
    for (const i of [0, 1]) assert.ok(close(budget.up[i] + budget.pressure[i] + budget.beams[i] + budget.loop[i], (held[1][i] - held[0][i]) / (2 * dt), 2e-3, 1e-5));
    const wild = { re: wave(1, 0, 1).map((v, q) => v + wave(2, 3, 0.8)[q]), im: wave(0, 1, 1).map((v, q) => v + wave(-1, 2, 0.7)[q]) };
    const signs = free.vortices(wild).map((v) => v.sign);
    assert.ok(signs.length > 1 && signs.reduce((s, v) => s + v, 0) === 0);
    const one = new Float64Array(h.size).fill(1);
    for (const bad of [
      () => qm.fluid.gas({ grid: h, g: 0 }), () => qm.fluid.gas({ grid: qm.Grid2D.periodic({ n: [12, 16], length: 8 }) }), () => qm.fluid.gas({ grid: {} }), () => qm.fluid.box({ grid: h, side: 0, height: 1 }),
      () => qm.fluid.flat({ a: 1, omega: 0 }), () => free.energy(one.slice(1)), () => free.energy(one, { V: one.slice(1) }), () => free.spectra(one, { inside: [1] }), () => free.spectraAt(one, 0), () => free.spectraAt(one, [1, NaN]), () => free.vortices(one, { inside: [1] }), () => free.flux(one, [0]),
      () => free.motion(new Float64Array(h.size)), () => free.motion(one.slice(1)),
      () => free.loop({ rate: 1, time: 0 }), () => free.loop({ rate: NaN, time: 1 }), () => free.loop({ rate: 1, time: 1, delay: 0.5 }), () => free.loop({ rate: 1, time: 1 }).look([1]), () => free.settle(one, { V: one, time: 0 }),
      () => free.imprint(one, { vortices: [{ x: 9, y: 0, sign: 1 }], side: 12 }), () => free.imprint(one, { vortices: [{ x: 0, y: 0, sign: 3 }], side: 12 }), () => free.fastestFading(1, 0),
      () => qm.evolve2d.splitStep({ grid: h, V: one, dt: 0.1, g: Infinity }), () => open.potential([1]),
    ]) assert.throws(bad, RangeError, String(bad));
  });

  test(`${name}: two equal point vortices rotate with their midpoint fixed`, () => {
    const run = (options) => qm.fluid.vortexPair({ x1: 1, y1: 0, x2: -1, y2: 0, circulation: 2 * Math.PI, t: Math.PI, ...options });
    for (const sign of [-1, 1]) {
      const p = run({ circulation: sign * 2 * Math.PI });
      assert.ok(p.distance === 2 && p.omega === sign / 2);
      assert.ok(Math.hypot(p.x1, p.y1 - sign, p.x2, p.y2 + sign) < 1e-14);
    }
    const start = { x1: -3, y1: 4, x2: 2, y2: 5 };
    const p = run(start);
    assert.ok(Math.abs(p.x1 + p.x2 + 1) < 1e-14 && Math.abs(p.y1 + p.y2 - 9) < 1e-14);
    assert.ok(Math.abs(Math.hypot(p.x1 - p.x2, p.y1 - p.y2) - Math.sqrt(26)) < 1e-14);
    const back = run({ ...p, t: -Math.PI });
    for (const key of Object.keys(start)) assert.ok(Math.abs(back[key] - start[key]) < 1e-14);
    for (const scale of [1e-200, 1e200]) {
      const end = run({ x1: scale, x2: -scale, circulation: 2 * Math.PI * scale, t: Math.PI * scale });
      assert.ok(Math.abs(end.y1 / scale - 1) < 1e-14 && Math.abs(end.omega * scale - 0.5) < 1e-14);
    }
    const far = run({ x1: 1e200, x2: 0, circulation: 1, t: 1 });
    assert.ok(far.omega === 0 && Math.abs(far.y1 * 1e200 - 0.5 / Math.PI) < 1e-14);
    for (const bad of [{ x1: -1 }, { y1: Infinity }, { t: NaN }, { circulation: true }, { x1: 1e-200, x2: 0 }]) {
      assert.throws(() => run(bad), RangeError);
    }
  });

  test(`${name}: a critically damped wave loses the energy missing from its motion`, () => {
    const run = (options) => qm.fluid.dampedMode({ omega: 1, rate: 1, q: 1, p: 0, dt: 1, steps: 1, ...options });
    assert.deepEqual(run({ steps: 0 }), { q: 1, p: 0, loss: 0 });
    assert.equal(run({ omega: 0, rate: 1e-20, p: 1 }).loss, 2e-20);
    const errors = [16, 32, 64].map((steps) => {
      const { q, p, loss } = run({ steps, dt: 1 / steps });
      assert.ok(loss > 0 && Math.abs((q * q + p * p) / 2 + loss - 0.5) < 1e-14);
      return Math.hypot(q - 2 / Math.E, p + 1 / Math.E);
    });
    for (const i of [0, 1]) assert.ok(Math.abs(errors[i] / errors[i + 1] - 4) < 0.02);
    for (const bad of [{ omega: -1 }, { rate: -1 }, { q: NaN }, { p: Infinity }, { q: [1, 2] }, { dt: 0 }, { steps: true }, { steps: -1 }, { steps: 0.1 }, { steps: 1000001 }]) {
      assert.throws(() => run(bad), RangeError);
    }
  });
}

// --- the two JavaScript implementations agree with each other, beyond the oracle --------------------------------------------
if (loaded["qmkit.js"] && loaded.wasm) {
  const js = loaded["qmkit.js"];
  const rs = loaded.wasm;
  const near = (a, b, rel, abs) => {
    const A = typeof a === "number" ? [a] : a;
    const B = typeof b === "number" ? [b] : b;
    assert.equal(A.length, B.length);
    for (let i = 0; i < A.length; i++) assert.ok(close(A[i], B[i], rel, abs), `[${i}] ${A[i]} vs ${B[i]}`);
  };
  const nearC = (a, b, rel, abs) => {
    near(a.re, b.re, rel, abs);
    near(a.im, b.im, rel, abs);
  };

  test("qmkit.js and wasm agree", () => {
    const r = rng(11);
    for (const n of [8, 31, 100, 256, 300]) {
      const gj = js.Grid.periodic({ n, length: 7.5, center: 0.4 });
      const gr = rs.Grid.periodic({ n, length: 7.5, center: 0.4 });
      near(gj.x, gr.x, 0, 0);
      const psi = { re: Float64Array.from({ length: n }, r), im: Float64Array.from({ length: n }, r) };
      nearC(gj.toK(psi), gr.toK(psi), 1e-12, 1e-13);
      nearC(gj.fromK(psi), gr.fromK(psi), 1e-12, 1e-13);
    }
    for (const [V0, a] of [[10, 1], [50, 0.5]]) {
      const fj = js.wells.finite({ V0, a });
      const fr = rs.wells.finite({ V0, a });
      near(fj.boundStates().map((s) => s.E), fr.boundStates().map((s) => s.E), 0, 0);
    }
    const edges = [-1, 0, 0.3, 1.2];
    const V = [0, 2, -1, 5, 0.5];
    for (const E of [0.6, 1.9, 2.5, 7]) {
      const a = js.scatter.piecewise({ edges, V }).solve(E);
      const b = rs.scatter.piecewise({ edges, V }).solve(E);
      near([a.r.re, a.r.im, a.t.re, a.t.im], [b.r.re, b.r.im, b.t.re, b.t.im], 1e-11, 1e-12);
    }
    const d = js.Grid.dirichlet({ n: 400, xMin: -6, xMax: 6 });
    const dr = rs.Grid.dirichlet({ n: 400, xMin: -6, xMax: 6 });
    const Vh = d.x.map((x) => 0.5 * x * x);
    const ej = js.solve1d.eigen({ V: Vh, grid: d, count: 4 });
    const er = rs.solve1d.eigen({ V: Vh, grid: dr, count: 4 });
    near(ej.energies, er.energies, 1e-13, 1e-13);
    ej.states.forEach((s, i) => near(s, er.states[i], 0, 1e-9));
    const planes = [js, rs].map((qm) => {
      const grid = qm.Grid2D.periodic({ n: [48, 40], length: [12, 10], center: [0.3, -0.2] });
      const at = (f) => Float64Array.from({ length: grid.size }, (_, q) => f(grid.x[Math.floor(q / 40)], grid.y[q % 40]));
      const region = at((x, y) => Math.max(2.4 - Math.hypot(x + 3, 1.2 * y), 2.7 - Math.hypot(x - 4, y + 1)));
      return qm.solve2d.eigen({ V: at((x, y) => Math.cos(2 * x + y)), grid, region, m: 0.8, hbar: 1.2, count: 12 });
    });
    near(planes[0].energies, planes[1].energies, 1e-11, 0);
    planes[0].states.forEach((s, i) => near(s, planes[1].states[i], 0, 1e-7));
    const g = js.Grid.periodic({ n: 256, length: 40 });
    const grr = rs.Grid.periodic({ n: 256, length: 40 });
    const Vb = g.x.map((x) => (Math.abs(x) < 1 ? 2 : 0));
    const psi0 = js.packets.freeGaussian({ sigma0: 1.5, x0: -8, k0: 2 }).psi(g.x);
    const mask = js.evolve1d.absorbingMask({ grid: g, width: 5 });
    near(mask, rs.evolve1d.absorbingMask({ grid: grr, width: 5 }), 1e-15, 0);
    nearC(
      js.evolve1d.splitStep({ grid: g, V: Vb, dt: 0.01, mask }).step(psi0, 200),
      rs.evolve1d.splitStep({ grid: grr, V: Vb, dt: 0.01, mask }).step(psi0, 200),
      0,
      1e-11,
    );
  });

  test("qmkit.js and wasm agree on the demo physics", () => {
    const [a, b] = [js, rs].map((qm) => {
      const g = qm.Grid.periodic({ n: 64, length: 16, center: 0.4 });
      const p = [-1.3, 0, 0.2, 2.9];
      const cat = qm.phaseSpace.cat({ alpha: { re: 1.2, im: -0.4 }, phase: 0.7, kappa: 0.3, omega: 1.4, m: 0.8, hbar: 1.1 });
      const h = qm.hydrogen({ Z: 1.5 });
      const psi = h.psi([4, 3, -2], [0.1, 2, -3], [1, 0, 4], [0, 5, -1]);
      const q = qm.Grid2D.periodic({ n: [32, 16], length: [16, 10] });
      const A = qm.evolve2d.fluxTube({ grid: q, flux: 0.35, radius: 0.7, center: [0.2, -0.3] });
      const start = q.product(qm.packets.freeGaussian({ sigma0: 1, x0: -3, k0: 2 }).psi(q.x), qm.packets.freeGaussian({ sigma0: 1.2 }).psi(q.y));
      const moved = qm.evolve2d.splitStep({ grid: q, V: new Float64Array(q.size), dt: 0.02, A }).step(start, 50);
      return [
        qm.phaseSpace.wigner({ psi: qm.packets.freeGaussian({ sigma0: 0.9, k0: 1 }).psi(g.x), grid: g, p, hbar: 1.1 }),
        cat.wigner([-2, 0.3, 1], p, 0.6), cat.density([-2, 0.3, 1], 0.6), Object.values(cat.amplitude(0.6)), [cat.coherence(0.6), cat.meanN(0.6), cat.purity(0.6), cat.x0],
        psi.re, psi.im, h.radial(5, 2, [0, 1, 7]), h.polar(3, -1, [-1, 0.2, 1]), [h.a, h.energy(3), h.meanR(3, 1), h.rMatrix(3, 1, 2, 0)],
        h.positionMatrix([3, 2, 1], [2, 1, 0]).flatMap((v) => [v.re, v.im]), qm.qubit.bloch({ re: 1, im: 2 }, 0.5), ...A, moved.re, moved.im,
      ];
    });
    a.forEach((v, i) => near(v, b[i], 1e-11, 1e-12));
  });

  test("qmkit.js and wasm agree on paths, photons, frames, the lattice and Zeno", () => {
    const [a, b] = [js, rs].map((qm) => {
      const x = [-1.3, 0, 0.2, 2.9];
      const k = qm.paths.kinked({ t1: 0.7, t2: 1.9, m: 1.2, hbar: 0.3 });
      const l = qm.lattice.optical({ depth: 9, d: 1.3, m: 0.8, hbar: 1.1 });
      const d = qm.zeno.decay({ rate: 0.7, width: 1.4, detuning: 2 });
      const g = qm.Grid.periodic({ n: 256, length: 32 * 1.3 });
      const p = l.packet({ grid: g, x0: 1.3, sigma: 2, k0: 0.4, band: 1 });
      const psi = { re: Float64Array.from({ length: 64 }, (_, i) => Math.sin(i * i)), im: Float64Array.from({ length: 64 }, (_, i) => Math.cos(3 * i)) };
      const both = (z) => (z.re.length ? [...z.re, ...z.im] : [z.re, z.im]);
      return [
        both(k.arrow(0.2, x, -0.5)), k.action(0.2, x, -0.5), both(k.whole.kernel(0.2, x)), both(k.opening(0.2, -0.5, -9, 9)), [k.zone, k.straight(0.2, -0.5), k.action(0.1, 0.2, 0.3)],
        both(k.opening(0.2, -0.5, -Infinity, 0.3)), both(qm.paths.meanArrow({ kinks: 5, spread: 0.7 })), [qm.paths.action({ x, dt: 0.1, m: 2, V: x })],
        qm.hom.overlap(x, { sigma: 1.3, detuning: 0.5, angle: 0.2, purity: 0.7 }), Object.values(qm.hom.probabilities(0.7, { reflectivity: 0.3, statistics: "fermions" })),
        both(qm.frames.change(psi)), [qm.frames.purity(psi), qm.hom.visibility(0.4), qm.hom.classical(0.4)],
        l.energy(x, 2), l.velocity(x, 1), l.potential(x), [l.recoil, l.width, l.gap, l.blochPeriod(-2), l.swing(2), l.zener(2), l.energy(0.3)], both(p), l.populations(p, g, 4),
        d.survival(x.map(Math.abs)), [d.watched(3, 7), d.watchedRate(0.5), d.golden, d.zenoTime, d.survival(1)], both(d.amplitude(0.4)),
      ];
    });
    a.forEach((v, i) => near(v, b[i], 1e-10, 1e-11));
  });

  test("qmkit.js and wasm agree on a free field", () => {
    const [a, b] = [js, rs].map((qm) => {
      const g = qm.Grid.periodic({ n: 45, length: 11, center: 0.3 });
      const [phi, pi] = [1.7, 2.9].map((v) => Float64Array.from(g.x, (x, j) => Math.sin(v * x + j * j)));
      return [0, 0.7].flatMap((mass) => {
        const f = qm.field.scalar({ mass, c: 1.2, hbar: 0.9 });
        const { psi, energy } = f.particle({ re: phi, im: pi }, g, -1.4);
        return [[f.gap, f.frequency(2), f.velocity(-2), f.velocity(0), f.zeroPoint(g)], f.frequency(g.k), f.velocity(g.k), ...Object.values(f.evolve(phi, pi, g, 4.3)), f.energy(phi, pi, g),
          ...Object.values(f.ripple({ re: phi, im: pi }, g, 2)), ...Object.values(f.ripple(phi, g)), psi.re, psi.im, energy, f.quanta(phi, pi, g), f.correlation(g), f.sample(phi, g)];
      });
    });
    a.forEach((v, i) => near(v, b[i], 1e-10, 1e-11));
    for (const qm of [js, rs]) {
      const [f, g] = [qm.field.scalar({ mass: 1 }), qm.Grid.periodic({ n: 8, length: 4 })];
      const flat = new Float64Array(8);
      for (const bad of [() => qm.field.scalar({ mass: -1 }), () => qm.field.scalar({ c: 0 }), () => f.evolve(flat, new Float64Array(7), g, 1), () => f.sample(new Float64Array(9), g), () => f.ripple(new Float64Array(9), g),
        () => f.correlation(qm.Grid.dirichlet({ n: 8, xMin: 0, xMax: 1 }))]) assert.throws(bad);
      assert.equal(qm.field.scalar().velocity(0), 0);
      // A massless field has no particle at rest: that part of psi is left out, and the rest stays.
      const [few, half] = [qm.Grid.periodic({ n: 8, length: 8 }), Math.sqrt(1 / 8)];
      const wave = (part) => ({ re: Float64Array.from(few.x, (x) => 0.6 * part + 0.8 * half * Math.cos((2 * Math.PI * x) / 8)), im: Float64Array.from(few.x, (x) => 0.8 * half * Math.sin((2 * Math.PI * x) / 8)) });
      const left = qm.field.scalar().particle(wave(half), few).psi;
      near([...left.re, ...left.im], [...wave(0).re, ...wave(0).im], 0, 1e-14);
    }
  });

  test("qmkit.js and wasm agree on Grover's search, Shor's algorithm and the ions", () => {
    const [a, b] = [js, rs].map((qm) => {
      const s = qm.grover.search({ items: 1024, marked: 3 });
      const r = qm.shor.register({ period: 12, qubits: 14 });
      const g = qm.ions.gate({ coupling: 0.3, detuning: -0.7, nbar: 2, heating: 0.01 });
      const both = (z) => (z.re.length ? [...z.re, ...z.im] : [z.re, z.im]);
      const N = { modulus: 91, qubits: 14 };
      return [
        [s.angle, s.best, s.success(7.8), s.classical(100), qm.grover.search({ items: 5, marked: 5 }).success(1)], both(s.amplitudes(2.3).marked), both(s.amplitudes(9.7).rest),
        [r.size, r.teeth(), r.teeth(11), r.probability(1366)], r.probabilities(), both(r.amplitude(1365, { offset: 5 })), both(r.amplitude(77, { offset: 5, teeth: 9 })),
        [3, 5, 2].map((base) => qm.shor.order({ base, modulus: 91 })), [qm.shor.qubits(N), qm.shor.power({ base: 5, exponent: 1000, modulus: 91 })],
        qm.shor.convergents({ reading: 6827, ...N }).flat(), [6827, 0, 8192].map((reading) => qm.shor.period({ reading, base: 2, ...N })),
        qm.shor.factors({ base: 2, period: 12, modulus: 91 }), qm.shor.factors({ base: 3, period: 0, modulus: 91 }), [qm.shor.chance({ base: 7, modulus: 15 })],
        both(g.displacement([0, 1, 5])), both(g.displacement(2)), g.phase([0, 1, 5]), g.blur([0, 1, 5]), Object.values(g.populations(3)), [g.fidelity(4), g.radius, g.loopTime, g.blur(1)],
        Object.values(qm.ions.design({ coupling: 0.2, loops: 3 })),
      ];
    });
    a.forEach((v, i) => near(v, b[i], 1e-11, 1e-12));
  });

  test("qmkit.js and wasm agree on atoms that bunch, spins, a condensate and teleportation", () => {
    const [a, b] = [js, rs].map((qm) => {
      const x = [0, 0.2, 0.7, 1];
      const both = (z) => [...z.re, ...z.im];
      return [
        qm.hbt.g2(x, { length: 0.8, statistics: "fermions", blur: 0.3, axes: 2 }), [qm.hbt.length({ size: 2, t: 3 }), qm.hbt.g2(0.2, { length: 1 })],
        qm.spin.rotation({ j: 7.5, angle: -1.2 }), qm.spin.kernel(20), both(qm.spin.twisted({ n: 33, angle: 0.4 })), Object.values(qm.spin.twist({ n: 33, angle: 0.4 })),
        qm.spin.kernel(12.5, 0.6), ...[qm.spin.evolve(qm.spin.twisted({ n: 24, angle: 0.1 }), { t: 0.3, field: [0.4, -1, 0.2], twist: [[0.1, 0.02, 0], [0.02, 0, 0.3], [0, 0.3, 0.2]] })]
          .flatMap((spun) => [both(spun), qm.spin.moments(spun).arrow, qm.spin.moments(spun).spread.flat(), Object.values(qm.spin.squeezing(spun))]),
        qm.condensate.polylog(2, x), qm.condensate.polylog(3, x), qm.condensate.polylog(4, x), ...[2, 3, 4].map((order) => qm.fermi.integral(order, [-30, -1, 0, 0.2, 50])),
        ...[0, 0.07, 1.3].flatMap((t) => {
          const sea = qm.fermi.trap({ atoms: 2e4, axial: 0.3, radial: 1.2, m: 0.9, hbar: 1.1 });
          return [[sea.omega, sea.EF, sea.chemical(t), sea.energy(t), sea.occupation(3, t)], sea.edge(2), sea.cloud(t, 2), sea.occupation([1, 30, 60], t), sea.column(x, [0, 0.5], { t, flight: 2 })];
        }),
        ...[0, 0.003].flatMap((a) => {
          const t = qm.condensate.trap({ atoms: 2e4, axial: 0.3, radial: 1.2, a, m: 0.9, hbar: 1.1 });
          return [[t.omega, t.length, t.kTc, t.eta, t.chemical(0.4), t.fraction(0.6), t.fugacity(1.3)], t.scales(7), t.cloud(0.6, 2), t.core(0.6, 2),
            ...[0.6, 1.3].flatMap((share) => Object.values(t.column(x, [0, 0.5], { t: share, flight: 2 })))];
        }),
        qm.teleport.arrows([0.1, -0.5, 0.7], { quality: 0.8 }).flat(), qm.teleport.fix([0.1, -0.5, 0.7], 3), [qm.teleport.fidelity(0.4), qm.teleport.intact(0.8, 12), qm.teleport.intact()],
        both(qm.teleport.register(qm.spin.twisted({ n: 15, angle: 0.4 }), [3, 1, 2, 3])), qm.teleport.swap(0.9, 0.3).flat(),
      ];
    });
    a.forEach((v, i) => near(v, b[i], 1e-10, 1e-11));
  });

  test("qmkit.js and wasm agree on Bragg pulses", () => {
    const [a, b] = [js, rs].map(({ bragg }) => ["gaussian", "sine", "square", "sinc", "reburp"].flatMap((shape, i) => {
      const [order, tones] = [(i % 3) + 1, i % 2 ? [[0.7, 1.3, 0.4], [-0.3, -2, 1]] : undefined];
      const p = bragg.pulse({ order, rabi: 3 + 4 * (i % 3), width: 0.6, shape, zeros: 2.3, tones });
      const [all, part, path] = [p.amplitudes(0.1), p.amplitudes(-1.4, 0.1), p.trace([-9, 0, 0.2, 9], 0.3)];
      return [[p.start, p.end, p.area, p.envelope(0.1), p.drive(0.1).re, p.drive(0.1).im], p.envelope([-9, 0, 0.2]), p.drive([-9, 0, 0.2]).im, all.orders, all.re, all.im, part.orders, part.re, part.im, p.transfer([-0.4, 0, 2]),
        [p.transfer(0.2)], path.orders, path.rows.flatMap((row) => [...row]), [bragg.effectiveRabi({ order, rabi: p.rabi })], bragg.twoLevel({ order, rabi: p.rabi, time: 2, offset: [0, 0.1] })];
    }));
    a.forEach((v, i) => near(v, b[i], 1e-11, 1e-12));
  });

  test("qmkit.js and wasm agree on small systems", () => {
    const [a, b] = [js, rs].map((qm) => {
      let seed = 5;
      const random = () => (seed = (seed * 48271) % 2147483647) / 2147483647;
      const some = (n) => ({ re: Float64Array.from({ length: n }, () => random() - 0.5), im: Float64Array.from({ length: n }, () => random() - 0.5) });
      const M = some(49);
      const H = qm.matrix.sum([[1, M], [1, qm.matrix.dagger(M)]]);
      const [jumps, psi] = [[some(49), some(49)], some(7)];
      const { values, vectors } = qm.matrix.eigh(H);
      const run = qm.lindblad.trajectory({ H, jumps, psi, times: [0, 0.5, 2], random, hbar: 1.2 });
      const rho = qm.lindblad.steady({ H, jumps, hbar: 1.2 });
      const beam = qm.fock.beamSplitter(some(42), { sizes: [6, 7], theta: 1.1, phase: 0.3 });
      const atom = qm.cavity.jaynesCummings({ g: 0.6, delta: 0.5, hbar: 1.2 });
      return {
        numbers: [...values, ...run.clicks.flatMap(({ t, jump }) => [t, jump]), qm.density.purity(rho), qm.density.entropy(rho, { base: 3 }), beam.lost, ...atom.levels(4), ...atom.excited(psi, [0, 1, 7])],
        waves: [vectors, ...qm.matrix.evolve({ H, psi, t: [0.1, 3] }), ...qm.lindblad.evolve({ H, jumps, rho: some(49), times: [0.2, 1.5] }), rho, ...run.states, beam, ...qm.fock.modes([2, 3]), ...qm.fock.fermions(2),
          qm.density.reduce(some(24), { dims: [2, 3, 4], keep: [2, 0] }), qm.density.partialTrace(some(36), { dims: [2, 3], keep: 1 })],
      };
    });
    near(a.numbers, b.numbers, 1e-11, 1e-12);
    a.waves.forEach((wave, i) => nearC(wave, b.waves[i], 0, 1e-11));
  });

  test("qmkit.js and wasm agree on condensates, coupled levels and bosons on sites", () => {
    const [a, b] = [js, rs].map((qm) => {
      const r = rng(9);
      const out = [];
      for (const [n, g] of [[90, 30], [128, -3], [101, 0]]) {
        const grid = qm.Grid.periodic({ n, length: 14, center: 0.3 });
        const V = grid.x.map((x) => (x * x - 6) ** 2 / 20 + 0.1 * x);
        const c = qm.solve1d.condensate({ V, grid, g, m: 0.8, hbar: 1.2 });
        const psi = { re: Float64Array.from({ length: n }, r), im: Float64Array.from({ length: n }, r) };
        const mask = qm.evolve1d.absorbingMask({ grid, width: 2 });
        const moved = qm.evolve1d.splitStep({ grid, V, dt: 0.01, m: 0.8, hbar: 1.2, mask, g }).step(psi, 30);
        const both = qm.evolve1d.coupled({ grid, V: [[V, { re: 0.4, im: 0.3 }], [{ re: 0.4, im: -0.3 }, grid.x]], dt: 0.01, m: 0.8, hbar: 1.2, mask, g }).step([psi, { re: psi.im, im: psi.re }], 30);
        out.push([c.mu, c.energy, c.kinetic, c.potential, c.interaction], Array.from(c.psi, (v) => v / 1000), moved.re, moved.im, ...both.flatMap((w) => [w.re, w.im]));
      }
      const sums = [0, 1, 2].map(() => ({ re: [r(), 0.4, 0.2, 0.4, r(), 0, 0.2, 0, r()], im: [0, 0.1, 0, -0.1, 0, 0.5, 0, -0.5, 0] }));
      const H = (t) => qm.matrix.sum([[1, sums[0]], [Math.sin(t), sums[1]], [t / 3, sums[2]]]);
      const lines = qm.levels.follow({ H, values: [-3, -1, 0.5, 4] });
      out.push(...lines.values, ...lines.vectors.flatMap((u) => [u.re, u.im]));
      out.push(...qm.levels.evolve({ H, psi: { re: [1, 0, 0.5], im: [0, 1, 0] }, times: [-0.5, 0.2, 4], start: -1, hbar: 1.4 }).flatMap((p) => [p.re, p.im].map((v) => Array.from(v, (z) => z / 100))));
      for (const j of [0, 0.5, 3]) out.push(...Object.values(qm.spin.matrices(j)).flatMap((m) => [m.re, m.im]));
      for (const settings of [{ atoms: 3, sites: 4, J: 0.6, U: -1.1, ring: true, hbar: 1.3 }, { atoms: 6, sites: 3, U: 2.2 }, { atoms: 2, sites: 1 }]) {
        const chain = qm.hubbard.chain(settings);
        const { energy, psi } = chain.ground();
        const start = { re: Float64Array.from(psi, () => r()), im: Float64Array.from(psi, () => r()) };
        const [late, early] = chain.evolve(start, [2, -0.7]);
        const { re, im } = chain.coherence(late);
        out.push([energy], Array.from(psi, (v) => v / 100), late.re, late.im, early.re, early.im, chain.numbers(late), chain.variance(late), re, im, chain.momentum(late, [0, 0.4, 3]), ...chain.states);
      }
      return out;
    });
    assert.equal(a.length, b.length);
    a.forEach((v, i) => near(v, b[i], 1e-11, 1e-11));
  });

  test("Bragg pulses at the ends of what they take, in qmkit.js and wasm", () => {
    for (const { bragg } of [js, rs]) {
      const base = { order: 1, rabi: 1, width: 1, shape: "square" };
      // Light too weak to square, or to have a phase, and a time too short for a step.
      for (const [share, phase] of [[1e-320, Math.PI / 2], [3e-162, Math.PI / 4], [1e-323, 0.6]]) {
        const faint = bragg.pulse({ ...base, tones: [[share, 0, phase]] }).amplitudes(0);
        near([Math.hypot(...faint.re, ...faint.im)], [1], 1e-12);
      }
      const p = bragg.pulse(base);
      const brief = p.amplitudes(0, p.start + 1e-13);
      near([Math.hypot(...brief.re, ...brief.im)], [1], 1e-12);
      for (const tones of [[], null, [null], [[1, 0]], [[1, NaN, 0]]]) assert.throws(() => bragg.pulse({ ...base, tones }), RangeError);
      // Anything that can be gone through once will do, and it is copied.
      const own = [[0.5, 1, 0.2], [0.5, -1, 0]];
      const [once, twice] = [bragg.pulse({ ...base, tones: own.values() }), bragg.pulse({ ...base, tones: own })];
      own[0][0] = 9;
      near(once.amplitudes(0.1).re, twice.amplitudes(0.1).re, 0, 0);
      assert.equal(twice.tones[0][0], 0.5);
    }
  });

  test("qmkit.js and wasm agree in 2D", () => {
    const [a, b] = [js, rs].map((qm) => {
      const g = qm.Grid2D.periodic({ n: [64, 32], length: [20, 16], center: [0.3, -0.2] });
      const wall = g.gx.coverage(0.1, 1.2).map((v) => 5 * v);
      const V = g.product(wall, g.gy.coverage(-1, 0.7).map((v) => 1 - v));
      const psi0 = g.product(
        qm.packets.freeGaussian({ sigma0: 1.1, x0: -4, k0: 2.5 }).psi(g.x),
        qm.packets.freeGaussian({ sigma0: 1.4, k0: 0.5 }).psi(g.y),
      );
      const mask = qm.evolve2d.absorbingMask({ grid: g, width: [4, 3] });
      const lost = new Float64Array(g.size);
      const psi = qm.evolve2d.splitStep({ grid: g, V, dt: 0.02, mask }).step(psi0, 200, lost);
      const map = qm.superpose({ basis: qm.wells.infinite({ L: 1 }), coeffs: [1, 0, 0.4] }).psiMap([0.1, 0.5], [0, 0.3, 2]);
      return { V, mask, psi, lost, map, m: Object.values(g.moments(psi)) };
    });
    near(a.V, b.V, 1e-14, 0);
    near(a.mask, b.mask, 1e-14, 0);
    nearC(a.psi, b.psi, 0, 1e-12);
    near(a.lost, b.lost, 0, 1e-12);
    nearC(a.map, b.map, 0, 1e-12);
    near(a.m, b.m, 1e-11, 1e-12);
  });

  test("qmkit.js and wasm agree about a fluid", () => {
    const r = rng(5);
    const [n, L] = [[32, 64], [9, 14]];
    const noise = Array.from({ length: 4 }, () => Float64Array.from({ length: n[0] * n[1] }, () => r() - 0.5));
    const psi = { re: noise[0].map((v) => 1 + v), im: noise[1] };
    const [a, b] = [js, rs].map((qm) => {
      const grid = qm.Grid2D.periodic({ n, length: L, center: [0.3, -0.2] });
      const gas = qm.fluid.gas({ grid, g: 0.8, density: 1.1, m: 0.7, hbar: 1.2 });
      const mask = qm.evolve2d.absorbingMask({ grid, width: 2 });
      const [V, W] = [noise[2], noise[3]];
      const s = qm.evolve2d.splitStep({ grid, V, dt: 0.02, m: 0.7, hbar: 1.2, g: 0.8, mask, A: [V, W] });
      const watch = gas.loop({ rate: (k) => 0.2 / (1 + k), time: 0.1, most: 0.4, delay: 1 });
      const looks = noise.map((d) => watch.look(d));
      return {
        psi: s.step(psi, 20), next: s.potential(W).step(psi, 3), put: gas.imprint(psi, { vortices: [{ x: 1, y: -2, sign: -1 }, { x: -2, y: 0.5, sign: 1 }], side: 8 }), rest: gas.settle(psi, { V, time: 2 }),
        lists: [...Object.values(gas.spectra(psi, { inside: mask })), ...Object.values(gas.spectraAt(psi, [0.7, 3.1], { inside: mask })), ...Object.values(gas.flux(psi, [0.5, 2, 5], { V, loop: W })), ...looks, gas.vortices(psi).flatMap((v) => [v.x, v.y, v.sign]), [gas.energy(psi, { V })],
          gas.frequency([0, 1, 5]), gas.fastestFading([0, 1, 5], 0.2), Object.values(qm.fluid.flat({ a: 0.1, omega: 2 }))],
      };
    });
    for (const k of ["psi", "next", "put", "rest"]) nearC(a[k], b[k], 0, 1e-11);
    a.lists.forEach((v, i) => near(v, b.lists[i], 1e-9, 1e-10));
  });
}
