// The JavaScript suite: every oracle row and every property, once per JavaScript implementation.
//
//     node tests/js/test.mjs                 both: js/qmkit.js and the wasm build
//     QMKIT_JS=qmkit.js node tests/js/test.mjs
//
// A missing wasm build is skipped unless QMKIT_STRICT=1 (tools/check_all.sh sets it).

import { readFileSync, existsSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { test } from "node:test";
import assert from "node:assert/strict";

const root = join(dirname(fileURLToPath(import.meta.url)), "..", "..");
const wasmPath = join(root, "rust", "target", "wasm32-unknown-unknown", "release", "qmkit_wasm.wasm");

const impls = {
  "qmkit.js": async () => import(pathToFileURL(join(root, "js", "qmkit.js")).href),
  wasm: async () => {
    if (!existsSync(wasmPath)) return null;
    const { load } = await import(pathToFileURL(join(root, "rust", "qmkit-wasm", "js", "qmkit_wasm.js")).href);
    return load(readFileSync(wasmPath));
  },
};
const wanted = (process.env.QMKIT_JS ?? "qmkit.js,wasm").split(",");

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

function evaluate(qm, func, p) {
  const mh = {};
  if ("m" in p) mh.m = p.m;
  if ("hbar" in p) mh.hbar = p.hbar;
  if (func.startsWith("units.")) {
    const [, system, field] = func.split(".");
    return qm.units[system][field === "m_e" ? "mE" : field];
  }
  switch (func) {
    case "infinite.energy": return qm.wells.infinite({ L: p.L, ...mh }).energy(p.n);
    case "infinite.sigma_x": return qm.wells.infinite({ L: p.L }).sigmaX(p.n);
    case "infinite.sigma_p": return qm.wells.infinite({ L: p.L, ...mh }).sigmaP(p.n);
    case "infinite.x_matrix": return qm.wells.infinite({ L: p.L }).xMatrix(p.i, p.j);
    case "infinite.psi": return qm.wells.infinite({ L: p.L }).psi(p.n, p.x);
    case "infinite.uncertainty": {
      const w = qm.wells.infinite({ L: p.L });
      return w.sigmaX(p.n) * w.sigmaP(p.n);
    }
    case "harmonic.energy": return qm.wells.harmonic({ omega: p.omega, ...mh }).energy(p.n);
    case "harmonic.sigma_x": return qm.wells.harmonic({ omega: p.omega, ...mh }).sigmaX(p.n);
    case "harmonic.psi": return qm.wells.harmonic({ omega: p.omega, ...mh }).psi(p.n, p.x);
    case "harmonic.x_matrix": return qm.wells.harmonic({ omega: p.omega, ...mh }).xMatrix(p.i, p.j);
    case "superpose_harmonic.mean_x":
      return qm.superpose({ basis: qm.wells.harmonic({ omega: p.omega }), coeffs: p.coeffs }).meanX(p.t);
    case "finite.count": return qm.wells.finite({ V0: p.V0, a: p.a, ...mh }).count;
    case "finite.energy": return qm.wells.finite({ V0: p.V0, a: p.a, ...mh }).boundStates()[p.n - 1].E;
    case "finite.psi": return qm.wells.finite({ V0: p.V0, a: p.a, ...mh }).psi(p.n, p.x);
    case "barrier.T": return qm.scatter.barrier({ V0: p.V0, a: p.a }).T(p.E);
    case "barrier.T_wide": return qm.scatter.barrier({ V0: p.V0, a: p.a }).TWide(p.E);
    case "well.T": return qm.scatter.well({ V0: p.V0, a: p.a }).T(p.E);
    case "step.T": return qm.scatter.step({ V0: p.V0 }).T(p.E);
    case "piecewise.T": return qm.scatter.piecewise({ edges: p.edges, V: p.V }).solve(p.E).T;
    case "gaussian.sigma": return qm.packets.freeGaussian({ sigma0: p.sigma0, ...mh }).sigma(p.t);
    case "gaussian.psi_re":
    case "gaussian.psi_im": {
      const v = qm.packets.freeGaussian({ sigma0: p.sigma0, x0: p.x0, k0: p.k0, ...mh }).psi(p.x, p.t);
      return func.endsWith("re") ? v.re : v.im;
    }
    case "gaussian.phi_re":
    case "gaussian.phi_im": {
      const v = qm.packets.freeGaussian({ sigma0: p.sigma0, x0: p.x0, k0: p.k0 }).phi(p.k);
      return func.endsWith("re") ? v.re : v.im;
    }
    case "box.phi": return qm.fourier.box({ a: p.a }).phi(p.k);
    case "box.series_coeff": return qm.fourier.box({ a: p.a }).seriesCoeff(p.n, p.L);
    case "superpose.mean_energy": return qm.superpose({ basis: qm.wells.infinite({ L: p.L }), coeffs: p.coeffs }).meanEnergy;
    case "superpose.delta_energy": return qm.superpose({ basis: qm.wells.infinite({ L: p.L }), coeffs: p.coeffs }).deltaEnergy;
    case "superpose.mean_x": return qm.superpose({ basis: qm.wells.infinite({ L: p.L }), coeffs: p.coeffs }).meanX(p.t);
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

  test(`${name}: superposition, the course's 1/3 + 2/3 state`, () => {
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
}
