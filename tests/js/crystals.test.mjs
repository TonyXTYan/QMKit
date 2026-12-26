// js/crystals.js against numbers that tests/symbolic/spdc.py works out another way, against published ones, and against itself.
//
//     node tests/js/crystals.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import * as X from "../../js/crystals.js";

const kept = JSON.parse(readFileSync(new URL("../reference/crystals.json", import.meta.url), "utf8"));
const near = (a, b, by, words = "") => assert.ok(Math.abs(a - b) <= by, `${words} got ${a}, wanted ${b} to ${by}`);
const share = (a, b, by, words) => near(a / b, 1, by, words);
const DEGREE = Math.PI / 180;
const { turn } = X;

test("indices, waves in any direction, angles, periods and speeds of pulses are those from the formulas as printed and the determinant of the wave equation", () => {
  for (const [crystal, p, l, t, n] of kept.index) share(X.index(crystal, p, l, t), n, 1e-12, `${crystal} ${p}`);
  for (const [crystal, p, l, t, angle, x, y, kz] of kept.waves) {
    const type = { bbo: "I", kdp: "II", ktp: "II", mgln: "0" }[crystal];
    share(X.cut({ crystal, type, angle, temperature: t }).wave(p, turn(l))(x, y), kz, 1e-8, `${crystal} ${p}`);
  }
  for (const [crystal, type, pump, angle] of kept.angles) near(X.matchAngle({ crystal, type }, { pump }), angle, 1e-9, crystal);
  for (const [crystal, type, pump, temperature, period] of kept.periods) {
    share(X.matchPeriod({ crystal, type, temperature }, { pump }), period, 1e-10, crystal);
    near(X.matchTemperature({ crystal, type, period }, { pump }), temperature, 1e-6, crystal);
  }
  for (const [crystal, type, p, l, angle, temperature, n] of kept.groups) share(X.cut({ crystal, type, temperature, angle: angle ?? Math.PI / 2 }).groupIndex(p, l), n, 1e-7, crystal);
});

const kdp = () => X.cut({ crystal: "kdp", type: "II", angle: X.matchAngle({ crystal: "kdp", type: "II" }, { pump: 0.415 }) });
const poled = (crystal, type, pump, temperature = 25) => X.cut({ crystal, type, temperature, period: X.matchPeriod({ crystal, type, temperature }, { pump }) });

test("purities are those of a large singular value decomposition, both ways of working them out agree, and the weights add up", () => {
  for (const [name, pump, width, length, reach, pure] of kept.purities) {
    const it = name === "kdp" ? kdp() : poled("ktp", "II", pump);
    const options = { pump, width, length };
    near(X.purity(it, { ...options, reach }), pure, 5e-4, name);
    const seen = X.joint(it, options);
    const { purity, weights, modes } = X.schmidt(seen);
    near(purity, X.purity(it, { ...options, reach: seen.reach }), 3e-4, name);
    near(weights.reduce((s, v) => s + v), 1, 1e-9);
    near(weights.reduce((s, v) => s + v * v, 0), purity, 1e-9);
    near(modes * purity, 1, 1e-12);
  }
  // Without a limit it is what wider and wider windows come to: short by the pairs outside, which fall as 1/reach
  const wider = (reach) => X.purity(kdp(), { pump: 0.415, width: 0.004, length: 5000, reach });
  near(X.purity(kdp(), { pump: 0.415, width: 0.004, length: 5000 }), 2 * wider(0.5) - wider(0.25), 4e-3);
  // Two Gaussians, whose purity is 2pq/(p² + q²)
  const n = 80;
  for (const [p, q] of [[1, 1], [1, 3], [0.7, 2]]) {
    const f = new Float64Array(n * n);
    for (let a = 0; a < n; a++) for (let b = 0; b < n; b++) {
      const [s, i] = [(a + 0.5 - n / 2) * 0.22, (b + 0.5 - n / 2) * 0.22];
      f[a * n + b] = Math.exp(-((s + i) ** 2) / (4 * p * p) - (s - i) ** 2 / (4 * q * q));
    }
    const all = Math.hypot(...f);
    near(X.schmidt({ n, f: f.map((v) => v / all) }).purity, (2 * p * q) / (p * p + q * q), 1e-4);
  }
  assert.equal(X.purity(kdp(), { pump: 0.415, width: 1e-9, length: 5000 }), null);
});

test("what an exchange of the colours leaves: 1 with half the crystal's delay made good, falling off as a triangle, and less for a pulsed laser", () => {
  const it = poled("ktp", "II", 0.405);
  for (const [width, delay, v] of kept.overlaps) near(X.exchange(it, { pump: 0.405, width, length: 1e4 })(delay).re, v, 8e-3, `${width} ${delay}`);
  const same = X.exchange(it, { pump: 0.405, width: 1e-9, length: 1e4 }, { sums: 1 });
  const D = ((it.groupIndex("z", 0.81) - it.groupIndex("y", 0.81)) * 1e4) / X.LIGHT;
  near(same.apart, D / 2, 0.01);
  near(same(same.apart).re, 1, 5e-3);
  for (const s of [0, 0.25, 0.4, 0.8, 1]) near(same(s * D).re, 1 - Math.abs(1 - 2 * s), 0.01, `at ${s} of the delay`);
  // Two photons of one polarisation are always alike
  near(X.exchange(poled("ktp", "0", 0.405, 30), { pump: 0.405, width: 1e-9, length: 1e4 }, { sums: 1 })(0).re, 1, 1e-9);
});

test("rates: the published formula for a whole Δk, and doubling: the coupled equations by another method, tanh² and sin²x/x²", () => {
  for (const [crystal, type, pump, temperature, period, length, waist, mode, v] of kept.rates) {
    share(X.rate(X.cut({ crystal, type, temperature, period }), { pump, length, power: 1e-3, waist, mode }), v, 2e-2, crystal);
  }
  assert.equal(X.rate(kdp(), { pump: 0.415, length: 5000, power: 1, waist: 100 }), null);
  const pump = 0.775;
  const it = X.cut({ crystal: "mgln", type: "0", period: X.matchPeriod({ crystal: "mgln", type: "0" }, { pump }) });
  const [length, fundamental] = [1e4, 1.55];
  // What the intensity has to be for a strength of 1, from the share at a tiny one, which goes with the strength's square
  const unit = 1e-6 / X.double(it, { fundamental, length, intensity: 1 }) * 1e6;
  for (const g of [0.3, 1, 2.2]) near(X.double(it, { fundamental, length, intensity: unit * g * g }), Math.tanh(g) ** 2, 2e-6);
  for (const [off, strength, v] of kept.doubles) {
    // A period that leaves this mismatch over the length
    const shifted = X.cut({ crystal: "mgln", type: "0", period: (2 * Math.PI) / (it.grating - off / length) });
    near(X.double(shifted, { fundamental, length, intensity: unit * strength ** 2 }), v, 2e-5, `${off} ${strength}`);
    near(X.double(shifted, { fundamental, length, intensity: unit * 1e-6 }) * 1e6, X.matching(off / 2) ** 2, 1e-5);
  }
  assert.throws(() => X.double(kdp(), { fundamental: 0.83, length: 1000, intensity: 1 }));
  assert.throws(() => X.double(X.cut({ crystal: "bbo", type: "I", angle: 0.5 }), { fundamental: 0.81, length: 1000, intensity: 1 }), /say how strongly/);
});

test("against experiments", () => {
  // Schneeloch and others, J. Opt. 21, 043501: niobate poled with 19.5 µm made pairs of twice 782.09 nm at 107.2 °C, 95.63(2.71) million a second and milliwatt
  const niobate = { crystal: "mgln", type: "0" };
  near(X.matchPeriod({ ...niobate, temperature: 107.2 }, { pump: 0.78209 }), 19.5, 0.05);
  share(X.rate(poled("mgln", "0", 0.78209, 107.2), { pump: 0.78209, length: 4e4, power: 1e-3, waist: 105.2, mode: 110.2 }), 95.63e6, 0.1);
  // arXiv:1512.07698: KTP poled with 10 µm, 406.2 nm: equal colours straight ahead at 82 to 94 °C, and the authors' own formula says 99. Formulas differ by as much as this
  near(X.matchTemperature({ crystal: "ktp", type: "II", period: 10 }, { pump: 0.4062 }), 99, 15);
  // Mosley and others, PRL 100, 133601: 5 mm of KDP, pulses at 415 nm 4 nm wide. They worked out 0.98 for their focused beams, which
  // smear out the faint pairs to the sides, and measured above 0.95. For wide beams and every colour let in it is less, and as high within 20 nm of the middle
  near(X.purity(kdp(), { pump: 0.415, width: 0.004, length: 5000 }), 0.92, 0.005);
  near(X.purity(kdp(), { pump: 0.415, width: 0.004, length: 5000, reach: turn(0.81) - turn(0.83) }), 0.95, 0.01);
  near(kdp().groupIndex("e", 0.415), kdp().groupIndex("o", 0.83), 1e-3); // which is why
  // BBO of type I cut at 29.3° for 405 nm is sold and used for rings of 3° (arXiv:1001.4182)
  near(X.ring(X.cut({ crystal: "bbo", type: "I", angle: 29.3 * DEGREE }), { pump: 0.405 })[0] / DEGREE, 3, 0.15);
});

test("a ring is where the light comes out: energy, sideways momentum and Snell's law", () => {
  const it = X.cut({ crystal: "bbo", type: "II", angle: 50.5 * DEGREE });
  const [pump, signal] = [0.351, 0.68];
  const [p, s] = [turn(pump), turn(signal)];
  for (const side of [0, 1, 2.5, Math.PI]) {
    const [angle] = X.ring(it, { pump, signal, side });
    const q = X.sideways(angle, s);
    near(X.outside(q, s), angle, 1e-12);
    near(it.mismatch(p, s, [q * Math.cos(side), q * Math.sin(side)]), 0, 1e-9);
    // The partner is found where its own ring is, on the other side
    const other = X.outside(q, p - s);
    near(it.mismatch(p, s, [q * Math.cos(side), q * Math.sin(side)]), it.wave("e", p)(0, 0) - it.wave("e", s)(q * Math.cos(side), q * Math.sin(side))
      - it.wave("o", p - s)(-X.sideways(other, p - s) * Math.cos(side), -X.sideways(other, p - s) * Math.sin(side)), 1e-9);
  }
  const all = X.colours(X.cut({ crystal: "ktp", type: "0", period: 3.5, temperature: 60 }), { pump: 0.405 });
  near(1 / all[0] + 1 / all[1], 1 / 0.405, 1e-9);
  // Walk-off by differences of kz, and by the formula
  const bbo = X.cut({ crystal: "bbo", type: "I", angle: 0.5 });
  const [n, o, e] = [bbo.index("e", 0.405), X.index("bbo", "o", 0.405), X.index("bbo", "e", 0.405)];
  near(Math.tan(bbo.walkOff("e", 0.405)), n * n * (1 / (o * o) - 1 / (e * e)) * Math.sin(0.5) * Math.cos(0.5), 1e-6);
  near(bbo.walkOff("o", 0.405), 0, 1e-12);
});

test("areas under sin²x/x², with and without blur", () => {
  const f = (x) => X.matching(x) ** 2;
  const sum = (a, b, n = 4000) => Array.from({ length: n }, (_, i) => f(a + ((b - a) * (i + 0.5)) / n)).reduce((s, v) => s + v) * ((b - a) / n);
  for (const x of [0.4, 3, -11, 38]) near(X.matchingArea(x), sum(0, x, 40000), 1e-7);
  near(X.matchingArea(1e6), Math.PI / 2, 1e-6);
  for (const [x, blur] of [[1, 2], [-5, 0.5], [39, 4]]) {
    const mean = Array.from({ length: 400 }, (_, i) => X.matchingArea(x - blur + (2 * blur * (i + 0.5)) / 400)).reduce((s, v) => s + v) / 400;
    near(X.matchingArea(x, blur), mean, 3e-5);
  }
  const g = (x) => X.matching(x, "gauss") ** 2;
  const under = (a, b, n = 4000) => Array.from({ length: n }, (_, i) => g(a + ((b - a) * (i + 0.5)) / n)).reduce((s, v) => s + v) * ((b - a) / n);
  for (const x of [0.4, -2, 7]) near(X.matchingArea(x, 0, "gauss"), under(0, x), 1e-6);
  near(X.matchingArea(500, 0, "gauss"), Math.sqrt(3 * Math.PI) / 2, 1e-9);
  near(X.matchingArea(41, 3, "gauss"), Math.sqrt(3 * Math.PI) / 2, 1e-9);
  near(X.meanMatching(-1, 2, "gauss"), under(-1, 2) / 3, 1e-6);
  near(X.meanMatching(1, 4), sum(1, 4) / 3, 1e-6);
  near(X.meanMatching(2, 2.01), f(2.005), 1e-9);
  near(X.matching(1.3, "gauss"), Math.exp((-1.3 * 1.3) / 6), 1e-15);
});

test("what it refuses", () => {
  assert.throws(() => X.cut({ crystal: "glass", type: "I" }), /not one of/);
  assert.throws(() => X.cut({ crystal: "ktp", type: "I" }), /types/);
  assert.throws(() => X.cut({ crystal: "ktp", type: "0", period: 0 }), /above 0/);
  assert.throws(() => X.index("bbo", "z", 0.5), /polarisations/);
  assert.equal(X.matchTemperature({ crystal: "bbo", type: "I" }, { pump: 0.405 }), null);
  assert.equal(X.matchAngle({ crystal: "kdp", type: "II" }, { pump: 0.24 }), null);
});

test("recorded model domain is provenance metadata, not calibration or uncertainty", () => {
  for (const [name, record] of Object.entries(X.crystals)) {
    const domain = (wavelengths, temperature) => X.modelDomain(name, { wavelengths, temperature });
    const within = domain([record.from, record.to], 25);
    assert.equal(within.wavelength, "within", name);
    assert.deepEqual(within.wavelengthRange, [record.from, record.to]);
    assert.equal(within.source, record.source);
    assert.equal(within.temperatureFit, "unknown");
    assert.equal(within.uncertainty, null);
    assert.equal(domain([record.from - 1e-6]).wavelength, "outside");
    assert.equal(domain([record.to + 1e-6]).wavelength, "outside");
    assert.equal(domain([record.from, NaN]).wavelength, "unavailable");
    assert.equal(domain([Infinity]).wavelength, "unavailable");
    assert.equal(domain([0]).wavelength, "unavailable");
    assert.equal(domain([]).wavelength, "unknown");
    assert.equal(domain([], Infinity).temperature, "unavailable");
    if (record.coldest === undefined) {
      assert.equal(within.temperature, "unknown");
      assert.equal(within.temperatureRange, null);
    } else {
      assert.deepEqual(within.temperatureRange, [record.coldest, record.hottest]);
      assert.equal(domain([], record.coldest).temperature, "within-lab");
      assert.equal(domain([], record.hottest).temperature, "within-lab");
      assert.equal(domain([], record.hottest + 1).temperature, "outside-lab");
      assert.equal(domain([], record.coldest - 1).temperature, "outside-lab");
    }
  }
});
