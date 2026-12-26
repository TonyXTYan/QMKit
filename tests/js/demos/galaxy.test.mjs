// The galaxy of the universe lab: demos/parts/galaxy.js, -data, -run and -view. The formulas are held against others in lean/bridge and tests/symbolic/galaxy.py; here it is
// what the module makes of them: halos that rest, fits to the measured speeds, stars that go at those speeds, and the picture.
import { test } from "node:test";
import assert from "node:assert/strict";
import * as P from "../../../demos/parts/galaxy.js";
import { GALAXIES } from "../../../demos/parts/galaxy-data.js";
import { Spinning, TURN, curves, orbitAt } from "../../../demos/parts/galaxy-run.js";
import { distanceAt, drawGalaxy, far, figures, gist, placed, scientific } from "../../../demos/parts/galaxy-view.js";
import { DARK, GRAVITY, MILGROM } from "../../../demos/parts/universe-dark.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { Recorder } from "../../../demos/kit/draw.js";
import { themes } from "../../../demos/kit/style.js";
import demo from "../../../demos/universe.js";
import { run } from "../../../demos/index.js";

const near = (got, want, within, what) => assert.ok(Math.abs(got - want) <= within, `${what ?? ""} ${got} is not ${want}`);
const names = Object.keys(GALAXIES);
const radiiOf = (galaxy) => GALAXIES[galaxy].rows.map(([r]) => r);
const pace = 977.792; // million years that 1 km/s takes for 1 kpc

test("the table is whole, and what shines adds up to the published numbers", () => {
  assert.deepEqual(names.map((n) => GALAXIES[n].rows.length), [12, 34, 73, 43, 50]);
  for (const n of names) {
    const { rows } = GALAXIES[n];
    for (const [i, row] of rows.entries()) { assert.equal(row.length, 7); assert.ok(row.every(Number.isFinite) && row[1] > 0 && row[2] > 0 && row[6] >= 0 && (!i || row[0] > rows[i - 1][0]), `${n} ${i}`); }
  }
  const [r, , , gas, disc] = GALAXIES.ngc3198.rows.at(-1);
  near(P.shining("ngc3198", P.USUAL)(r), gas * gas + 0.5 * disc * disc, 1e-9);
  near(P.shining("ngc3198", P.USUAL)(2 * r), (gas * gas + 0.5 * disc * disc) / 2, 1e-9, "no more mass further out");
});
test("the units are right: the earth goes round the sun at 29.8 km/s, and MOND's acceleration is the lab's", () => {
  near(Math.sqrt(P.G / 4.84813681e-9), 29.785, 0.005);
  assert.equal(P.A0, MILGROM);
  assert.deepEqual([Object.keys(P.DARK).join(), Object.keys(P.GRAVITY).join()], [Object.keys(DARK).join(), Object.keys(GRAVITY).join()], "the names of the lab");
});
/** The mass that a density adds up to between two distances. */
const added = (density, a, b, n = 4000) => { let sum = 0; const q = (b / a) ** (1 / n); for (let k = 0; k < n; k++) { const r = a * q ** (k + 0.5); sum += 4 * Math.PI * r ** 3 * density(r) * Math.log(q); } return sum; };
test("every halo has the mass that its density adds up to, and 200 times the critical density inside its edge", () => {
  for (const [dark, more] of [["triplet"], ["axion", { light: 1e-22 }], ["axion", { light: 3e-23 }], ["hidden"], ["hidden", { scatter: 0.3 }]]) for (const M of [1e10, 1e12]) {
    const h = P.haloOf({ ...P.USUAL, dark, ...more }, M, () => 0);
    for (const r of [0.3, 3, 30]) near(added(h.density, 1e-4, r) / h.mass(r), 1, 3e-3, `${dark} ${M} ${r}`);
  }
  const h = P.cold(1e12);
  near(h.mass(h.edge) / 1e12, 1, 1e-9);
  near(1e12 / ((4 / 3) * Math.PI * h.edge ** 3) / ((3 * 0.0674 ** 2) / (8 * Math.PI * P.G)), 200, 0.01);
  near(h.edge / h.scale, 10 ** 0.905 * (0.671) ** -0.101, 0.01, "c as Dutton and Macciò have it");
});
test("a wave's core follows the simulations of Schive and others", () => {
  // r_c = 1.6 kpc (m/10⁻²²)⁻¹ (M/10⁹)^(−1/3), with their factor for the halo's density today, and its density there is a half of the middle's.
  const h = P.haloOf({ ...P.USUAL, dark: "axion", light: 1e-22 }, 1e11, () => 0);
  near(h.wide, 1.6 * 100 ** (-1 / 3), 0.08);
  near(h.density(h.wide) / h.density(1e-6), 0.5, 0.01);
  const [one, two] = [1e-22, 2e-22].map((light) => P.haloOf({ ...P.USUAL, dark: "axion", light }, 1e11, () => 0).wide);
  near(one / two, 2, 1e-9);
});
test("a wave's halo weighs what it says, and its density goes on where the core ends, or the lab says that there is none", () => {
  let none = 0;
  for (const L of [-22.5, -22, -21, -20, -10, -5.2, -3]) for (let x = 7; x <= 13; x += 0.5) for (const spread of [-0.3, 0, 0.3]) {
    const h = P.fuzzy(10 ** x, 10 ** L, spread);
    const about = `10^${L} eV, 10^${x} suns, ${spread}`;
    if (h.missed) { none++; assert.ok(L < -20.5 && x < 9.6, about); continue; }
    near(h.mass(h.edge) / 10 ** x, 1, 1e-6, about);
    near(h.density(h.end * (1 - 1e-7)) / h.density(h.end * (1 + 1e-7)), 1, 1e-4, about);
    near(h.mass(h.end * (1 - 1e-9)) / h.mass(h.end * (1 + 1e-9)), 1, 1e-6, about);
    assert.ok(h.wide / ((1.6 / 10 ** (L + 22)) * 10 ** ((9 - x) / 3)) > 0.5, `${about}: within the scatter of simulations`);
  }
  assert.ok(none > 3);
  assert.match(gist({ ...curves({ dark: "axion", light: 1e-22, halo: 1e7 }), given: { ...P.USUAL, dark: "axion", light: 1e-22 }, gone: false }), /no answer/);
});
test("a halo that scatters rests inside, meets the outer one without a step, and each particle there was hit once", () => {
  const shines = P.shining("ngc3198", P.USUAL);
  const bright = (r) => Math.max((r * shines(r)) / P.G, 0);
  for (const [M, stars] of [[5e11, bright], [1e10, () => 0]]) {
    const p = { ...P.USUAL, dark: "hidden" };
    const h = P.haloOf(p, M, stars);
    assert.ok(h.missed < 1e-7);
    const outer = P.cold(M);
    near(h.mass(h.soft * 0.999999) / outer.mass(h.soft), 1, 1e-4);
    near(h.density(h.soft * 0.999999) / outer.density(h.soft), 1, 1e-4);
    for (const part of [0.15, 0.4, 0.8]) { // (σ²/ρ) dρ/dr = −G(M + M_b)/r²
      const r = part * h.soft, d = 0.02 * r;
      const slope = ((h.warm ** 2) * Math.log(h.density(r + d) / h.density(r - d))) / (2 * d);
      near(slope / ((-P.G * (h.mass(r) + stars(r))) / r ** 2), 1, 0.03, `${M} at ${part}`);
    }
    // ρ σ/m ⟨v⟩ t = 1, in SI: solar masses, kpc, cm²/g, km/s and 10⁹ years.
    const often = ((outer.density(h.soft) * 1.98841e30) / 3.0856776e19 ** 3) * (p.scatter * 0.1) * ((4 / Math.sqrt(Math.PI)) * h.warm * 1e3) * (p.age * 3.15576e16);
    near(often, 1, 1e-3);
  }
  const still = P.haloOf({ ...P.USUAL, dark: "hidden", scatter: 0.002 }, 5e11, bright);
  const cold = P.cold(5e11);
  for (const r of [1, 5, 40]) near(still.mass(r) / cold.mass(r), 1, 0.05, "hardly any scattering, and it is the usual halo");
});
test("the fits: what shines alone is far off everywhere, one mass of a halo mends it, and MOND does with none", () => {
  // Off by this many km/s: worked out once by these formulas with SciPy's own integrals and minimiser as well.
  const want = { ddo154: [24, 4.8, 4.4], ic2574: [24, 13.1, 13.5], ngc2403: [51, 4.0, 6.4], ngc3198: [56, 8.2, 10.9], ngc2841: [131, 39.8, 55.5] };
  for (const n of names) {
    const [bare, halo, mond] = [{}, { dark: "triplet" }, { gravity: "mond" }].map((o) => curves({ galaxy: n, ...o }));
    near(bare.off, want[n][0], 0.6, n);
    near(halo.off, want[n][1], 0.1, n);
    near(mond.off, want[n][2], 0.1, n);
    assert.equal(mond.halo, null);
    const chi = (M) => P.misfit({ ...P.USUAL, galaxy: n, dark: "triplet" }, M).chi;
    assert.ok(chi(halo.halo) <= Math.min(chi(halo.halo * 1.02), chi(halo.halo / 1.02)), `${n}: the best mass`);
  }
});
test("scattering finds a halo for every galaxy, also where stars pull so hard that the two sides only nearly meet", () => {
  for (const galaxy of names) for (const scatter of [0.1, 1, 3, 10]) {
    const c = curves({ galaxy, dark: "hidden", scatter });
    assert.ok(!c.none && c.missed <= P.NEAR && Number.isFinite(c.off), `${galaxy} ${scatter}: ${c.missed}`);
  }
  near(curves({ galaxy: "ngc2841", dark: "hidden" }).off, 7, 0.3);
  assert.ok(curves({ galaxy: "ngc2841", dark: "hidden", scatter: 10, halo: 1e12 }).none, "and says where there is none");
});
test("all heavy and slow dark matter gives one curve, and only very light axions and scattering differ", () => {
  const base = curves({ dark: "triplet" }).theory;
  for (const o of [{ dark: "doublet" }, { dark: "sterile" }, { dark: "portal" }, { dark: "axion" }]) for (const [k, v] of curves(o).theory.entries()) near(v, base[k], 1e-6 * base[k], o.dark);
  const change = (o) => Math.max(...curves(o).theory.map((v, k) => Math.abs(v - base[k])));
  assert.ok(change({ dark: "axion", light: 1e-22 }) > 15 && change({ dark: "hidden" }) > 5);
  // Where the lab says that a galaxy can't tell, no speed at a measured place moves by more than 3 km/s.
  const thin = 1.239841984e-6 / (P.THIN * 3.0857e19 * (149 / 299792.458));
  for (const galaxy of names) {
    const M = P.fitted({ galaxy, dark: "triplet" });
    const [heavy, light] = ["triplet", "axion"].map((dark) => P.speeds({ ...P.USUAL, galaxy, dark, light: thin }, radiiOf(galaxy), M));
    light.forEach((v, k) => near(v, heavy[k], 3, galaxy));
  }
});
test("other gravities keep within what is proved about them", () => {
  for (const galaxy of names) for (const dark of ["none", "triplet"]) {
    const R = radiiOf(galaxy);
    const p = { ...P.USUAL, galaxy, dark };
    const M = dark === "none" ? null : 3e11;
    const newton = P.speeds(p, R, M);
    const all = (o) => P.speeds({ ...p, ...o }, R, M);
    for (const range of [10, 100, 3000]) all({ gravity: "massive", range }).forEach((v, k) => assert.ok(v <= newton[k] * 1.003, `${galaxy} ${dark} ${range}`)); // 0.3% for shells of a finite width
    for (const [extra, screen] of [[1 / 3, 0], [1, 5]]) all({ gravity: "scalar", extra, screen }).forEach((v, k) => assert.ok(v >= newton[k] - 1e-9 && v <= newton[k] * Math.sqrt(1 + extra) + 1e-9));
    all({ gravity: "extra" }).forEach((v, k) => near(v, newton[k], 1e-9));
    all({ gravity: "mond" }).forEach((v, k) => { const floor = (R[k] * 1e3 * Math.sqrt((newton[k] ** 2 / R[k]) * (P.A0 * 3.0857e16 / 1e3))) / 1e3; assert.ok(v >= newton[k] - 1e-9 && v * v >= floor * 0.999 && v * v <= newton[k] ** 2 + floor * 1.001); });
    all({ gravity: "none" }).forEach((v) => assert.equal(v, 0));
  }
  // All of the disc counts for a graviton with a mass, also what lies beyond the orbit: against shells added up here, with every point of the table inside.
  const [[v], shines] = [P.speeds({ ...P.USUAL, gravity: "massive", range: 10 }, [3], null), P.shining("ngc3198", P.USUAL)];
  let sum = 0;
  const M = (r) => (r * shines(r)) / P.G;
  for (let k = 0; k < 20000; k++) {
    const [a, b] = [(44.08 * k) / 20000, (44.08 * (k + 1)) / 20000], s = (a + b) / 20, x = 0.3;
    sum += (M(b) - M(a)) * (s < x ? ((1 + x) * Math.exp(-x) * Math.sinh(s)) / s : (-(x * Math.cosh(x) - Math.sinh(x)) * Math.exp(-s)) / s);
  }
  near(v, Math.sqrt((P.G * sum) / 3), 0.15);
  assert.ok(v < 61);
  // A hidden scalar never makes gravity weaker, though the mass that a disc's pull stands for falls here: 25 kpc in a galaxy with hardly any stars.
  const faint = { ...P.USUAL, galaxy: "ngc2841", stars: 0.1, bulge: 0.14 };
  for (const screen of [5, 24.5, 40]) P.speeds({ ...faint, gravity: "scalar", extra: 1, screen }, radiiOf("ngc2841"), null).forEach((w, k) => assert.ok(w >= P.speeds(faint, radiiOf("ngc2841"), null)[k] - 1e-9));
  const long = P.speeds({ ...P.USUAL, gravity: "massive", range: 1e6 }, radiiOf("ngc3198"), null);
  P.speeds(P.USUAL, radiiOf("ngc3198"), null).forEach((v, k) => near(long[k], v, 0.3, "a far reach is Newton's gravity"));
});

// --- the stars that turn -------------------------------------------------------------------------------------------------------------------------------------------
const spin = (o = {}, seed = 1) => new Spinning(o, randomFrom(seed));
test("the stars go as fast as the curves say, on circles, and the outermost point goes round once in the time that the lab says", () => {
  const s = spin({ dark: "triplet" });
  const [a, h] = [s.frame(), 1e-3];
  s.advance(h);
  const b = s.frame();
  for (const which of ["seen", "made"]) for (const k of [5, 200, 700, 880 - 1]) {
    const [p, q] = [a.stars[k][which], b.stars[k][which]];
    const r = Math.hypot(p[0], p[1]);
    near(Math.hypot(q[0], q[1]), r, 1e-9);
    const v = (Math.hypot(q[0] - p[0], q[1] - p[1]) / (h * a.pace)) * pace;
    const list = which === "seen" ? a.seen : a.theory;
    const at = a.radii.findIndex((x) => x >= r);
    assert.ok(v > Math.min(list[at - 1] ?? 0, list[at]) - 1 && v < Math.max(list[at - 1] ?? 0, list[at]) + 1, `${which} ${k}: ${v}`);
  }
  near((a.pace * TURN * a.outer[0]) / pace, 2 * Math.PI * a.edge, 1e-6);
});
test("the picture is the same however time was cut, stars go on where they are when a setting changes, and the line comes back", () => {
  const [one, many] = [spin(), spin()];
  one.advance(7.5);
  for (let k = 0; k < 75; k++) many.advance(0.1);
  one.frame().stars.forEach((s, k) => s.made.forEach((v, i) => near(v, many.frame().stars[k].made[i], 1e-8)));
  const before = one.frame().stars.map((s) => s.made.slice(0, 2));
  one.set({ gravity: "mond" });
  one.frame().stars.forEach((s, k) => s.made.slice(0, 2).forEach((v, i) => near(v, before[k][i], 1e-8)));
  assert.equal(one.frame().since, 0);
  for (const m of one.frame().marks) near(m.made.at(-1)[0], 0, 1e-9);
  one.advance(TURN + 0.01);
  assert.ok(one.frame().since < 2 * one.pace * 0.01, "in line again after a turn");
  one.advance(3);
  one.line();
  assert.equal(one.frame().since, 0);
});
test("the search for a halo keeps to its limits", () => {
  for (const galaxy of names) for (const o of [{ gravity: "mond" }, { stars: 1, bulge: 1.4 }]) { const M = P.fitted({ galaxy, dark: "triplet", ...o }); assert.ok(M >= 1e7 * (1 - 1e-9) && M <= 1e13 * (1 + 1e-9), `${galaxy} ${M}`); }
});
test("switching gravity off lets each star go from where it is", () => {
  const s = spin();
  s.advance(2);
  const places = () => s.frame().stars.map((it) => it.made.slice(0, 2));
  const [before, step] = [places(), 1e-5];
  s.advance(step);
  const speeds = places().map(([x, y], k) => [(x - before[k][0]) / step, (y - before[k][1]) / step]);
  s.advance(-step);
  s.set({ gravity: "none" });
  places().forEach((it, k) => it.forEach((v, i) => near(v, before[k][i], 1e-8)));
  s.set({ gravity: "none", stars: 1 }); // another choice of settings on the way changes nothing
  s.advance(step);
  places().forEach(([x, y], k) => { near((x - before[k][0]) / step, speeds[k][0], 2e-3); near((y - before[k][1]) / step, speeds[k][1], 2e-3); });
});
test("without gravity each star leaves straight on with the speed that it had", () => {
  const s = spin({ gravity: "none" });
  const at = [0, 1, 2].map(() => { const f = s.frame(); s.advance(1); return f.marks.map((m) => m.made.at(-1)); });
  for (let k = 0; k < 9; k++) {
    near(at[1][k][0] - at[0][k][0], at[2][k][0] - at[1][k][0], 1e-9);
    near(at[2][k][1], at[0][k][1], 1e-9);
  }
  near(((at[0][8][0] - at[1][8][0]) / s.pace) * pace, 149, 1e-6);
});
test("dots stand where the light of the disc is, and those for gas evenly", () => {
  const s = spin({}, 5);
  const { rows } = GALAXIES.ngc3198;
  const light = (to) => { let sum = 0; for (let k = 0; k < 2000; k++) { const r = (to * (k + 0.5)) / 2000; const i = rows.findIndex(([R]) => R >= r); const v = i <= 0 ? rows[0][6] : rows[i - 1][6] + ((rows[i][6] - rows[i - 1][6]) * (r - rows[i - 1][0])) / (rows[i][0] - rows[i - 1][0]); sum += v * r * (to / 2000); } return sum; };
  const share = (gas, r) => { const all = s.stars.filter((it) => it.gas === gas); return all.filter((it) => it.r <= r).length / all.length; };
  const edge = rows.at(-1)[0];
  for (const r of [3, 8]) near(share(false, r), light(r) / light(edge), 0.06);
  near(share(true, edge / 2), 0.25, 0.09);
});

// --- the picture and the words --------------------------------------------------------------------------------------------------------------------------------------
const choices = [];
for (const dark of Object.keys(DARK)) for (const gravity of Object.keys(GRAVITY)) choices.push({ dark, gravity });
test("every choice draws in both styles and at every size, in greys, and says something true about itself", () => {
  const sizes = [[1100, 640], [360, 520], [1100, 360], [300, 200]];
  for (const [n, o] of choices.entries()) {
    const it = run("universe", { show: "galaxy", galaxy: names[n % names.length], ...o }, { seed: 2 });
    it.seek(3.3);
    const theme = Object.values(themes)[n % 2];
    const [w, h] = sizes[n % sizes.length];
    const c = new Recorder("x-");
    demo.pictures.stage.still(c, { frame: it.frame, params: it.params, t: 3.3, w, h, theme, keep: { at: 9 }, still: true, room: 0, head: 0, ratio: 1 });
    const svg = c.svg(w, h, { title: "x", paper: theme.paper });
    assert.doesNotMatch(svg, /NaN|undefined|Infinity/u);
    const { story, rows, figure, bar } = demo.tell(it.frame, it.params);
    for (const text of [story, ...rows.flat(), ...figure]) assert.doesNotMatch(String(text), /NaN|undefined|Infinity|null|—/u, JSON.stringify(o));
    assert.ok(story.length > 60 && story.length < 700, `${story.length}: ${story}`);
    assert.ok(bar.value >= 0 && bar.value <= 1);
    if (o.dark === "none" && o.gravity === "einstein") assert.match(story, /matter that we don't see/);
    if (o.gravity === "none") assert.match(story, /straight on/);
    if (!["none", "axion", "hidden"].includes(o.dark) && o.gravity === "einstein") assert.match(story, /can't tell this from any other/);
  }
});
test("what is ruled out is said to be, by where the sliders stand", () => {
  const says = (o) => gist({ ...curves(o), given: { ...P.USUAL, ...o }, gone: false });
  assert.match(says({ dark: "axion", light: 1e-22 }), /ruled out for all of dark matter/);
  assert.match(says({ dark: "axion", light: 1e-20 }), /ruled out for all of dark matter/);
  assert.match(says({ dark: "axion", light: 1e-19 }), /speak against/);
  assert.doesNotMatch(says({ dark: "axion" }), /ruled out|against/);
  assert.match(says({ gravity: "massive", range: 100 }), /ruled out/);
  assert.doesNotMatch(says({ gravity: "massive", range: 2000 }), /ruled out/);
  assert.match(says({ dark: "hidden" }), /must scatter less/);
  assert.match(says({ dark: "hidden", scatter: 0.1 }), /allow this much/);
  assert.match(says({ galaxy: "ngc2841", dark: "hidden", scatter: 10, halo: 1e12 }), /no answer/);
  assert.ok(figures({ ...curves({ galaxy: "ic2574", dark: "hidden", scatter: 10 }), given: P.USUAL, pace: 1 }).some(([, v]) => /end of the search/.test(v)));
});
test("numbers and distances are read as they are", () => {
  assert.deepEqual([scientific(5.28e11), scientific(1e12), scientific(5.7e-6), scientific(9.99e11)], ["5.3 × 10¹¹", "10¹²", "5.7 × 10⁻⁶", "10¹²"]);
  assert.deepEqual([far(2000), far(24.8), far(0.81), far(8.12e-6), far(1.43e-17)], ["2 Mpc", "25 kpc", "810 pc", "0.0081 pc", "440 m"]);
});
test("a pointer reads both curves at its distance, in the chart and in the discs", () => {
  const it = run("universe", { show: "galaxy" }, { seed: 1 });
  const state = { frame: it.frame, params: it.params, w: 1000, h: 700, theme: themes.dark, keep: {}, room: 0, head: 0 };
  const { discs: [[x, y, r]], plot } = placed(state);
  near(distanceAt(state, [x + r / 2, y]), (it.frame.galaxy.edge * 1.05) / 2, 1e-9);
  near(distanceAt(state, [plot[0] + plot[2] / 2, plot[1] + 9]), (it.frame.galaxy.edge * 1.03) / 2, 1e-9);
  assert.equal(distanceAt(state, [2, 2]), null);
  assert.equal(demo.pictures.stage.hand?.key?.("ArrowUp", state, {}) ?? false, false);
  drawGalaxy(new Recorder("y-"), { ...state, keep: { at: 20 } });
});

test("NGC 2841 invalid shell orbits remain gaps rather than zero speeds in the live lab", () => {
  for (const dark of ["none", "triplet"]) {
    const params = { show: "galaxy", galaxy: "ngc2841", gravity: "massive", range: 10, stars: 0.1, dark, weight: 8 };
    const it = run("universe", params, { seed: 2 });
    it.seek(3);
    const g = it.frame.galaxy;
    const invalid = g.radii.map((r, k) => [r, g.v2[k], g.theory[k]]).filter(([, v2]) => v2 < 0);
    assert.equal(invalid.length, 6);
    near(invalid[0][0], 51.4423333333333, 1e-10);
    if (dark === "none") {
      near(invalid[0][1], -20.109336825, 1e-8);
      near(Math.min(...g.v2), -58.43469020095648, 1e-8);
    }
    assert.ok(invalid.every(([, , v]) => v === null));
    assert.equal(g.invalidRadii, 6);
    assert.equal(g.invalidMeasured, 2);
    assert.equal(g.off, Infinity);
    assert.ok(g.outer[1] > 27 && g.outer[1] < 28, "the actual outermost point is still valid");
    assert.equal(orbitAt(g, invalid[0][0]), null);
    assert.ok(g.stars.some((s) => s.made === null));
    assert.ok(g.stars.every((s) => s.seen.every(Number.isFinite)));
    assert.ok(g.stars.some((s) => s.made?.every(Number.isFinite)));
    const told = demo.tell(it.frame, it.params);
    assert.deepEqual(told.figure, ["Unavailable", "no valid circular-speed fit"]);
    assert.match(told.story, /no inward circular orbit.*not zero rotation speed/);
    assert.match(told.story, /does not establish that the real flattened galaxy lacks circular orbits/);
    assert.equal(told.rows.find(([key]) => key === "No circular speed (model gaps)")[1], "6 plotted, 2 measured radii");
    assert.equal(told.rows.find(([key]) => key === "Outermost speed here")[1], "27 km/s");
    for (const [w, h] of [[1100, 640], [360, 520], [1100, 360]]) {
      const c = new Recorder("invalid-orbit-");
      drawGalaxy(c, { frame: it.frame, params: it.params, w, h, theme: themes.dark, keep: { at: invalid[0][0] } });
      const svg = c.svg(w, h, { title: "Invalid orbits", paper: themes.dark.paper });
      assert.doesNotMatch(svg, /NaN|undefined|Infinity/);
      if (w > 800 && h > 400) {
        assert.match(svg, /Gaps: no circular orbit/);
        assert.match(svg, /no circular orbit here/);
      }
    }
    // Switching away restores visible orbits; the no-gravity state still uses its original straight-line animation.
    it.set({ gravity: "einstein" });
    assert.equal(it.frame.galaxy.invalidRadii, 0);
    assert.ok(it.frame.galaxy.stars.every((s) => s.made.every(Number.isFinite)));
    it.set({ gravity: "massive" });
    it.set({ gravity: "none" });
    assert.equal(it.frame.galaxy.invalidRadii, 0);
    assert.ok(it.frame.galaxy.stars.every((s) => s.made.every(Number.isFinite)));
  }
});

test("numeric speed compatibility, signed validity and fit selection distinguish invalid and zero", () => {
  const p = { ...P.USUAL, galaxy: "ngc2841", gravity: "massive", range: 10, stars: 0.1, bulge: 0.14, dark: "none" };
  const v = P.speeds(p, [3, 51.4423333333333, 63.64], null);
  assert.equal(v[1], 0, "legacy numeric placeholder");
  assert.deepEqual(v.valid, [true, false, true]);
  near(v.v2[1], -20.109336825, 1e-8);
  assert.ok(v[0] > 0 && v[2] > 0);
  const zero = P.speeds({ ...p, gravity: "none" }, [3, 51.4423333333333], null);
  assert.deepEqual([...zero], [0, 0]);
  assert.deepEqual(zero.v2, [0, 0]);
  assert.deepEqual(zero.valid, [true, true]);
  assert.ok(Number.isFinite(P.misfit({ ...p, gravity: "none" }, null).off));
  const halo = { ...p, dark: "triplet" };
  assert.equal(P.misfit(halo, 1e8).chi, Infinity);
  const best = P.fitted(halo);
  assert.ok(Number.isFinite(P.misfit(halo, best).chi), "the fit search must prefer a feasible mass");
  const missingOuter = { ...curves(p), outer: [294, null], given: p, gone: false, pace: 1 };
  assert.equal(figures(missingOuter).find(([key]) => key === "Outermost speed here")[1], "no circular orbit in this approximation");
});
