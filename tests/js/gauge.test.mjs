// js/gauge.js: representations and theories against gauge.json, whose numbers tests/symbolic/gauge.py works out another way or takes from papers, and the running.
//
//     node tests/js/gauge.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { Fraction, alike, anomalies, beta, crossing, group, representation, run, theory } from "../../js/gauge.js";

const { theories, representations } = JSON.parse(readFileSync(new URL("../reference/gauge.json", import.meta.url), "utf8"));
const near = (a, b, tol, words = "") => assert.ok(Math.abs(a - b) <= tol, `${words}: ${a}, not ${b} ± ${tol}`);
const sm = theories[0].theory;
/** α at the mass of the Z, for the charges as written, from 1/α, sin²θ and α_s as in hep-ph/0504276. */
const measured = { at: 91.1876, alpha: { colour: 0.1187, weak: 1 / (127.906 * 0.2312), Y: 1 / (127.906 * (1 - 0.2312)) } };
const without = (fields, ...names) => Object.fromEntries(Object.entries(fields).filter(([k]) => !names.includes(k)));

test("fractions are exact, and refuse what isn't", () => {
  assert.equal(`${Fraction.of("1/6").plus("0.5").times(-3)}`, "-2");
  assert.equal(`${Fraction.of("−4/6")}`, "-2/3");
  assert.equal(`${Fraction.of(-0.25)}`, "-1/4");
  assert.equal(Number(Fraction.of("7/2")), 3.5);
  assert.equal(JSON.stringify({ q: Fraction.of("2/6") }), '{"q":"1/3"}');
  for (const bad of [1 / 6, NaN, "a", "1/0", "", null, undefined, "1/2/3"]) assert.throws(() => Fraction.of(bad), undefined, String(bad));
});

test("every representation of gauge.json: states, T, A and kind", () => {
  assert.ok(representations.length > 80);
  for (const [name, labels, dim, index, cubic, kind] of representations) {
    const r = representation(name, labels);
    assert.deepEqual([r.dim, `${r.index}`, `${r.cubic}`, r.kind], [dim, index, cubic, kind], `${name} [${labels}]`);
    const c = representation(name, r.conjugate);
    assert.deepEqual([c.dim, `${c.index}`, `${c.cubic}`, c.kind], [dim, index, `${r.cubic.times(-1)}`, kind], `conjugate of ${name} [${labels}]`);
    assert.ok(r.casimir.times(dim).is(r.index.times(group(name).dim)), "C₂ dim R = T dim G");
  }
});

test("names of groups and representations", () => {
  assert.equal(group("Spin(10)"), group("SO(10)"));
  for (const [a, b] of [["SO(3)", "SU(2)"], ["SO(5)", "Sp(4)"], ["SO(6)", "SU(4)"], ["Sp(2)", "SU(2)"], ["su 5", "SU(5)"]]) assert.equal(group(a), group(b), a);
  const dims = { "SU(7)": 48, "SO(9)": 36, "SO(14)": 91, "Sp(8)": 36, G2: 14, F4: 52, E6: 78, E7: 133, E8: 248 };
  const dual = { "SU(7)": 7, "SO(9)": 7, "SO(14)": 12, "Sp(8)": 5, G2: 4, F4: 9, E6: 12, E7: 18, E8: 30 };
  for (const [name, dim] of Object.entries(dims)) {
    assert.equal(group(name).dim, dim, name);
    assert.equal(Number(group(name).adjoint), dual[name], name);
    assert.equal(representation(name, "adj").dim, dim, name);
  }
  const labels = (g, r) => representation(g, r).labels.join("");
  assert.deepEqual([["SU(5)", "10"], ["SU(5)", "10bar"], ["SU(5)", "15*"], ["SU(3)", 6], ["SU(4)", "6"], ["SO(10)", "16"], ["SO(10)", "16bar"], ["E6", "27bar"], ["SU(2)", "5"], ["SU(6)", "20"]].map((a) => labels(...a)),
    ["0100", "0010", "0002", "20", "010", "00001", "00010", "000001", "4", "00100"]);
  assert.throws(() => representation("SU(5)", "45"), /\[0,1,0,1\], \[1,0,1,0\]|\[1,0,1,0\], \[0,1,0,1\]/, "it doesn't guess which 45");
  for (const [g, r] of [["SU(5)", "11"], ["SU(5)", [1, 0]], ["SU(5)", [1, 0, 0, -1]], ["SU(5)", "five"], ["SU(3)", 1e9], ["SU(4)", [9999, 9999, 9999]]]) assert.throws(() => representation(g, r), /gauge:/, `${g} ${r}`);
  for (const name of ["SU(1)", "SO(4)", "Sp(3)", "E5", "SU(99)", "X"]) assert.throws(() => group(name), /gauge:/, name);
});

test("every theory of gauge.json: its anomalies and how its couplings run", () => {
  for (const { theory: model, want } of theories) {
    const t = theory(model);
    const { free, conditions } = anomalies(t);
    assert.equal(free, want.free, model.name);
    assert.deepEqual(conditions.filter((c) => !c.ok).map((c) => [c.kind, ...c.factors].join(" ")), want.broken ?? [], model.name);
    for (const c of conditions) assert.ok(c.shares.reduce((s, v) => s.plus(v.value), Fraction.of(0)).is(c.sum), "the shares add up");
    const b = beta(t);
    for (const [k, v] of Object.entries(want.b ?? {})) assert.equal(`${b.simple[k] ?? b.abelian[k][k].times(want.scales?.[k] ?? 1)}`, v, `${model.name}, ${k}`);
    if (want.cross) assert.deepEqual([`${b.abelian.Y.X}`, `${b.abelian.X.Y}`], [want.cross, want.cross]);
    if (want.alike) {
      assert.equal(`${alike(t).index}`, want.alike, model.name);
      assert.deepEqual(JSON.parse(JSON.stringify(alike(t).scales)), want.scales ?? {}, model.name);
    }
    assert.deepEqual(JSON.parse(JSON.stringify(t.model)), model, "the file is the theory");
    assert.deepEqual(anomalies(JSON.parse(JSON.stringify(model))), { free, conditions });
  }
});

test("all of 50 random sets of fermions: with the conjugates beside them every condition holds, and the sums turn round without", () => {
  let seed = 7;
  const any = (list) => list[(seed = (seed * 16807) % 2147483647) % list.length];
  for (let i = 0; i < 50; i++) {
    const make = (hand) => Object.fromEntries(Array.from({ length: 4 }, (_, k) => [`${hand}${k}`, { c: any(["1", "3", "3bar", "6", "8"]), w: any(["1", "2", "3", "4"]), s: any(["1", "4", "5", "10"]), x: any([0, 1, -1, "2/3"]), y: any([0, 2, "-1/7"]), copies: any([1, 2, 3]) }]));
    const left = make("f");
    const right = Object.fromEntries(Object.entries(left).map(([k, v]) => [`r${k}`, { ...v, hand: "right" }]));
    const model = (fermions) => ({ group: { c: "SU(3)", w: "SU(2)", s: "Sp(4)", x: "U(1)", y: "U(1)" }, fermions });
    assert.ok(anomalies(model({ ...left, ...right })).free);
    const [a, b] = [left, right].map((f) => anomalies(model(f)).conditions);
    a.forEach((c, k) => assert.ok(c.kind === "global" ? c.sum.is(b[k].sum) : c.sum.plus(b[k].sum).zero));
  }
});

test("masses: only what the symmetry allows, and a field counts above its mass", () => {
  const heavy = (fermions, scalars = {}) => theory({ ...sm, fermions: { ...sm.fermions, ...fermions }, scalars: { ...sm.scalars, ...scalars } });
  assert.throws(() => theory({ ...sm, fermions: { ...sm.fermions, u: { ...sm.fermions.u, mass: 173 } } }), /u can't have that mass/);
  assert.throws(() => heavy({ A: { weak: "2", mass: 1000 } }), /A can't/, "one doublet has no mass term");
  assert.throws(() => heavy({ A: { colour: "3", mass: 1000 }, B: { colour: "3bar", mass: 2000 } }), /A, B|A can't/);
  heavy({ A: { weak: "2", mass: 1000, copies: 2 }, B: { colour: "8", mass: 5 }, C: { weak: "3", Y: 1, mass: 7 }, D: { weak: "3", Y: 1, hand: "right", mass: 7 } });
  const t = heavy({ gluino: { colour: "8", mass: 1000 } }, { S: { colour: "3", Y: "-1/3", mass: 1e6 } });
  assert.deepEqual([10, 1e4, 1e7].map((above) => `${beta(t, { above }).simple.colour}`), ["-7", "-5", "-29/6"]);
  const r = run(t, measured);
  assert.deepEqual(r.slopes.map((s) => [s.from, s.b.colour]), [[0, -7], [1000, -5], [1e6, -29 / 6]]);
  const by = (a, b, slope) => (slope * Math.log(b / a)) / (2 * Math.PI);
  near(r.inverse(1e8).colour, 1 / 0.1187 + by(91.1876, 1000, 7) + by(1000, 1e6, 5) + by(1e6, 1e8, 29 / 6), 1e-12, "three stretches");
  const back = run(t, { at: 1e8, alpha: { colour: 1 / r.inverse(1e8).colour, weak: 1 / r.inverse(1e8).weak, Y: 1 / r.inverse(1e8).Y } });
  for (const k of ["colour", "weak", "Y"]) near(back.inverse(91.1876)[k], r.inverse(91.1876)[k], 1e-10, "and back down");
});

test("SO(n) stands for Spin(n), and one bigger group is looked for with index 1 alone", () => {
  for (const [a, b, spinor] of [["SO(10)", "Spin(10)", "16"], ["SO(3)", "SU(2)", "2"], ["SO(7)", "Spin(7)", "8"]]) {
    assert.equal(group(a), group(b));
    assert.equal(representation(a, spinor).dim, Number(spinor));
  }
  // 6 and 6bar of SU(6) under diag(U, U, V): the first SU(2) sits there with index 2, so that its Σ T is twice as large.
  const twice = { group: { A: "SU(2)", B: "SU(2)" }, fermions: { a: { A: "2", copies: 4 }, b: { B: "2", copies: 2 } } };
  assert.equal(alike(twice), null);
  assert.equal(`${alike({ ...twice, fermions: { a: { A: "2", copies: 2 }, b: { B: "2", copies: 2 } } }).index}`, "1");
});

test("the Standard Model's couplings almost meet, those with supersymmetry do", () => {
  const scales = alike(sm).scales;
  const r = run(sm, measured);
  const at = Object.fromEntries([["Y", "weak"], ["Y", "colour"], ["weak", "colour"]].map((p) => [p.join(), crossing(r, ...p, { scales })]));
  near(at["Y,weak"].log10, 13.02, 0.02, "three different scales");
  near(at["weak,colour"].log10, 16.97, 0.05);
  assert.ok(at["weak,colour"].log10 - at["Y,weak"].log10 > 3.5);
  // With every superpartner at 1 TeV. The usual scale is 2·10¹⁶ GeV.
  const [mssm] = theories.filter((x) => x.theory.name === "MSSM");
  const { fermions, scalars } = mssm.theory;
  const add = (set, names, more) => Object.fromEntries(Object.entries(set).map(([k, v]) => [k, names.includes(k) ? { ...v, ...more } : v]));
  const susy = theory({ ...mssm.theory, fermions: add(fermions, ["gluino", "wino", "bino", "hu", "hd"], { mass: 1000 }), scalars: add(scalars, Object.keys(without(scalars, "Hu")), { mass: 1000 }) });
  assert.deepEqual(run(susy, measured).slopes[0].b, r.slopes[0].b, "below 1 TeV it is the Standard Model");
  const s = [["Y", "weak"], ["Y", "colour"], ["weak", "colour"]].map((p) => crossing(run(susy, measured), ...p, { scales }).log10);
  for (const l of s) near(l, 16.3, 0.35);
  assert.ok(Math.max(...s) - Math.min(...s) < 0.6);
});

test("where a coupling becomes infinite", () => {
  const { poles } = run(sm, measured);
  assert.deepEqual(poles.map((p) => [p.factor, p.above]), [["colour", false], ["weak", false], ["Y", true]]);
  for (const { factor, log10 } of poles) if (log10 > -300) near(run(sm, measured).inverse(10 ** log10)[factor], 0, 1e-9);
  near(poles[2].log10, 41, 0.5);
  // Two lines that cross below 0, where both couplings are past their poles, don't count as meeting.
  const two = { group: { A: "U(1)", B: "U(1)" }, fermions: { a: { A: 2 }, b: { B: 1 } } };
  assert.ok(crossing(run(two, { at: 1, alpha: { A: 0.1, B: 0.2 } }), "A", "B").inverse > 0);
  assert.equal(crossing(run(two, { at: 1, alpha: { A: 0.5, B: 5 } }), "A", "B"), null);
  // Quantum electrodynamics with one electron, from 1/137 at its mass: ln(Λ/m) = 3π/2α.
  const qed = { group: { Q: "U(1)" }, fermions: { e: { Q: -1, mass: 1 }, ec: { Q: 1, mass: 1 } } };
  const [pole, ...none] = run(qed, { at: 1, alpha: { Q: 1 / 137.036 } }).poles;
  assert.equal(none.length, 0);
  near(pole.log10, (1.5 * Math.PI * 137.036) / Math.LN10, 1e-9);
  assert.equal(run({ group: { Q: "U(1)" } }, { at: 1, alpha: { Q: 1 } }).poles.length, 0, "nothing charged, nothing runs");
  // From below its mass: it stands still up to there. From above, it stops there on the way down.
  near(run(qed, { at: 0.1, alpha: { Q: 1 / 137.036 } }).poles[0].log10, pole.log10, 1e-9);
  assert.equal(run(qed, { at: 0.1, alpha: { Q: 1 / 137.036 } }).inverse(0.5).Q, 137.036);
});

test("two U(1)s leak into each other, and another choice of charges is the same theory", () => {
  const { theory: model } = theories.find((x) => x.theory.name === "Standard Model with B-L");
  const alpha = { colour: 0.1, weak: 0.03, Y: 0.01, X: 0.02 };
  const r = run(model, { at: 100, alpha });
  near(r.inverse(1e6)["Y,X"], -((16 / 3) * Math.log(1e4)) / (2 * Math.PI), 1e-12);
  // Charges Y and Z = X − 2Y instead. The matrix 1/α turns with the charges: y′ = M y means that 1/α = Mᵀ (1/α)′ M.
  const turned = (set) => Object.fromEntries(Object.entries(set).map(([k, v]) => [k, { ...without(v, "X"), Z: `${Fraction.of(v.X ?? 0).minus(Fraction.of(v.Y ?? 0).times(2))}` }]));
  const other = { ...model, group: { ...without(model.group, "X"), Z: "U(1)" }, fermions: turned(model.fermions), scalars: turned(model.scalars) };
  assert.ok(anomalies(other).free);
  // A = a combination of the fields: q·A = Y A_Y + X A_X = Y (A_Y + 2 A_X) + Z A_X, so A_Y′ = A_Y + 2A_X and A_Z = A_X.
  const change = ({ Y, X, "Y,X": c }) => ({ Y, Z: X + 4 * Y - 4 * c, "Y,Z": c - 2 * Y });
  const start = change({ Y: 100, X: 50, "Y,X": 0 });
  const s = run(other, { at: 100, alpha: { colour: 0.1, weak: 0.03, Y: 1 / start.Y, Z: 1 / start.Z } }, { mixing: { "Y,Z": start["Y,Z"] } });
  const want = change(r.inverse(1e9));
  for (const [k, v] of Object.entries(want)) near(s.inverse(1e9)[k], v, 1e-9, k);
});

test("U(1)s that leak have their pole together, before either would have its own", () => {
  // Two fermions with both charges: b is 4/3 in every entry, and (1, 1) falls twice as fast as either charge alone.
  const pair = { group: { A: "U(1)", B: "U(1)", C: "U(1)" }, fermions: { a: { A: 1, B: 1 }, b: { A: -1, B: -1 }, c: { C: "1/2" }, d: { C: "-1/2" } } };
  const { poles } = run(pair, { at: 1, alpha: { A: 0.1, B: 0.1, C: 0.1 } });
  assert.deepEqual(poles.map((p) => [p.factor, p.above]), [["A,B", true], ["C", true]]);
  near(poles[0].log10, (10 * 2 * Math.PI) / (8 / 3) / Math.LN10, 1e-9);
  near(poles[1].log10, (10 * 2 * Math.PI) / (1 / 3) / Math.LN10, 1e-9);
  assert.equal(crossing(run(pair, { at: 1, alpha: { A: 0.1, B: 0.1, C: 1 / 4.5 } }), "A", "C"), null, "they would be equal at 10^15, past the pole of A and B");
  // The pole doesn't care which combinations of the charges the U(1)s are named after: B − A in place of B, as in the test above.
  const turned = { group: { A: "U(1)", Z: "U(1)" }, fermions: { a: { A: 1 }, b: { A: -1 } } };
  near(run(turned, { at: 1, alpha: { A: 0.1, Z: 0.05 } }, { mixing: { "A,Z": -10 } }).poles[0].log10, poles[0].log10, 1e-9);
  // A mass on the way: the pole is where the smallest eigenvalue, followed by hand through both stretches, is 0.
  const heavy = { ...pair, fermions: { ...pair.fermions, e: { A: 1, mass: 1e4 }, f: { A: -1, mass: 1e4 } } };
  const r = run(heavy, { at: 1, alpha: { A: 0.1, B: 0.1, C: 0.1 } });
  const v = r.inverse(10 ** r.poles[0].log10);
  near(v.A * v.B - v["A,B"] ** 2, 0, 1e-8);
  assert.ok(v.A > 0 && v.B > 0 && r.poles[0].log10 < poles[0].log10);
  assert.throws(() => run(pair, { at: 1, alpha: { A: 0.1, B: 0.1, C: 0.1 } }, { mixing: { "A,B": 10.1 } }), /mixing between A and B is too large/);
});

test("what is refused, with a reason", () => {
  const refuse = (more, words) => assert.throws(() => theory({ ...sm, ...more }), words);
  refuse({ group: null }, /needs a group/);
  refuse({ group: { mass: "U(1)" } }, /can't be called/);
  refuse({ group: { 7: "U(1)" } }, /can't be called/);
  refuse({ group: { colour: "SO(4)" } }, /SO\(4\)/);
  refuse({ fermions: { a: { color: "3" } } }, /"color", which is not in the group/);
  refuse({ fermions: { a: { Y: 1 / 3 } } }, /"1\/6"/);
  refuse({ fermions: { a: { copies: 1.5 } } }, /copies/);
  refuse({ fermions: { a: { mass: -1 } } }, /mass/);
  refuse({ fermions: { a: { hand: "both" } } }, /left- or right/);
  refuse({ fermions: { a: { real: true } } }, /only a scalar/);
  refuse({ scalars: { a: { hand: "right" } } }, /only a fermion/);
  refuse({ scalars: { a: { weak: "2", real: true } } }, /pseudoreal/);
  refuse({ scalars: { a: { Y: 1, real: true } } }, /complex/);
  assert.throws(() => run(sm, { at: 0, alpha: measured.alpha }), /at/);
  assert.throws(() => run(sm, { at: 1, alpha: { Y: 1 } }), /alpha.colour/);
});
