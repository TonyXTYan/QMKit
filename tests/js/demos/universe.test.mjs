// The lab of universes: its presets against the theories that are checked elsewhere, what a hand can do to one, the words against the numbers, and the page with its controls.
//
//     node tests/js/demos/universe.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { $, parse, run as pass, settle } from "../page.mjs";
import * as U from "../../../demos/parts/universe.js";
import { anomalies, beta, run as flow, theory } from "../../../js/gauge.js";
import { charted, draw, hand, layout, places, scaled } from "../../../demos/parts/universe-view.js";
import { SCHEMES, huesOf, keyHigh, statesOf } from "../../../demos/parts/universe-colours.js";
import { Recorder } from "../../../demos/kit/draw.js";
import { themes } from "../../../demos/kit/style.js";
import demo from "../../../demos/universe.js";
import { mount, run } from "../../../demos/index.js";

const near = (a, b, tol, what = "") => assert.ok(Math.abs(a - b) <= tol, `${what} ${a} is not ${b} to ${tol}`);
const REFERENCE = JSON.parse(readFileSync(new URL("../../reference/gauge.json", import.meta.url), "utf8")).theories;
const called = (name) => REFERENCE.find((it) => it.theory.name === name);
const plain = (it) => JSON.parse(JSON.stringify(it));

// --- the presets -------------------------------------------------------------------------------------------------------------------------
test("a universe holds together or not as the checked theories do, and its forces run as theirs", () => {
  const pairs = {
    ours: "Standard Model", extra: "B-L without right-handed neutrinos", neutrinos: "Standard Model with B-L", georgi: "SU(5) of Georgi and Glashow", ten: "SO(10)",
    patisalam: "Pati-Salam, small", gone: "no weak force: quarks and electrons with electric charge only", mirror: "left-right symmetric, bidoublet only",
  };
  for (const [id, name] of Object.entries(pairs)) {
    const [mine, theirs] = [U.universe(id), called(name)];
    assert.equal(U.judge(mine).free, theirs.want.free, id);
    // The same matter, so without scalars the same coefficients, whatever the fields are called.
    const bare = (t) => beta(theory({ ...plain(t), scalars: {} }));
    const values = (b) => [...Object.values(b.simple), ...Object.entries(b.abelian).map(([k, row]) => row[k])].map(String).sort();
    assert.deepEqual(values(bare(mine)), values(bare(theirs.theory)), id);
  }
  assert.deepEqual(Object.keys(U.UNIVERSES).filter((id) => !U.judge(U.universe(id)).free), ["quarks", "four", "extra"], "only these are meant to be broken");
});

test("the charges with N colours are free of anomalies up to Witten's, which wants an even number of doublets", () => {
  for (const [id, colours] of [["ours", 3], ["four", 4], ["five", 5]]) {
    for (let n = 1; n <= 9; n++) {
      const { conditions } = anomalies(U.universe(id, n));
      for (const c of conditions) assert.equal(c.ok, c.kind !== "global" || (n * (colours + 1)) % 2 === 0, `${id}, ${n} families: ${c.kind}`);
    }
  }
});

test("the strengths that our forces would have at other scales are those that the engine runs to", () => {
  const { at, inverse } = U.TODAY;
  const ours = flow(theory(U.universe("ours")), { at, alpha: Object.fromEntries(Object.entries(inverse).map(([k, v]) => [k, 1 / v])) });
  const left = U.universe("mirror").start;
  const there = ours.inverse(left.at);
  near(left.inverse.colour, there.colour, 0.06);
  near(left.inverse.L, there.weak, 0.06);
  near(left.inverse.R + left.inverse.BL / 4, there.Y, 0.11, "Y = T₃ + (B − L)/2");
  const four = U.universe("patisalam").start;
  const up = ours.inverse(four.at);
  near(four.inverse.four, up.colour, 0.06);
  near(four.inverse.R + (2 / 3) * four.inverse.four, up.Y, 0.11, "and B − L is a part of the four colours");
  near(inverse.weak, 1 / (1 / 127.95 / 0.2312), 1e-9);
});

// --- by hand -----------------------------------------------------------------------------------------------------------------------------
const make = (params = {}) => run("universe", params, { seed: 1 });
test("the puzzle: with the quarks given, a lepton pair and a lone particle level every scale, and nothing else of their kind does", () => {
  const it = make({ universe: "quarks" });
  it.act("put", { weak: "2" }, false, { Y: "-1/2" });
  assert.equal(it.frame.free, false);
  it.act("put", {}, false, { Y: "1" });
  assert.equal(it.frame.free, true);
  assert.match(U.verdict(it.frame).short, /holds together/);
  const right = [];
  for (let l = -12; l <= 12; l++) {
    for (let e = -12; e <= 12; e++) {
      const u = U.universe("quarks");
      u.fermions.a = { weak: "2", Y: `${l}/6`, copies: 3 };
      u.fermions.b = { Y: `${e}/6`, copies: 3 };
      if (anomalies(u).free) right.push([l, e]);
    }
  }
  assert.deepEqual(right, [[-3, 6]]);
});

test("what a hand does can be taken back, step by step, and a pull goes back at once", () => {
  const it = make();
  const start = it.frame.universe;
  it.act("move", "eᶜ", "Y", "7/6", 1);
  it.act("move", "eᶜ", "Y", "4/3", 1);
  it.act("put", { colour: "8" }, false, {});
  it.act("force", "add", "SU(2)");
  it.act("force", "remove", "weak");
  assert.equal(Object.keys(it.frame.universe.group).join(), "colour,Y,A");
  assert.equal(it.frame.universe.fermions.q.weak, undefined, "nothing feels a force that is gone");
  for (let k = 0; k < 3; k++) it.act("undo");
  assert.equal(it.frame.universe.fermions.eᶜ.Y, "4/3");
  it.act("undo");
  assert.deepEqual(it.frame.universe, start);
  assert.equal(it.frame.undone, false);
  it.act("undo");
  assert.deepEqual(it.frame.universe, start, "and there is nothing before the start");
});

test("what the engine refuses is told and changes nothing", () => {
  const it = make();
  const before = it.frame.universe;
  for (const [what, says] of [[["alter", "q", { Y: "a sixth" }], /./], [["alter", "q", { colour: "4" }], /./], [["load", "{"], /JSON/], [["load", "{\"group\":{}}"], /group/], [["alter", "q", { copies: 0.5 }], /copies/], [["partner", "H"], /antiparticle/]]) {
    it.act(...what);
    assert.match(it.frame.refused, says, JSON.stringify(what));
    assert.match(demo.tell(it.frame, it.params).story, /^That doesn't work: /);
    assert.deepEqual(it.frame.universe, before);
  }
  it.act("move", "q", "Y", "1/3");
  assert.equal(it.frame.refused, null);
  for (let k = 0; k < 40; k++) it.act("put", {}, true, { Y: `${k + 1}/7` });
  assert.match(it.frame.refused, /most there is room for/);
});

test("a mirror partner takes back whatever its particle does to the scales, for every kind there is to choose", () => {
  for (const kind of U.GROUPS.filter((g) => !U.isU1(g))) {
    for (const [rep] of U.choices(kind).slice(1)) {
      const one = { name: "", group: { A: kind, Y: "U(1)" }, fermions: { a: { A: rep, Y: "2/7", copies: 3 } }, scalars: {}, start: { at: 100, inverse: { A: 30, Y: 60 } } };
      const j = U.judge(U.mirrored(one, "a"));
      assert.ok(j.free && j.paired, `${kind}: ${rep}`);
      assert.equal(U.judge(one).free, false);
    }
  }
});

test("a force can become any other of its kind, and what felt it feels the new one", () => {
  for (const kind of U.GROUPS.filter((g) => !U.isU1(g))) {
    const u = U.changeForce(U.universe("ours"), "colour", kind);
    const { fields } = U.judge(u);
    const dim = U.choices(kind)[1][2];
    assert.deepEqual(fields.slice(0, 3).map((f) => f.reps[0].dim), [dim, dim, dim], kind);
    assert.equal(fields[1].reps[0].barred, U.choices(kind).some(([w]) => w === `${dim}bar`), kind);
  }
  assert.throws(() => U.changeForce(U.universe("ours"), "Y", "SU(2)"), /U\(1\)/);
  assert.throws(() => U.removeForce(U.universe("georgi"), "one"), /needs a force/);
});

test("every representation on offer is read back as itself, and no two of a group are called alike", () => {
  for (const kind of U.GROUPS.filter((g) => !U.isU1(g))) {
    const all = U.choices(kind);
    assert.equal(new Set(all.map(([, text]) => text)).size, all.length, kind);
    for (const [write, text] of all.slice(1)) assert.equal(U.readRep(kind, write), text, `${kind} ${write}`);
  }
});

test("a file gives the same universe back, and one without strengths gets some", () => {
  for (const id of Object.keys(U.UNIVERSES)) {
    const [there, back] = [U.universe(id), U.opened(U.file(U.universe(id)))];
    assert.deepEqual(plain(back.group), plain(there.group), id);
    assert.deepEqual(plain(U.judge(back).conditions), plain(U.judge(there).conditions), id);
    assert.deepEqual(U.judge(back).forces.map((f) => f.b), U.judge(there).forces.map((f) => f.b), id);
    for (const [name, v] of Object.entries(there.start.inverse)) assert.ok(Math.abs(back.start.inverse[name] / v - 1) < 1e-5, `${id} ${name}`);
  }
  assert.match(U.file(U.universe("ours")), /"-2\/3"/);
  assert.match(U.file(U.universe("ours")), /98\.368\b/);
  for (const { theory: t } of REFERENCE) if (t.fermions && Object.keys(t.fermions).length + Object.keys(t.scalars ?? {}).length <= U.FIELDS) assert.ok(U.judge(U.opened(JSON.stringify(t))).forces.every((f) => f.inverse > 0));
  assert.throws(() => U.opened('{"group":{"Y":"U(1)"},"start":{"inverse":{"Y":-3}}}'), /above 0/);
});

// --- the words and the pictures ----------------------------------------------------------------------------------------------------------
test("a right-handed field of a file is shown and pulled as its left-handed antiparticle", () => {
  const right = '{"group":{"c":"SU(3)","Y":"U(1)"},"fermions":{"e":{"Y":1,"hand":"right"},"u":{"c":"3","Y":"2/3","hand":"right","copies":2},"s":{"c":[1,1],"hand":"right"}}}';
  const u = U.opened(right);
  assert.deepEqual(plain(u.fermions), { e: { Y: "-1" }, u: { c: "3bar", Y: "-2/3", copies: 2 }, s: { c: plain(u.fermions.s.c) } });
  const as = (t) => plain(U.judge({ start: u.start, ...t }).conditions);
  assert.deepEqual(as(u), as({ scalars: {}, ...JSON.parse(right) }));
  const it = make();
  it.act("load", right);
  it.act("pick", "e");
  it.act("nudge", "e", "Y", 1);
  assert.equal(it.frame.fields.find((f) => f.id === "e").charges.Y.text, "−5/6");
});

test("two U(1)s that leak into each other end at the pole of their matrix, and nothing is drawn beyond it", () => {
  const f = U.judge(U.opened('{"group":{"Y":"U(1)","X":"U(1)"},"fermions":{"a":{"Y":1,"X":1},"b":{"Y":-1,"X":-1}},"start":{"at":1,"inverse":{"Y":1,"X":1}}}'));
  assert.equal(f.mixed, true);
  for (const { points } of f.lines) {
    near(points.at(-1)[0], (3 * Math.PI) / 4 / Math.LN10, 1e-9, "b = 4/3 for each and between them, so the matrix 1 − t(1 1; 1 1) is singular at half the way to 0");
    near(points.at(-1)[1], 0.5, 1e-9);
  }
  assert.equal(U.judge(U.universe("ours")).mixed, false);
});

test("the chart has room for the start in every preset, wherever it is told to end", () => {
  for (const universe of Object.keys(U.UNIVERSES)) for (const top of [4, 12, 45]) {
    const b = bench({ universe, top, show: "forces" });
    const on = charted({ ...b.state(), params: b.it.params });
    assert.ok(on.top >= b.it.frame.at + 1 && on.low < b.it.frame.at, `${universe} ${top}`);
    for (const { points } of on.lines) for (const [l, v] of points) assert.ok(Number.isFinite(on.x(l)) && Number.isFinite(on.y(v)), `${universe} ${top}`);
    assert.ok(on.x(on.top) > on.x(b.it.frame.at));
  }
});

test("with the charges as written, no meeting with a U(1) is marked", () => {
  const words = (params) => {
    const said = [];
    const b = bench({ show: "forces", ...params });
    const c = new Proxy({ measureText: (t) => ({ width: 6 * t.length }) }, { get: (o, k) => o[k] ?? (k === "fillText" ? (t) => said.push(t) : () => {}), set: (o, k, v) => ((o[k] = v), true) });
    draw(c, { ...b.state(), theme: {}, params: b.it.params });
    return said.find((t) => /^Equal|^They/.test(t));
  };
  assert.match(words({}), /strong and weak .*strong and Y .*weak and Y/);
  assert.match(words({ charges: "written" }), /^Equal: strong and weak at \S+ GeV$/);
});

test("the scales show the sums: level where one is 0, tipped to the heavier side, and what lies on them adds up", () => {
  for (const id of Object.keys(U.UNIVERSES)) {
    const it = make({ universe: id });
    it.seek(it.end);
    const { conditions, tilt } = it.frame;
    for (const c of conditions) {
      near(c.right - c.left, c.value, 1e-9, c.id);
      if (c.kind === "global") assert.ok(c.ok ? Math.abs(tilt[c.id]) < 2e-3 : tilt[c.id] > 0.1, c.id);
      else if (c.ok) near(tilt[c.id], 0, 2e-3, `${id} ${c.id}`);
      else assert.equal(Math.sign(tilt[c.id]), Math.sign(c.value), c.id);
    }
  }
});

test("the beams move the same however time is cut up", () => {
  const [a, b] = [make(), make()];
  a.seek(9.3);
  while (b.t < 9.3 - 1e-9) b.advance(Math.min(0.0371, 9.3 - b.t));
  for (const [id, angle] of Object.entries(a.frame.tilt)) near(angle, b.frame.tilt[id], 1e-9, id);
});

test("the verdict says what is wrong, with the engine's number", () => {
  const says = (u) => U.verdict(U.judge(u));
  assert.match(says(U.universe("four")).why, /15 doublets/);
  assert.match(says(U.universe("quarks")).why, /9 doublets.*[Tt]wo more/);
  assert.match(says(U.universe("extra")).why, /−3/);
  assert.match(says(U.universe("gone")).why, /mirror partner/);
  assert.match(says(U.universe("ten")).why, /no scale/);
  assert.match(says(U.universe("empty")).short, /Nothing/);
  assert.equal(says(U.universe("four", 4)).short, says(U.universe("ours")).short);
});

test("the Lagrangian has a line for each force and field, with the signs of the Standard Model's lab", () => {
  const lines = U.lagrangian(U.judge(U.universe("ours")));
  const of = (id) => lines.find((l) => l.field === id).math.normalize("NFD");
  assert.equal(of("q"), "+ i q̄ γ^μ (∂_μ − i g_s T^a G^a_μ + i g ½τ^i W^i_μ + i 1/6 g′ B_μ) q".normalize("NFD"));
  assert.equal(of("uᶜ"), "+ i ūᶜ γ^μ (∂_μ − i g_s T^a G^a_μ − i 2/3 g′ B_μ) uᶜ".normalize("NFD"));
  assert.equal(of("eᶜ"), "+ i ēᶜ γ^μ (∂_μ + i g′ B_μ) eᶜ".normalize("NFD"));
  for (const id of Object.keys(U.UNIVERSES)) {
    const j = U.judge(U.universe(id));
    assert.equal(U.lagrangian(j).filter((l) => l.force || l.field).length, j.forces.length + j.fields.length);
    const text = U.latex(j);
    assert.doesNotMatch(text, /[^\x20-\x7e\n]/u, `${id}: LaTeX has no sign of its own left: ${text}`);
    for (const [open, close] of ["{}", "()"]) assert.equal(text.split(open).length, text.split(close).length);
  }
});

// --- a hand on the picture ------------------------------------------------------------------------------------------------------------------
/** What a page gives a hand: a state and a view, with a run behind it. */
function bench(params = {}, [w, h] = [960, 640]) {
  const it = make(params);
  it.seek(4);
  const keep = {};
  const view = { playing: true, act: (...what) => it.act(...what) };
  const state = () => ({ frame: it.frame, params: it.params, keep, w, h, head: 50, room: 50, hands: true });
  const drag = (from, to, touch = false) => {
    const took = hand.down({ x: from[0], y: from[1], touch }, state(), view);
    for (let k = 1; k <= 8; k++) hand.move({ x: from[0] + ((to[0] - from[0]) * k) / 8, y: from[1] + ((to[1] - from[1]) * k) / 8, touch }, state(), view);
    hand.up({ x: to[0], y: to[1], touch }, state(), view);
    return took;
  };
  return { it, state, drag, view, at: (id) => places(state()).at[id] };
}
test("a particle follows the hand in steps of its charge, and leaves the universe through the tray", () => {
  for (const size of [[960, 640], [390, 540], [700, 900]]) {
    const b = bench({}, size);
    b.drag(b.at("eᶜ"), b.at("eᶜ")); // the first touch brings in all that was still on its way
    const { y } = places(b.state());
    const [x] = b.at("eᶜ");
    assert.equal(b.drag(b.at("eᶜ"), [x, y(1 / 3)]), true);
    assert.equal(b.it.frame.universe.fermions.eᶜ.Y, "1/3", `${size}`);
    assert.equal(b.it.frame.free, false);
    b.it.act("undo");
    assert.equal(b.it.frame.free, true, "one pull is one step back");
    const { tray: [tx, ty, tw, th] } = layout(b.state());
    b.it.advance(3);
    b.drag(b.at("dᶜ"), [tx + tw / 2, ty + th / 2]);
    assert.equal(b.it.frame.universe.fermions.dᶜ, undefined);
  }
});
test("what is dragged in from the tray gets the charge of the place where it is let go, and tapped scales explain themselves", () => {
  const b = bench({ universe: "quarks" });
  b.drag([5, 5], [5, 5]);
  const { tray: [tx, ty, tw, th], map } = layout(b.state());
  const items = b.it.frame.tray;
  const k = items.findIndex((it) => !it.scalar && it.spec.weak && !it.spec.colour);
  const each = Math.min((tw - 66) / items.length, 74);
  b.drag([tx + 66 + (k + 0.5) * each, ty + th / 2], [map[0] + map[2] * 0.7, places(b.state()).y(-0.5)]);
  assert.deepEqual(b.it.frame.universe.fermions["ψ₁"], { weak: "2", Y: "-1/2", copies: 3 });
  b.it.advance(3);
  const [px] = b.at("ψ₁");
  near(px, map[0] + map[2] * 0.7, 12, "it stays where it was let go");
  const scale = scaled(b.state()).find((it) => it.kind === "gravity");
  b.drag([scale.box[0] + scale.box[2] / 2, scale.box[1] + scale.box[3] / 2], [scale.box[0] + scale.box[2] / 2, scale.box[1] + scale.box[3] / 2]);
  assert.match(demo.tell(b.it.frame, b.it.params).story, /gravitons.*ψ₁ −3.*Together −3/);
});
test("a tap on the name of the charge turns the picture to the next one", () => {
  const b = bench({ universe: "neutrinos" });
  const { map: [x, y] } = layout(b.state());
  assert.equal(b.it.frame.axis, "Y");
  b.drag([x + 30, y + 10], [x + 30, y + 10]);
  assert.equal(b.it.frame.axis, "X");
  b.drag([x + 30, y + 10], [x + 30, y + 10]);
  assert.equal(b.it.frame.axis, "Y");
});

test("keys do all that a hand does", () => {
  const b = bench({ universe: "quarks" });
  const key = (k) => hand.key(k, b.state(), b.view);
  assert.equal(key("Delete"), false, "nothing is picked");
  key("ArrowRight");
  assert.equal(b.it.frame.picked, "q");
  key("ArrowUp");
  assert.equal(b.it.frame.universe.fermions.q.Y, "1/3");
  key("-");
  assert.equal(b.it.frame.universe.fermions.q.copies, 2);
  key("Delete");
  assert.equal(b.it.frame.universe.fermions.q, undefined);
});
test("nothing lies on top of anything else in any preset, on a laptop and on a phone", () => {
  for (const id of Object.keys(U.UNIVERSES)) for (const colours of ["plain", "particles"]) {
    for (const [w, h] of [[1000, 700], [700, 560], [390, 560]]) {
      const it = make({ universe: id, colours });
      it.seek(it.end);
      const { at, size } = places({ frame: it.frame, params: it.params, keep: {}, w, h, head: 50, room: 50, hands: true });
      const all = Object.entries(at);
      for (const [a, [x, y]] of all) for (const [b, [u, v]] of all) if (a < b) assert.ok(Math.abs(x - u) >= size.w - 0.5 || Math.abs(y - v) >= size.h - 6, `${id} at ${w}: ${a} and ${b}`);
    }
  }
});

test("the words say what larger kinds of matter count, as the numbers do", () => {
  const j = U.judge(U.opened(JSON.stringify({ group: { weak: "SU(2)", Y: "U(1)" }, fermions: { p: { weak: "6" }, t: { weak: "3", Y: 1 } } })));
  const of = (kind) => j.conditions.find((c) => c.kind === kind);
  assert.deepEqual(of("global").shares.map((s) => s.value), [35, 4], "twice the index");
  assert.deepEqual(of("mixed").shares.map((s) => s.value), [2], "the charge times the index");
  assert.match(U.verdict(j).why, /^The weak force counts 39, with its smallest kind of matter as 1/);
  assert.match(U.WEIGHS.global(["weak"]), /a larger kind twice its index T/);
  assert.match(U.WEIGHS.mixed(["weak", "Y"]), /its charge Y times its index T/);
});
test("a group is the same by each of its names in a file", () => {
  const other = { "SO(10)": ["Spin(10)", "so( 10 )", "SO10"], "SU(5)": ["su 5"], "SU(4)": ["SO(6)", "Spin(6)"], "SU(3)": ["SU3"], "SU(2)": ["Sp(2)", "SO(3)", "Spin(3)"], "U(1)": ["u1", "U (1)"] };
  for (const id of ["ours", "mirror", "patisalam", "georgi", "ten"]) {
    const u = U.opened(U.file(U.universe(id)));
    const same = (v) => { const j = U.judge(v); return plain({ j, inside: j.fields.map((f) => statesOf(f, j.forces)), text: U.lagrangian(j) }); };
    for (const [name, kind] of Object.entries(u.group)) for (const spelt of other[kind]) assert.deepEqual(same(U.opened(JSON.stringify({ ...u, group: { ...u.group, [name]: spelt } }))), same(u), `${id}: ${spelt}`);
  }
});

// --- the colours ---------------------------------------------------------------------------------------------------------------------------
const inside = (id, field, change = (u) => u) => { const j = U.judge(change(U.universe(id))); return statesOf(j.fields.find((f) => f.id === field), j.forces).map(({ colour, Q }) => `${colour ? "q" : "l"} ${Math.round(6 * Q)}`); };
test("a family is the same matter in every universe that has it: quarks and leptons with their electric charges", () => {
  // As left-handed fields and in sixths: u, d, their antiparticles, ν, e and e's antiparticle, and where there is one the antiparticle of a right-handed ν.
  const ours = [...Array(3).fill("q 4"), ...Array(3).fill("q -2"), ...Array(3).fill("q -4"), ...Array(3).fill("q 2"), "l 0", "l -6", "l 6"].sort();
  const all = (id) => { const j = U.judge(U.universe(id)); return j.fields.filter((f) => !f.scalar).flatMap((f) => statesOf(f, j.forces)).map(({ colour, Q }) => `${colour ? "q" : "l"} ${Math.round(6 * Q)}`).sort(); };
  for (const id of ["ours", "extra", "georgi"]) assert.deepEqual(all(id), ours, id);
  for (const id of ["neutrinos", "mirror", "patisalam", "ten"]) assert.deepEqual(all(id), [...ours, "l 0"].sort(), id);
  assert.deepEqual(inside("ours", "ℓ"), ["l 0", "l -6"], "the neutrino is the upper one");
  assert.deepEqual(inside("ours", "q"), ["q 4", "q 4", "q 4", "q -2", "q -2", "q -2"], "three colours side by side");
  assert.deepEqual(inside("ours", "H"), ["l 6", "l 0"]);
  assert.deepEqual(inside("georgi", "H"), ["q -2", "q -2", "q -2", "l 6", "l 0"], "the Higgs field is in it");
  // With five colours a proton is three u and two d, and still has the charge of an electron the other way.
  assert.deepEqual(["q", "ℓ"].map((id) => { const j = U.judge(U.universe("five")); return statesOf(j.fields.find((f) => f.id === id), j.forces); }).map((all) => (all.length > 2 ? 3 * all[0].Q + 2 * all[5].Q : -all[1].Q).toFixed(3)), ["1.000", "1.000"]);
});
test("in every representation the electric charges of SU(4), SU(5) and SO(10) add up to 0, and all states are there", () => {
  for (const [id, force, reps] of [["patisalam", "four", ["4", "4bar", "6", "10", "15"]], ["georgi", "one", ["5", "5bar", "10", "10bar", "15", "24"]], ["ten", "one", ["10", "16", "16bar"]]]) {
    for (const rep of reps) {
      const j = U.judge(U.add(U.universe(id), { [force]: rep }).universe);
      const f = j.fields.find((it) => it.id === "ψ₁");
      const states = statesOf(f, j.forces);
      assert.equal(states.length, f.dim, `${id} ${rep}`);
      near(states.reduce((s, { Q }) => s + Q, 0), 0, 1e-9, `${id} ${rep}`);
    }
  }
});
test("what a scheme can't tell stays grey", () => {
  const { matter, carriers, steps, bar } = themes.dark;
  const hues = (colours, u, field) => { const frame = U.judge(u); const it = huesOf({ params: { colours, show: "balance" }, frame, theme: themes.dark }); return it.states(frame.fields.find((f) => f.id === field)); };
  const ours = U.universe("ours");
  assert.deepEqual(hues("particles", ours, "ℓ"), [matter[2], matter[1]]);
  assert.deepEqual(hues("particles", ours, "H"), [carriers[3], carriers[3]]);
  assert.deepEqual(hues("charge", ours, "q"), [...Array(3).fill(steps[1]), ...Array(3).fill(steps[0])]);
  assert.deepEqual(hues("charge", ours, "ℓ"), [bar, steps[2]]);
  assert.equal(hues("particles", U.change(ours, "eᶜ", { Y: "5/6" }), "eᶜ"), null, "no lepton of ours");
  assert.deepEqual(hues("charge", U.change(ours, "eᶜ", { Y: "5/6" }), "eᶜ"), [steps[2]]);
  assert.equal(hues("charge", U.removeForce(ours, "Y"), "q"), null, "no electric charge without hypercharge");
  assert.deepEqual(hues("particles", U.removeForce(ours, "Y"), "q"), Array(6).fill(matter[0]));
  const more = U.addForce(ours, "SU(3)");
  assert.equal(hues("particles", U.change(more.universe, "eᶜ", { [more.name]: "3" }), "eᶜ"), null, "a force of which nothing is known");
  // A weak triplet without hypercharge has the charges of leptons, and is none. Nor is what our lepton doublet would be at another charge, nor something in two doublets.
  const triplet = U.add(ours, { weak: "3" }).universe;
  assert.deepEqual([hues("particles", triplet, "ψ₁"), hues("charge", triplet, "ψ₁")], [null, [steps[2], bar, steps[2]]]);
  assert.equal(hues("particles", U.change(ours, "ℓ", { Y: "3/2" }), "ℓ"), null);
  assert.equal(hues("particles", U.add(U.universe("mirror"), { L: "2", R: "2" }).universe, "ψ₁"), null);
  assert.equal(hues("particles", U.add(U.universe("georgi"), { one: "24" }).universe, "ψ₁"), null);
  // Next to nothing is not nothing.
  const tiny = U.change(ours, "eᶜ", { Y: "1/1000000000000" });
  assert.deepEqual([hues("particles", tiny, "eᶜ"), hues("charge", tiny, "eᶜ")], [null, [steps[0]]]);
  assert.equal(huesOf({ params: { colours: "plain", show: "balance" }, frame: U.judge(ours), theme: themes.dark }), null);
});
test("a scheme shows in every picture and both styles with its key, and only then is there a colour", () => {
  for (const [colours] of SCHEMES) for (const theme of Object.values(themes)) for (const show of ["balance", "forces", "lagrangian"]) for (const id of ["ours", "patisalam", "extra", "empty"]) for (const [w, h] of [[1100, 640], [360, 520]]) {
    const it = make({ universe: id, colours, show });
    it.seek(30);
    const state = { frame: it.frame, params: it.params, t: 30, w, h, theme, keep: {}, hands: true, still: false, head: 0, room: 0, ratio: 1 };
    const c = new Recorder("t");
    demo.pictures.stage.still(c, state);
    const svg = c.svg(w, h, { title: "t", paper: theme.paper });
    const what = `${colours}, ${theme.name}, ${show}, ${id}, ${w} wide`;
    const here = [...theme.matter, ...theme.carriers, ...theme.steps].filter((hue) => svg.includes(hue));
    const key = huesOf(state)?.key ?? [];
    if (!key.length) { assert.deepEqual(here, [], what); assert.equal(keyHigh(state), 0, what); continue; }
    for (const [hue, name] of key) assert.ok(svg.includes(hue) && svg.includes(`>${name}<`), `${what}: ${name}`);
    for (const hue of here) assert.ok(key.some(([it]) => it === hue), `${what}: a colour without a word`);
    if (id !== "empty") assert.ok(here.some((hue) => svg.split(hue).length > 2), `${what}: only the key has a colour`);
    assert.ok(keyHigh(state) < 0.16 * h, what);
  }
});

test("in a small picture the key gives way, and what is left is as large as without colours", () => {
  for (const [colours] of SCHEMES.slice(1)) for (const show of ["balance", "forces", "lagrangian"]) for (const [w, h] of [[120, 120], [240, 135], [320, 120], [320, 180], [480, 270], [390, 300]]) {
    const small = (scheme) => { const it = make({ colours: scheme, show }); it.seek(30); return { frame: it.frame, params: it.params, t: 30, w, h, theme: themes.dark, keep: {}, hands: true, still: false, head: 0, room: 50, ratio: 1 }; };
    const [mine, bare] = [small(colours), small("plain")];
    const what = `${colours}, ${show}, ${w} × ${h}`;
    const high = keyHigh(mine);
    assert.ok(high === 0 || h - 50 - high >= 160, `${what}: ${high}`);
    if (!high) assert.deepEqual([layout(mine), charted(mine).size], [layout(bare), charted(bare).size], what);
    demo.pictures.stage.still(new Recorder("t"), mine);
  }
});

// --- through a page ------------------------------------------------------------------------------------------------------------------------
test("the controls on the site follow the universe and change it", async () => {
  parse('<!DOCTYPE html><div id="stage"></div><div id="own"></div>');
  const view = mount($("stage"), demo, { buttons: true });
  pass(0.5);
  await view.settled?.();
  demo.tools(view, $("own"));
  const own = $("own");
  own.querySelectorAll("details").forEach((d) => { d.open = true; (d.listeners.toggle ?? []).forEach((f) => f({})); });
  view.set({ top: 19 });
  pass(0.5);
  assert.match(own.textContent, /strong = weak.*equal at/s);
  view.set({ top: 10 });
  pass(0.5);
  assert.doesNotMatch(own.textContent, /equal at/, "the lines meet beyond the end of the chart");
  const press = (words) => { const b = [...own.querySelectorAll("button")].find((e) => e.textContent === words); assert.ok(b, `no button ${words}`); b.listeners.click.forEach((f) => f({ currentTarget: b, preventDefault() {} })); };
  press("Add a scalar");
  pass(0.5);
  assert.ok(view.shown.frame.universe.scalars["φ₁"]);
  assert.equal(view.shown.frame.picked, "φ₁");
  press("Take it out");
  pass(0.5);
  assert.equal(view.shown.frame.universe.scalars["φ₁"], undefined);
  press("Add a force");
  pass(0.5);
  assert.equal(view.shown.frame.universe.group.X, "U(1)");
  view.destroy();
  settle?.();
});
