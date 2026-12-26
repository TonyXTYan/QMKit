// The lab of universes: its presets against the theories that are checked elsewhere, what a hand can do to one, the words against the numbers, and the page with its controls.
//
//     node tests/js/demos/universe.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { $, parse, run as pass, settle } from "../page.mjs";
import * as U from "../../../demos/parts/universe.js";
import { anomalies, beta, run as flow, theory } from "../../../js/gauge.js";
import { charted, draw, hand, layout, places, scaled, written } from "../../../demos/parts/universe-view.js";
import { SCHEMES, huesOf, keyHigh, statesOf } from "../../../demos/parts/universe-colours.js";
import { DARK, GRAVITY, LARGE, axionMass, massiveEnd, reaches, sizeOf, weakness, withDark, withoutDark } from "../../../demos/parts/universe-dark.js";
import { about, arranged, forceFor, told } from "../../../demos/parts/universe-groups.js";
import * as C from "../../../demos/parts/clumping.js";
import { randomFrom } from "../../../demos/kit/run.js";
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
  for (const [colours] of SCHEMES) for (const theme of Object.values(themes)) for (const show of ["balance", "forces", "lagrangian", "groups", "galaxy"]) for (const id of ["ours", "patisalam", "extra", "empty"]) for (const [w, h] of [[1100, 640], [360, 520]]) {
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
test("in the galaxy dark matter has the hue that its particle has in the other pictures, and stars have another", () => {
  const theme = themes.dark;
  for (const dark of ["triplet", "doublet", "sterile", "axion", "portal", "hidden"]) {
    const hues = (colours, show, more) => { const it = make({ dark, colours, show, ...more }); it.seek(30); return [huesOf({ params: it.params, frame: it.frame, theme }), it.frame]; };
    const [there, frame] = hues("particles", "balance");
    const own = there.states(frame.fields.find((f) => f.id === { axion: "a", portal: "S", sterile: "N" }[dark] || (!["axion", "portal", "sterile"].includes(dark) && f.id === "χ")));
    const [here] = hues("particles", "galaxy");
    if (here.dark) assert.ok(own.includes(here.dark), dark); else assert.equal(own, null, dark);
    assert.equal(here.shines, theme.matter[0]);
    for (const [colours] of SCHEMES.slice(1)) { const [it] = hues(colours, "galaxy"); assert.notEqual(it.shines, it.dark); assert.equal(it.key.length, 2); assert.equal(hues(colours, "galaxy", { gravity: "none" })[0].key.length, 1, "no halo without gravity"); }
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

// --- dark matter and gravity ------------------------------------------------------------------------------------------------------------------
test("each kind of dark matter comes into every universe that has room for it, tips nothing and goes again without a trace", () => {
  for (const id of Object.keys(U.UNIVERSES)) for (const which of Object.keys(DARK)) {
    const before = U.universe(id);
    const { universe, missing } = withDark(before, which);
    if (missing) { assert.deepEqual(universe, before); assert.ok(id !== "ours", `${which} belongs to ours: ${missing}`); continue; }
    const [was, now] = [U.judge(before), U.judge(universe)];
    assert.equal(now.free, was.free, `${id}, ${which}`);
    for (const c of was.conditions) if (c.kind !== "global") assert.equal(now.conditions.find((it) => it.id === c.id).sum, c.sum, `${id}, ${which}: ${c.id}`);
    assert.deepEqual(plain(withoutDark(universe)), plain(before), `${id}, ${which}`);
    if (id === "ours" && which !== "none") assert.ok(now.fields.some((f) => ["could", "hardly"].includes(f.dark.grade)), which);
  }
});
test("a kind of dark matter that goes takes only itself along, and what a hand called the same stays", () => {
  const mine = U.add(U.universe("ours"), { Y: "1", copies: 3 }, { id: "N" }).universe;
  const { universe, missing } = withDark(mine, "sterile");
  assert.deepEqual([universe, missing], [mine, "this universe has another N already"]);
  assert.equal(withoutDark(universe), mine);
  const kept = U.opened(U.file(withDark(U.universe("ours"), "hidden").universe));
  assert.deepEqual(plain(withoutDark(kept).group), { colour: "SU(3)", weak: "SU(2)", Y: "U(1)" }, "a file knows what was put in");
  const again = U.add(U.remove(withDark(U.universe("ours"), "sterile").universe, "N"), { Y: "1" }, { id: "N" }).universe;
  assert.ok(withoutDark(again).fermions.N, "taken out by hand, it is no longer the lab's");
});
test("a mass joins a field to one that is its mirror image, and never to its like", () => {
  const masses = (u) => U.lagrangian(U.judge(u)).map((l) => l.math).filter((m) => / m \(/u.test(m));
  const pair = withDark(U.universe("ours"), "doublet").universe;
  assert.deepEqual(masses(pair), ["− m (χ χᶜ + h.c.)"]);
  assert.deepEqual(masses(U.removeForce(pair, "Y")), ["− m (χ χᶜ + h.c.)"], "without its charge a doublet is its own mirror image but for a sign, so one alone has no mass");
  assert.deepEqual(masses(withDark(U.universe("ours"), "triplet").universe), ["− ½ m (χ χ + h.c.)"]);
  const four = { ...U.universe("ours"), fermions: { a: { colour: "3", mass: 5 }, b: { colour: "3", mass: 5 }, c: { colour: "3bar", mass: 5 }, d: { colour: "3bar", mass: 5 } } };
  assert.deepEqual(masses(four), ["− m (a c + h.c.)", "− m (b d + h.c.)"]);
  const two = { ...four, fermions: { a: { colour: "3", copies: 2, mass: 5 }, c: { colour: "3bar", mass: 5 }, d: { colour: "3bar", mass: 5 } } };
  assert.deepEqual(masses(two), ["− m (a_1 c + a_2 d + h.c.)"]);
  const weak = (fermions) => masses(U.opened(JSON.stringify({ group: { weak: "SU(2)" }, fermions })));
  assert.deepEqual(weak({ p: { weak: "2", copies: 2, mass: 100 } }), ["− m (p_1 p_2 + h.c.)"]);
  assert.deepEqual(weak({ p: { weak: "2", mass: 100 }, "ψ₁": { weak: "2", copies: 3, mass: 100 } }), ["− m (p (ψ₁)_1 + (ψ₁)_2 (ψ₁)_3 + h.c.)"]);
  assert.deepEqual(weak({ p: { weak: "2", copies: 12, mass: 100 } }), ["− m (p_1 p_2 + p_3 p_4 + … + p_{11} p_{12} + h.c.)"]);
  assert.throws(() => weak({ p: { weak: "4", mass: 100 } }), /can't have that mass/);
  assert.equal(U.judge(U.opened(JSON.stringify({ group: { weak: "SU(2)" }, fermions: { p: { weak: "4" } } }))).free, true, "four states under SU(2) tip nothing");
});
test("only the lab's own axion meets the gluons, and only while its heavy quarks are there", () => {
  const meets = (u) => U.lagrangian(U.judge(u)).some((l) => l.math.includes("a/f_a"));
  assert.ok(!meets(U.opened(JSON.stringify({ group: { colour: "SU(3)" }, scalars: { a: { real: true, mass: 100 } } }))), "a scalar that is called a");
  const mine = withDark(U.universe("ours"), "axion").universe;
  assert.ok(meets(mine) && meets(U.opened(U.file(mine))));
  for (const id of ["Q", "Qᶜ", "a"]) assert.ok(!meets(U.remove(mine, id)), id);
  assert.ok(!meets(withoutDark(mine)));
});
test("a charge that is nearly 0 is not 0, so what has it isn't dark", () => {
  const j = U.judge(U.opened(JSON.stringify({ group: { Q: "U(1)" }, fermions: { x: { Q: "1/10000000000000" }, y: { Q: "-1/10000000000000" }, z: {} } })));
  assert.deepEqual(j.fields.map((f) => f.dark?.grade), ["hardly", "hardly", "could"]);
});
test("dark is what has no electric charge and no colour, and nothing that we know is", () => {
  const grade = (spec, scalar = false) => { const { universe, id } = U.add(U.universe("ours"), spec, { scalar }); return U.judge(universe).fields.find((f) => f.id === id).dark.grade; };
  for (const f of U.judge(U.universe("ours")).fields) assert.equal(f.dark.grade, "no", f.id);
  // [representation of the weak force, hypercharge]: T₃ + Y is 0 for one of the states only if Y is one of its T₃.
  for (const [weak, Y, is] of [["1", "0", "could"], ["1", "1", "no"], ["1", "1/6", "no"], ["2", "1/6", "no"], ["2", "3/2", "no"], ["2", "1/2", "hardly"], ["3", "0", "could"], ["3", "1", "hardly"], ["3", "2", "no"], ["3", "1/2", "no"], ["4", "1/2", null], ["5", "0", null]]) {
    if (is) assert.equal(grade({ weak, Y }), is, `${weak}, ${Y}`);
    if (Number(weak) < 4) assert.equal(grade({ colour: "3", weak, Y }), "no", "nothing with a colour");
  }
  assert.equal(grade({}, true), "could");
  assert.deepEqual(U.judge(U.removeForce(U.universe("ours"), "Y")).fields.map((f) => f.dark), Array(6).fill(null), "without electric charge nobody can say");
  const extra = U.judge(U.universe("neutrinos")).fields;
  assert.equal(extra.find((f) => f.id === "νᶜ").dark.grade, "could", "it feels nothing of ours");
});
test("a mass of its own bends a line where it starts to count, and goes where the symmetry no longer allows it", () => {
  const { universe: u } = withDark(U.universe("ours"), "triplet");
  const weak = U.judge(u).forces.find((f) => f.name === "weak");
  assert.deepEqual([weak.b, weak.later], ["−19/6", { b: "−11/6", from: "2.86 TeV" }]);
  assert.equal(U.change(u, "χ", { Y: "1" }).fermions.χ.mass, undefined);
  assert.equal(U.change(u, "χ", { copies: 2 }).fermions.χ.mass, 2860);
  const pair = withDark(U.universe("ours"), "doublet").universe;
  assert.equal(U.remove(pair, "χ").fermions.χᶜ.mass, undefined, "one of a pair can't have it alone");
  assert.equal(U.families(pair, 1, 4).fermions.χ.copies, undefined, "no part of a family");
  // Through the lab: chosen after a hand has changed the universe, and changed again.
  const it = make();
  it.act("move", "eᶜ", "Y", "7/6");
  for (const dark of ["axion", "hidden", "none"]) it.set({ dark });
  assert.deepEqual([Object.keys(it.frame.universe.fermions).join(), Object.keys(it.frame.universe.group).join(), it.frame.universe.fermions.eᶜ.Y], ["q,uᶜ,dᶜ,ℓ,eᶜ", "colour,weak,Y", "7/6"]);
  const none = make({ universe: "georgi", dark: "triplet" });
  none.seek(20);
  assert.match(demo.tell(none.frame, none.params).story, /can't be here: it needs our weak force/);
});
test("gravity grows with the square of the energy, and in more dimensions as published", () => {
  near(weakness("einstein", 3), (1.22089e19 / 1e3) ** 2, 1e22);
  near(weakness("einstein", 17) / weakness("einstein", 18), 100, 1e-9);
  near(reaches("einstein", 1), Math.log10(1.22089e19), 1e-9);
  // ATLAS gives 3.8 µm as the largest radius of two extra dimensions for its limit of 11.2 TeV (Particle Data Group, 2026).
  near(sizeOf(2) * 1.97327e-16, 3.8e-6, 0.05e-6, "R, in metres");
  for (let n = 2; n <= 6; n++) {
    assert.ok(reaches("extra", 1, n) > Math.log10(LARGE[n]) && reaches("extra", 1, n) < Math.log10(2 * LARGE[n]), `strong near its own scale for ${n}`);
    near(Math.log10(weakness("extra", 3, n) / weakness("extra", 4, n)), n + 2, 1e-6, "it grows as E to the n + 2");
  }
  // A scalar field pulls at what is at rest and not at what is fast, so for the same measured G its line is above Einstein's, by 1/(2ω + 3).
  near((weakness("scalar", 18) / weakness("einstein", 18) - 1) * 280003, 1, 1e-6);
  near(massiveEnd(), 9.65e-16, 1e-18);
  near(axionMass(1e12), 5.7e-15, 1e-27);
  for (const which of ["none", "massive", "mond"]) assert.equal(weakness(which, 10), null);
});
test("without gravity its scales are gone and no others, and each theory of gravity has its lines and its words", () => {
  for (const id of Object.keys(U.UNIVERSES)) {
    const [has, not] = ["einstein", "none"].map((gravity) => U.judge(U.universe(id), { gravity }));
    assert.deepEqual(plain(not.conditions), plain(has.conditions.filter((c) => c.kind !== "gravity")), id);
  }
  const u = U.universe("ours");
  u.fermions = { a: { Y: "3" }, b: { Y: "4" }, c: { Y: "5" }, d: { Y: "-6" } }; // 27 + 64 + 125 = 216, and 3 + 4 + 5 is not 6
  assert.deepEqual([U.judge(u).free, U.judge(u, { gravity: "none" }).free], [false, true], "only gravity forbids it");
  for (const gravity of Object.keys(GRAVITY)) for (const dimensions of [2, 5]) {
    const j = U.judge(U.universe("ours"), { gravity, dimensions });
    assert.equal(j.gravity.points === null, !GRAVITY[gravity].chart);
    assert.ok(GRAVITY[gravity].chart || gravity === "none" || j.gravity.why);
    const text = U.latex(j);
    assert.doesNotMatch(text, /[^\x20-\x7e\n]/u, gravity);
    for (const [open, close] of ["{}", "()"]) assert.equal(text.split(open).length, text.split(close).length, `${gravity}: ${text}`);
  }
});

// --- all symmetry groups -------------------------------------------------------------------------------------------------------------------------
test("the chart has every simple group with up to eight charges once, with its bosons, and says which are the same", () => {
  const state = { frame: { ...U.judge(U.universe("ours")), group: null }, w: 1000, h: 700, hands: true };
  const names = arranged(state).cells.map((c) => c.name);
  assert.equal(new Set(names).size, names.length);
  const real = names.filter((n) => !about(n).same);
  assert.equal(real.length, 32); // U(1), then 8 of SU, 6 of SO(odd), 7 of Sp, 5 of SO(even) and five more
  const key = (n) => { const { nodes, bonds } = about(n); return JSON.stringify([nodes.length, about(n).bosons, nodes.reduce((s, v) => s + v, 0), bonds.length]); };
  assert.equal(new Set(real.map(key)).size, real.length, "no two of them alike");
  const n = (name) => Number(name.match(/\d+/u)[0]);
  for (const name of real) {
    const { bosons, nodes, bonds, rank } = about(name);
    const known = name.startsWith("SU") ? n(name) ** 2 - 1 : name.startsWith("SO") ? (n(name) * (n(name) - 1)) / 2 : name.startsWith("Sp") ? (n(name) * (n(name) + 1)) / 2 : { "U(1)": 1, G2: 14, F4: 52, E6: 78, E7: 133, E8: 248 }[name];
    assert.equal(bosons, known, name);
    if (name !== "U(1)") assert.deepEqual([nodes.length, bonds.length], [rank, rank - 1], `${name}: a tree`);
  }
  assert.deepEqual(names.filter((it) => about(it).chiral && !about(it).same), ["U(1)", "SU(3)", "SU(4)", "SU(5)", "SU(6)", "SU(7)", "SU(8)", "SU(9)", "SO(10)", "SO(14)", "E6"]);
  for (const name of names) {
    assert.ok(told(name).length > 40, name);
    const { same: other } = about(name);
    const kind = forceFor(name);
    if (kind) { const u = U.addForce(U.universe("ours"), kind).universe; assert.ok(U.judge(u).forces.length === 4, name); }
    if (other && kind && kind !== "U(1)") assert.equal(plain(U.judge(U.addForce(U.universe("empty"), name).universe).forces.find((f) => f.name === "A").bosons), about(kind).bosons, `${name} is ${other}`);
  }
});
test("a hand and the keys pick a group and add it as a force", () => {
  for (const size of [[960, 640], [390, 540]]) {
    const b = bench({ show: "groups" }, size);
    const { cells } = arranged(b.state());
    const [x, y, w, h] = cells.find((c) => c.name === "SO(6)").box;
    b.drag([x + w / 2, y + h / 2], [x + w / 2, y + h / 2]);
    assert.equal(b.it.frame.group, "SO(6)");
    assert.match(demo.tell(b.it.frame, b.it.params).story, /SO\(6\) and SU\(4\) are one symmetry/);
    const [bx, by, bw, bh] = arranged(b.state()).button;
    b.drag([bx + bw / 2, by + bh / 2], [bx + bw / 2, by + bh / 2]);
    assert.equal(b.it.frame.universe.group.A, "SU(4)");
    const key = (k) => hand.key(k, b.state(), b.view);
    for (const k of ["ArrowDown", "ArrowLeft", "Enter"]) key(k); // from SO(6) to the row below, where the third place is empty
    assert.ok(Object.keys(b.it.frame.universe.group).length <= 5);
    key("Escape");
    assert.equal(b.it.frame.group, null);
  }
});

// --- matter that clumps ----------------------------------------------------------------------------------------------------------------------------
test("the age of the universe, and of the moment when light let the gas go, are those of Planck's cosmos", () => {
  near(C.age(C.kind(true), 1), 13.79, 0.02);
  near(C.age(C.kind(true), C.FREE) * 1e6, 372, 4);
  near(Math.log10(1 / C.EQUAL), Math.log10(3400), 0.005);
});
test("faint ripples grow as they should", () => {
  // Without gas, light and dark matter: 1 + 3a/2a₌, as tests/symbolic/universe-dark.py derives.
  const only = { dark: 1, gas: 0, light: 1e-3, empty: 0 };
  const y = (a) => 1 + (1.5 * a) / 1e-3;
  const from = 1e-5;
  near(C.grown(only, { from, to: 0.9, dark: [y(from), y(from) - 1] }).dark[0] / y(0.9), 1, 2e-3);
  // The strongest ripples of a universe without dark matter, for each unit of ln k: the program CAMB gives 0.005 for them, and they have to stay far below 1.
  let most = 0;
  for (let k = 0.004; k < 2; k *= 1.02) { const s = C.swinging(k); most = Math.max(most, C.COSMOS.first * (k / 0.05) ** (C.COSMOS.tilt - 1) * C.grown(C.kind(false), { from: C.FREE, gas: [s.ripple, s.growth] }, 0.05).gas[0] ** 2); }
  assert.ok(most > 0.004 && most < 0.012, `${most}`);
  // And of ours, against CAMB: Δ² at these wavenumbers in 1/Mpc.
  for (const [k, want] of [[0.063, 0.2642], [0.126, 0.7365], [0.25, 1.56], [0.5, 2.855]]) near(C.strengthNow(k) / want, 1, 0.1, `k = ${k}`);
});
test("particles on the mesh follow the same growth while they are faint, and keep their momentum", () => {
  const n = 64;
  const it = new C.Clumping(randomFrom(2), { n });
  // Fainter by a thousand, so that nothing closes in: one lattice wave after the other keeps to the sums above.
  const { cloud } = it.with.clouds[0];
  for (const [p, axis] of [[cloud.x, 0], [cloud.y, 1]]) for (let i = 0; i < n * n; i++) { const home = ((axis ? Math.floor(i / n) : i % n) + 1) / n; const d = p[i] - home; p[i] = home + 1e-3 * (d - Math.round(d)); }
  for (const v of [cloud.u, cloud.v]) for (let i = 0; i < n * n; i++) v[i] *= 1e-3;
  const wave = (c) => { const m = new Float64Array(n * n); c.onto(m, n, 1); let [a, b] = [0, 0]; for (let j = 0; j < n; j++) for (let k = 0; k < n; k++) { a += m[j * n + k] * Math.cos((2 * Math.PI * k) / n); b += m[j * n + k] * Math.sin((2 * Math.PI * k) / n); } return Math.hypot(a, b); };
  const first = wave(cloud);
  it.to(1);
  const y = 1; // light and matter weigh the same at the start
  const grew = C.grown(C.kind(true), { from: C.EQUAL, dark: [1 + 1.5 * y, 1.5 * y] });
  near(wave(cloud) / first / (grew.dark[0] / 2.5), 1, 0.005, "dark matter");
  near(wave(it.with.clouds[1].cloud) / first / (grew.gas[0] / 2.5), 1, 0.005, "gas");
  const drift = (c) => Math.hypot(c.u.reduce((s, v) => s + v, 0), c.v.reduce((s, v) => s + v, 0)) / c.u.reduce((s, v) => s + Math.abs(v), 0);
  assert.ok(drift(it.with.clouds[1].cloud) < 1e-9, "nothing pushes itself along");
});
test("the gas doesn't move before light lets it go, and then its sums don't depend on the steps", () => {
  const it = new C.Clumping(randomFrom(3), { n: 32 }).with;
  const gas = it.clouds[1].cloud;
  const steps = 20;
  for (let i = 0, du = Math.log(C.FREE / it.a) / steps; i < steps; i++) it.step(du);
  near(it.a, C.FREE, 1e-12);
  assert.ok(gas.u.every((v) => v === 0) && gas.v.every((v) => v === 0), "not even half a push");
  it.step(0.01);
  assert.ok(gas.u.some((v) => v !== 0), "and then it falls");
  const [coarse, fine] = [0.002, 0.0005].map((step) => C.grown(C.kind(true), { from: C.EQUAL, dark: [2.5, 1.5] }, step).gas[0]);
  near(coarse / fine, 1, 1e-9);
});
test("the lines of the Lagrangian stand in two columns where they would be too small in one, and each is where a hand finds it", () => {
  const it = run("universe", { universe: "unseen", dark: "triplet", show: "lagrangian" });
  it.seek(20);
  for (const [w, h, columns] of [[803, 560, 2], [1100, 640, 1], [390, 560, 1]]) {
    const state = { frame: it.frame, params: it.params, t: 20, w, h, theme: themes.dark, keep: {}, hands: true, still: false, head: 50, room: 46, ratio: 1 };
    const c = new Recorder("t");
    draw(c, state);
    const { lines, size } = written(c, state);
    assert.equal(new Set(lines.map((l) => l.box[0])).size, columns, `${w} by ${h}`);
    if (columns === 2) assert.ok(size > 13, String(size));
    for (const { box: [x, y, a, b] } of lines) assert.ok(x >= 0 && y >= 50 && x + a <= w && y + b <= h - 46, `${w} by ${h}`);
    for (const l of lines.filter((l) => l.field)) {
      let picked;
      hand.down({ x: l.box[0] + 60, y: l.box[1] + l.box[3] / 2 }, state, { playing: true, act: (...what) => { picked = what; } });
      assert.deepEqual(picked, ["pick", l.field]);
    }
  }
});
test("with dark matter there are clumps today and without hardly a ripple, for any sky, and however time is cut", () => {
  for (const seed of [1, 2, 3]) {
    const it = run("universe", { show: "clumping" }, { seed });
    it.seek(C.FILM);
    const { rough, a, seen } = it.frame.clumps;
    near(a, 1, 1e-6);
    assert.ok(rough.gas > 2 && rough.bare < 0.1, JSON.stringify(rough));
    for (const mesh of Object.values(seen)) near(mesh.reduce((s, v) => s + v, 0) / mesh.length, 1, 1e-3, "no matter is lost");
    assert.match(demo.tell(it.frame, it.params).story, /^Today\. With dark matter/);
  }
  const [one, many] = [1, 40].map((parts) => { const it = run("universe", { show: "clumping" }, { seed: 4 }); for (let k = 1; k <= parts; k++) it.seek((6 * k) / parts); return it.frame.clumps; });
  assert.deepEqual(Array.from(one.seen.gas), Array.from(many.seen.gas));
});
