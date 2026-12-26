// Noughts and crosses with gates: the state against all 512 amplitudes, the rules, the players, and what a hand does on the board.
//
//     node tests/js/demos/gate-noughts.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle as watch } from "../page.mjs";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { Recorder, themeOf } from "../../../demos/kit/draw.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { GateNoughts, SHOW, WAIT, foretell, lay } from "../../../demos/gate-noughts.js";
import { ALL, GATES, LEAD, NAMES, RULES, all, allowed, arrows, boards, careful, careless, chances, fresh, gate, key, leads, lines, links, moves, ordinary, over, shared, spins, start, sure, takes, winner } from "../../../demos/parts/gate-rules.js";
import { SIX, SpinBall, vector } from "../../../demos/parts/spin-ball.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const pick = (list, random) => list[Math.floor(random() * list.length)];
const BOXES = [0, 1, 2, 3, 4, 5, 6, 7, 8];

// --- all 512 amplitudes, [re, im] by a number whose bit a is 1 where box a is down ---------------------------------------------------------------
/** exp(−i angle/2 axis·σ), written out. */
function rotation([x, y, z], angle) {
  const [c, s] = [Math.cos(angle / 2), Math.sin(angle / 2)];
  return [[[c, -s * z], [-s * y, -s * x]], [[s * y, -s * x], [c, s * z]]];
}
const times = ([a, b], [c, d]) => [a * c - b * d, a * d + b * c];
const plus = ([a, b], [c, d]) => [a + c, b + d];
function apply(psi, m, a) {
  return psi.map((v, q) => {
    const row = (q >> a) & 1;
    return plus(times(m[row][0], psi[q & ~(1 << a)]), times(m[row][1], psi[q | (1 << a)]));
  });
}
const flip = (psi, a, b) => psi.map((v, q) => ((q >> a) & 1 ? psi[q ^ (1 << b)] : v));
const PAULI = [null, [[[0, 0], [1, 0]], [[1, 0], [0, 0]]], [[[0, 0], [0, -1]], [[0, 1], [0, 0]]], [[[1, 0], [0, 0]], [[0, 0], [-1, 0]]]];
const inner = (p, q) => p.reduce((sum, [a, b], i) => sum + a * q[i][0] + b * q[i][1], 0);
/** The mean of X, Y or Z in some boxes: `[[box, axis], …]`. */
const average = (psi, its) => inner(psi, its.reduce((v, [a, axis]) => apply(v, PAULI[axis], a), psi));
function begin(its) {
  let psi = Array.from({ length: 512 }, (_, q) => [q ? 0 : 1, 0]);
  its.forEach(([axis, sign], a) => {
    // From up to the arrow: about y to x, about x to y.
    if (axis === 1) psi = apply(psi, rotation([0, 1, 0], (sign * Math.PI) / 2), a);
    else if (axis === 2) psi = apply(psi, rotation([1, 0, 0], (-sign * Math.PI) / 2), a);
    else if (sign < 0) psi = apply(psi, rotation([1, 0, 0], Math.PI), a);
  });
  return psi;
}
const norm = ([a, b]) => a * a + b * b;
function look(psi, a, out) {
  const p = psi.reduce((sum, v, q) => sum + (((q >> a) & 1) === out ? norm(v) : 0), 0);
  return { p, psi: psi.map(([x, y], q) => (((q >> a) & 1) === out ? [x / Math.sqrt(p), y / Math.sqrt(p)] : [0, 0])) };
}
/** Entropy of one or two boxes in bits, from the purity: for these states the spectrum is flat. */
function entropy(psi, its) {
  let sum = 0;
  for (let i = 0; i < 4 ** its.length; i++) sum += average(psi, its.map((a, k) => [a, Math.floor(i / 4 ** k) % 4]).filter(([, axis]) => axis)) ** 2;
  return -Math.log2(sum / 2 ** its.length);
}

test("every gate, collapse, chance, arrow and link is that of all 512 amplitudes", () => {
  const random = randomFrom(1);
  let [entangled, collapses] = [0, 0];
  const played = new Set();
  for (let g = 0; g < 10; g++) {
    const rules = g % 2 ? RULES.two : RULES.free;
    let position = start(random);
    let psi = begin(arrows(position.t));
    for (let k = 0; k < 24 && !over(position); k++) {
      const move = careless(position, rules, random);
      const { gate: name, a, b } = move;
      played.add(name);
      const box = b ?? a;
      if (name === "cnot") psi = flip(psi, a, b);
      else if (name !== "measure") psi = apply(psi, rotation(GATES[name].axis, GATES[name].turn), a);
      const its = leads(position, rules, move);
      const next = pick(its, random)[1];
      if (next.locked !== position.locked) {
        collapses++;
        const out = (next.down >> box) & 1;
        const seen = look(psi, box, out);
        near(seen.p, its.length > 1 ? 0.5 : 1, 1e-9, "a chance");
        psi = seen.psi;
      }
      position = next;
      const own = arrows(position.t);
      for (const s of BOXES) {
        const mean = [1, 2, 3].map((axis) => average(psi, [[s, axis]]));
        assert.deepEqual(mean.map((v) => Math.round(v) || 0), own[s] ? [1, 2, 3].map((axis) => (axis === own[s][0] ? own[s][1] : 0)) : [0, 0, 0], `the arrow of box ${s} after ${name}`);
        assert.equal(sure(position.t, s), Math.round(mean[2]) || 0);
      }
      entangled += own.includes(null);
      // The chance of each board, and with that who would win.
      const { base, ways } = boards(position.t);
      const all = new Set([base]);
      for (const w of ways) for (const v of [...all]) all.add(v ^ w);
      assert.equal(all.size, 2 ** ways.length);
      psi.forEach((v, q) => near(norm(v), all.has(q) ? 1 / all.size : 0, 1e-9, "a board"));
      if (winner(position)) continue;
      const [x, o] = chances(position);
      near(x, psi.reduce((sum, v, q) => sum + (LEAD[q] > 0 ? norm(v) : 0), 0), 1e-9, "crosses");
      near(o, psi.reduce((sum, v, q) => sum + (LEAD[q] < 0 ? norm(v) : 0), 0), 1e-9, "noughts");
      // What two boxes share, for some of them.
      if (k % 4) continue;
      const joined = links(position.t);
      for (let i = 0; i < 6; i++) {
        const [p, q] = [Math.floor(4 * random()), 4 + Math.floor(5 * random())];
        const both = entropy(psi, [p, q]);
        near(shared(position.t, (1 << p) | (1 << q)), both, 1e-6, "bits of two");
        near(shared(position.t, 1 << p), entropy(psi, [p]), 1e-6, "bits of one");
        const link = joined.find((l) => l[0] === p && l[1] === q);
        if (entropy(psi, [p]) + entropy(psi, [q]) - both > 0.5) assert.equal(link[2], Math.round(average(psi, [[p, 3], [q, 3]])) || 0, "alike or not");
      }
    }
  }
  assert.ok(entangled > 30 && collapses > 30, `${entangled} ${collapses}`);
  assert.equal(played.size, NAMES.length, "every gate was played");
});
test("entangled boxes are always joined, also where no two of them share anything", () => {
  const random = randomFrom(2);
  for (let g = 0; g < 60; g++) {
    let position = start(random);
    for (let k = 0; k < 20 && !over(position); k++) {
      position = pick(leads(position, RULES.free, careless(position, RULES.free, random)), random)[1];
      const group = [...BOXES];
      for (const [a, b] of links(position.t)) {
        const [p, q] = [group[a], group[b]];
        group.forEach((v, i) => v === q && (group[i] = p));
      }
      const own = arrows(position.t);
      for (const p of new Set(group)) {
        const set = BOXES.filter((a) => group[a] === p);
        assert.equal(shared(position.t, set.reduce((m, a) => m | (1 << a), 0)), 0, "a group shares nothing with the rest");
        assert.equal(set.length === 1, own[set[0]] !== null);
      }
    }
  }
});
test("gates undo each other, and the text of a state is the same where the state is", () => {
  const random = randomFrom(3);
  const same = (p, q) => assert.equal(key(fresh(p), RULES.two), key(fresh(q), RULES.two));
  for (let g = 0; g < 200; g++) {
    let { t } = start(random);
    for (let k = 0; k < 8; k++) t = gate(t, pick(NAMES.slice(0, -1), random), 3, 5);
    for (const [one, other] of [["x", "x"], ["y", "y"], ["z", "z"], ["h", "h"], ["xp", "xm"], ["yp", "ym"], ["zp", "zm"], ["cnot", "cnot"]]) same(gate(gate(t, one, 3, 5), other, 3, 5), t);
    same(gate(gate(gate(t, "h", 3), "z", 3), "h", 3), gate(t, "x", 3));
    same(gate(gate(t, "xp", 3), "xp", 3), gate(t, "x", 3));
    same(gate(gate(t, "x", 3), "z", 3), gate(t, "y", 3));
  }
});

// --- the rules ------------------------------------------------------------------------------------------------------------------------
const up = [3, 1];
const down = [3, -1];
const level = [1, 1];
const locked = (position, its) => Object.entries(its).reduce((it, [a, o]) => ({ ...it, locked: it.locked | (1 << a), down: it.down | (o << a) }), position);
const board = (its, turn = 0) => fresh(spins(its), turn);
test("on the free level nobody plays straight back, but on the last open box", () => {
  const it = board([level, level, up, level, level, level, level, level, level]);
  const after = leads(it, RULES.free, { gate: "cnot", a: 0, b: 2 })[0][1];
  assert.deepEqual([after.last, after.turn, after.count[2], after.count[0]], [2, 1, 1, 0]);
  assert.equal(allowed(after, RULES.free, { gate: "h", a: 2 }), false);
  assert.equal(allowed(after, RULES.free, { gate: "measure", a: 2 }), false);
  assert.equal(allowed(after, RULES.free, { gate: "cnot", a: 0, b: 2 }), false);
  assert.equal(allowed(after, RULES.free, { gate: "cnot", a: 2, b: 0 }), true, "it can still decide");
  assert.equal(allowed(after, { ...RULES.free, back: true }, { gate: "h", a: 2 }), true);
  const last = { ...locked(it, { 0: 0, 1: 1, 3: 1, 4: 0, 5: 0, 6: 0, 7: 0, 8: 1 }), last: 2 };
  assert.equal(winner(last), 0);
  assert.equal(allowed(last, RULES.free, { gate: "h", a: 2 }), true);
  assert.equal(allowed(last, RULES.free, { gate: "h", a: 0 }), false, "a locked box");
  for (const bad of [{ gate: "cnot", a: 2, b: 2 }, { gate: "cnot", a: 2 }, { gate: "t", a: 2 }, { gate: "h" }, { gate: "h", a: 9 }]) assert.equal(allowed(last, RULES.free, bad), false);
});
test("on the level of two gates the second closes a box, a control does not count, and each side measures once", () => {
  let it = board([up, level, up, up, up, up, up, up, up]);
  const go = (move, out = 0) => (it = leads(it, RULES.two, move)[out][1]);
  go({ gate: "x", a: 0 });
  go({ gate: "cnot", a: 0, b: 2 }); // 0 decides, and is down
  assert.deepEqual([it.locked, it.count[0], sure(it.t, 2)], [0, 1, -1]);
  go({ gate: "z", a: 0 });
  assert.deepEqual([it.locked, it.down], [1, 1], "a sure nought");
  go({ gate: "cnot", a: 1, b: 2 }, 1);
  assert.deepEqual([it.locked, (it.down >> 2) & 1], [5, 1]);
  assert.equal(sure(it.t, 1), 1, "1 was up where 2 stayed down");
  go({ gate: "measure", a: 1 });
  assert.equal(allowed(it, RULES.two, { gate: "measure", a: 3 }), true, "noughts have not measured");
  go({ gate: "measure", a: 3 });
  assert.equal(allowed(it, RULES.two, { gate: "measure", a: 4 }), false);
});
test("three locked in a line win, and where all are measured at once the side with more lines", () => {
  const it = board(BOXES.map(() => up));
  assert.equal(winner(locked(it, { 0: 0, 4: 0, 8: 0 })), 1);
  assert.equal(winner(locked(it, { 2: 1, 4: 1, 6: 1 })), -1);
  assert.equal(winner(locked(it, { 2: 1, 4: 0, 6: 1 })), 0);
  assert.equal(over(locked(it, { 0: 0, 4: 0 })), false);
  const both = all(board([up, up, up, down, down, down, up, down, up]), randomFrom(1));
  assert.deepEqual([both.locked, winner(both), lines(both).length, over(both)], [ALL, 0, 2, true]);
  assert.deepEqual(chances(board([up, up, up, down, up, down, down, down, up])), [1, 0], "two lines of crosses");
  // A Bell pair measured with the rest is found alike.
  const random = randomFrom(4);
  const pair = gate(board([level, up, up, up, up, up, up, up, up]).t, "cnot", 0, 1);
  let ones = 0;
  for (let i = 0; i < 400; i++) {
    const { down: found } = all(fresh(pair), random);
    assert.ok([0, 3].includes(found));
    ones += found > 0;
  }
  near(ones, 200, 40);
});

// --- the players ------------------------------------------------------------------------------------------------------------------------
test("a careful player takes a sure line and stops one, on either side", () => {
  const random = randomFrom(5);
  for (const turn of [0, 1]) {
    const [own, other] = turn ? [down, up] : [up, down];
    const base = [level, level, own, level, level, level, level, level, level];
    const near2 = locked(board(base.map((v, a) => (a < 2 ? own : v)), turn), { 0: turn, 1: turn });
    assert.deepEqual(careful(near2, RULES.free, random), { gate: "measure", a: 2 });
    assert.deepEqual(ordinary(near2, RULES.free, random), { gate: "measure", a: 2 });
    // The other side has two locked and a third that points its way.
    const danger = locked(board(base.map((v, a) => (a < 3 ? other : v)), turn), { 0: 1 - turn, 1: 1 - turn });
    for (const player of [careful, ordinary]) {
      const move = player(danger, RULES.free, random);
      const next = leads(danger, RULES.free, move)[0][1];
      assert.equal(move.b ?? move.a, 2);
      assert.notEqual(sure(next.t, 2), turn ? 1 : -1, "no longer a sure mark of the other side");
    }
  }
});
test("every player keeps to the rules, and a game of careless ones ends", () => {
  const random = randomFrom(6);
  for (const rules of [RULES.free, RULES.two, { closes: 4, meters: 0, back: true }]) {
    for (let g = 0; g < 4; g++) {
      let it = start(random, g % 2);
      let k = 0;
      for (; !over(it); k++) {
        assert.ok(k < 400, "it never ends");
        const player = k < 8 ? [careful, ordinary, careless][(k + g) % 3] : careless;
        const move = player(it, rules, random);
        assert.ok(allowed(it, rules, move) && moves(it, rules).some((m) => String(Object.values(m)) === String(Object.values(move))));
        it = pick(leads(it, rules, move), random)[1];
      }
    }
  }
});
test("who plays as if nothing were quantum never plays a CNOT, whatever is left", () => {
  assert.notEqual(ordinary(board(BOXES.map(() => up)), { closes: 2, meters: 0, back: true }, () => 0.75).gate, "cnot");
  const random = randomFrom(8);
  for (let g = 0; g < 120; g++) {
    const rules = [RULES.free, RULES.two, { closes: 3, meters: 0, back: true }][g % 3];
    let it = start(random);
    for (let k = 0; !over(it) && k < 100; k++) {
      const move = (it.turn === g % 2 ? ordinary : careless)(it, rules, random);
      assert.ok(allowed(it, rules, move) && (it.turn !== g % 2 || move.gate !== "cnot"));
      it = pick(leads(it, rules, move), random)[1];
    }
  }
});
test("to play the ordinary game loses on the level of two gates, and not on the free one", () => {
  const random = randomFrom(7);
  for (const [name, least, most] of [["free", 0.3, 0.8], ["two", 0, 0.4]]) {
    let [won, n] = [0, 0];
    for (; n < 60; n++) {
      let it = start(random);
      for (let k = 0; !over(it) && k < 100; k++) it = pick(leads(it, RULES[name], (it.turn === n % 2 ? ordinary : random() < 0.1 ? careless : careful)(it, RULES[name], random)), random)[1];
      won += winner(it) === (n % 2 ? -1 : 1) ? 1 : over(it) && winner(it) ? 0 : 0.5;
    }
    assert.ok(won / n > least && won / n < most, `${name}: ${won} of ${n}`);
  }
});

// --- the game with its clock ------------------------------------------------------------------------------------------------------------------
const own = defaults(run("gate-noughts").demo);
const game = (more = {}, seed = 1) => new GateNoughts({ ...own, ...more }, { random: randomFrom(seed) });
test("each show plays its script by the rules to a line, rests and starts over", () => {
  for (const [rules, won] of [["free", 1], ["two", -1]]) {
    const it = game({ rules }, 9);
    const n = SHOW[rules].moves.length;
    it.advance(n * WAIT.move + 0.01);
    assert.deepEqual([it.over, it.winner, it.past.length], [true, won, n]);
    assert.deepEqual(it.frame().points, [0, 0], "nobody has played");
    let position = fresh(spins(SHOW[rules].start));
    for (const [i, [name, a, b]] of SHOW[rules].moves.entries()) {
      const move = { gate: name, a, b };
      assert.ok(allowed(position, RULES[rules], move), `${name} on ${a}`);
      const its = leads(position, RULES[rules], move);
      position = its[its.length > 1 && SHOW[rules].out.includes(i) ? 1 : 0][1];
    }
    assert.equal(winner(position), won);
    it.advance(WAIT.over);
    assert.equal(it.past.length, 0);
    const still = run("gate-noughts", { rules }, { seed: 1 });
    still.seek(still.demo.still(still.params));
    assert.ok(still.frame.links.length >= (rules === "free" ? 2 : 1), "a still shows boxes that are entangled");
  }
});
test("a show keeps to the rules that are set", () => {
  for (const more of [{ meters: 0 }, { meters: 0, closes: 4 }, { closes: 3 }, { meters: 3 }]) {
    const it = game({ rules: "two", ...more }, 4);
    for (let k = 0; k < 40 && !it.over; k++) {
      const before = it.position;
      it.advance(WAIT.move);
      assert.ok(allowed(before, it.rules, it.last), `${JSON.stringify(more)}: ${it.last.gate}`);
      assert.ok(Math.max(...it.position.used) <= it.rules.meters);
    }
    assert.ok(it.over);
  }
});
test("a hand plays, the computer answers after a while, and a step back gives the turn back", () => {
  const it = game({ starts: "crosses" });
  it.play({ gate: "h", a: 4 });
  assert.deepEqual([it.show, it.past.length, it.next], [false, 0, "hand"], "the first press clears the show");
  it.play({ gate: "h", a: 4 });
  assert.deepEqual([it.past.length, it.next], [1, "computer"]);
  it.play({ gate: "h", a: 3 }); // not its turn
  it.suggest("tie");
  assert.equal(it.past.length, 1);
  it.advance(WAIT.move - 0.01);
  assert.equal(it.past.length, 1);
  it.advance(0.02);
  assert.deepEqual([it.past.length, it.next], [2, "hand"]);
  it.back();
  assert.deepEqual([it.past.length, it.next, it.frame().back], [0, "hand", false]);
  const turns = game({ rival: "friend" });
  turns.begin();
  assert.equal(turns.position.turn, 0);
  turns.whole();
  turns.agree();
  assert.deepEqual([turns.over, turns.position.locked, turns.points[0] + turns.points[1]], [true, ALL, 1]);
  turns.begin();
  assert.equal(turns.position.turn, 1, "noughts start the second game");
  turns.back();
  assert.equal(turns.over, false, "a new game has nothing to take back");
});
test("a tie takes two, and so does measuring everything", () => {
  const it = game({ rival: "friend" });
  it.begin();
  it.tie();
  assert.deepEqual([it.offer, it.next], [{ what: "tie", by: 0 }, "hand"]);
  it.play({ gate: "h", a: 4 });
  assert.equal(it.past.length, 1, "no gate while an offer waits");
  it.refuse();
  assert.deepEqual([it.offer, it.said, it.position.turn], [null, { what: "tie", by: 1 }, 0]);
  it.agree();
  assert.equal(it.over, false, "nothing to agree to");
  it.tie();
  it.agree();
  assert.deepEqual([it.over, it.result, it.points], [true, "tie", [0.5, 0.5]]);
  it.back();
  assert.deepEqual([it.over, it.points, it.offer], [false, [0, 0], null]);
  // The computer takes a tie unless it is ahead, and will not have everything measured when it is behind.
  const ahead = board([up, up, up, up, up, level, level, level, level]);
  assert.deepEqual([takes(ahead, 1, "tie"), takes(ahead, 0, "tie"), takes(ahead, 1, "all"), takes(ahead, 0, "all")], [true, false, false, true]);
  const two = game({ rules: "two", rival: "friend" });
  two.begin();
  two.tie();
  assert.equal(two.offer, null);
});
test("a computer that goes round in circles offers a tie", () => {
  const it = game({ level: "careful", straight: "yes", starts: "crosses" });
  it.begin();
  const at = it.position;
  it.past = Array.from({ length: 12 }, () => ({ position: { ...at, turn: 1 }, offer: null }));
  it.position = { ...at, turn: 1 };
  it.advance(WAIT.move + 0.01);
  if (takes({ ...at, turn: 1 }, 1, "tie")) assert.deepEqual([it.offer, it.next], [{ what: "tie", by: 1 }, "hand"]);
  else assert.equal(it.offer, null);
});
test("what a gate would do is said before it is done, and so is why it cannot be", () => {
  const it = game({ rival: "friend" });
  it.begin();
  Object.assign(it, { position: board([level, up, up, level, level, level, level, level, level]) });
  it.arrows = arrows(it.position.t);
  const says = (move) => foretell(it.frame(), move);
  assert.match(says({ gate: "h", a: 0 }), /up: a sure cross/);
  assert.match(says({ gate: "x", a: 0 }), /stays as it is/);
  assert.match(says({ gate: "z", a: 0 }), /level, along −x/);
  assert.match(says({ gate: "cnot", a: 0, b: 1 }), /^Entangled/);
  assert.match(says({ gate: "measure", a: 0 }), /an even chance/);
  assert.match(says({ gate: "measure", a: 1 }), /as a cross, for sure/);
  it.play({ gate: "measure", a: 1 });
  assert.match(says({ gate: "x", a: 1 }), /locked/);
  it.play({ gate: "x", a: 2 });
  assert.match(says({ gate: "x", a: 2 }), /just played here/);
});

test("the dashed arrow of a gate is there under a pointer, and can be switched off", () => {
  const drawn = (preview, over) => {
    const it = run("gate-noughts", { rival: "friend", preview }, { seed: 1 });
    it.act("begin");
    const c = new Recorder("q");
    it.demo.pictures.stage.still(c, { frame: it.frame, params: it.params, t: it.t, w: 640, h: 400, theme: themeOf("dark"), keep: { over }, still: true, room: 0, ratio: 1 });
    return c.svg(640, 400, { title: "" });
  };
  assert.notEqual(drawn("on", { box: 4 }), drawn("off", { box: 4 }));
  assert.equal(drawn("on", null), drawn("off", null));
});

test("the six directions are far apart on the picture, and x and y do not mirror each other", () => {
  const ball = new SpinBall([0, 0], 1);
  const ends = SIX.map((it) => ball.put(vector(it)));
  ends.forEach((p, i) => ends.slice(0, i).forEach((q) => assert.ok(Math.hypot(p[0] - q[0], p[1] - q[1]) > 0.6, `${SIX[i]}`)));
  const [x, , y] = ends.map((p) => Math.hypot(...p));
  assert.ok(y > 1.35 * x, "y is long and x is short");
  assert.ok(ball.near([1, 0, 0]) && !ball.near([-1, 0, 0]), "x comes towards you");
  const drawn = SIX.map((it) => {
    const c = new Recorder("q");
    new SpinBall([50, 50], 40).spear(c, themeOf("dark"), vector(it));
    return c.svg(100, 100, { title: "" });
  });
  const colours = drawn.slice(0, 4).map((svg) => /fill="([^"n]+)"/.exec(svg)[1]);
  assert.equal(new Set(colours).size, 4, "four level arrows, four colours");
});
test("the names are on the balls where they are asked for, and always on the large ball", () => {
  const letters = (names, w) => {
    const it = run("gate-noughts", { rival: "friend", names }, { seed: 1 });
    it.act("begin");
    const c = new Recorder("q");
    it.demo.pictures.stage.still(c, { frame: it.frame, params: it.params, t: it.t, w, h: 0.75 * w, theme: themeOf("dark"), keep: {}, still: true, room: 0, ratio: 1 });
    return c.svg(w, 0.75 * w, { title: "" }).match(/>[xyz]</g)?.length ?? 0;
  };
  assert.deepEqual(["off", "own", "all"].map((names) => letters(names, 1000)), [6, 6 + 9, 6 + 54]);
  assert.equal(letters("all", 200), 0, "no room for letters");
});

// --- the picture and hands --------------------------------------------------------------------------------------------------------------------
test("the board and the gates have room, wide or narrow", () => {
  for (const [w, h, room] of [[1440, 850, 50], [390, 700, 50], [300, 200, 50], [440, 260, 0], [200, 120, 0], [500, 420, 100], [360, 420, 90]]) {
    const at = lay({ w, h, room });
    assert.ok(at.x >= 0 && at.y >= 0 && at.x + at.size <= w && at.y + at.size <= h - room + 0.01, `${w} by ${h}`);
    assert.deepEqual(at.cards.map((c) => c.name), NAMES);
    for (const c of at.cards) assert.ok(c.w > 8 && c.h > 5 && c.x >= 0 && c.x + c.w <= w + 0.01 && c.y + c.h <= h - room + 0.01 && (c.x >= at.x + at.size || c.y >= at.y + at.size), `${c.name} on ${w} by ${h}`);
  }
});
parse('<body><div id="a"></div></body>');
const box = { w: 300, h: 200, room: 50 };
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
const middle = (s) => {
  const { x, y, size } = lay(box);
  return [x + ((s % 3) + 0.5) * (size / 3), y + (Math.floor(s / 3) + 0.5) * (size / 3)];
};
const card = (name) => {
  const c = lay(box).cards.find((it) => it.name === name);
  return [c.x + c.w / 2, c.y + c.h / 2];
};
const button = (text) => $("a").querySelectorAll("button").find((b) => b.textContent === text);
test("a press on a gate and a box plays it, a drag is a CNOT, and keys do it all", async () => {
  const view = mount($("a"), "gate-noughts", { seed: 2, buttons: true, params: { rival: "friend" }, play: false });
  watch([$("a")]);
  await pass(3);
  const { canvas } = view.main;
  const frame = () => view.shown.frame;
  const send = async (from, to = from) => {
    canvas.fire("pointerdown", spot(from));
    if (to !== from) canvas.fire("pointermove", spot(to));
    canvas.fire("pointerup", spot(to));
    await view.settled();
    view.pause();
  };
  assert.match(view.caption, /This is a show game/);
  assert.equal(button("Take back").disabled, true);
  await send(middle(4));
  assert.deepEqual([frame().show, frame().moves], [false, 0]);
  await send(card("x"));
  assert.equal(frame().moves, 0, "a gate in hand is no move");
  await send(middle(4));
  assert.deepEqual([frame().moves, frame().move.gate, frame().move.a], [1, "x", 4]);
  await send(middle(4));
  assert.equal(frame().moves, 1, "not straight back");
  await send(middle(3), middle(6));
  assert.equal(frame().moves, 1, "a drag with X in hand is no move");
  await send(card("cnot"));
  await send(middle(0));
  assert.equal(frame().moves, 1, "the first of two boxes");
  await send(middle(1));
  assert.deepEqual([frame().moves, frame().move.gate, frame().move.a, frame().move.b], [2, "cnot", 0, 1]);
  await send(middle(5), middle(8));
  assert.deepEqual([frame().moves, frame().move.a, frame().move.b], [3, 5, 8]);
  button("Take back").click();
  await view.settled();
  assert.equal(frame().moves, 2);
  // From the middle box to the right as far as the gates, one of which is taken, and back to a box.
  canvas.fire("pointerleave", spot(middle(4)));
  const press = async (key) => {
    assert.ok(canvas.fire("keydown", { key }).stopped, key);
    await view.settled();
  };
  for (const key of ["ArrowDown", "ArrowRight", "ArrowRight"]) await press(key);
  await press("Enter");
  assert.equal(frame().moves, 2, "it was a gate");
  button("Offer a tie").click();
  await view.settled();
  assert.match(view.caption, /can agree or play on/);
  assert.equal(button("Agree").disabled, false);
  button("Agree").click();
  await view.settled();
  assert.match(view.caption, /You agreed on a tie/);
  view.destroy();
});
