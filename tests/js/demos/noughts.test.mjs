// Quantum noughts and crosses: the rules on games worked out by hand, the state against amplitudes added up one by one, the search
// against one that knows no tricks, and what a hand does on the board.
//
//     node tests/js/demos/noughts.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle as watch } from "../page.mjs";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { Noughts, SHOW, WAIT, fraction, lay, points, rack } from "../../../demos/noughts.js";
import { BOOK, START, Search, best, boards, free, kept, mover, odds, outcomes, path, place, score, settle, settled } from "../../../demos/parts/noughts-rules.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const after = (...pairs) => pairs.reduce((position, [a, b]) => place(position, a, b), START);
const margin = (marks) => score(marks).points.reduce((x, o) => x - o);
/** Every pair of squares that the next mark can go to. */
const moves = (position) => {
  const open = free(position);
  return open.length === 1 ? [[open[0], open[0]]] : open.flatMap((a) => open.filter((b) => b > a).map((b) => [a, b]));
};
const pick = (list, random) => list[Math.floor(random() * list.length)];
/** Positions of a game played at random, up to its end. */
function* wander(random, most = 9) {
  for (let it = START; !score(it.marks).over && (it.marks.length < most || it.loop);) {
    it = it.loop ? { marks: pick(outcomes(it), random).marks, loop: null } : place(it, ...pick(moves(it), random));
    yield it;
  }
}

// --- the rules ------------------------------------------------------------------------------------------------------------------------
test("a loop closes when a mark joins two squares that others already link, and settles in two ways", () => {
  const chain = after([0, 1], [1, 4], [4, 5]);
  assert.equal(chain.loop, null);
  assert.deepEqual(path(chain.marks, 5, 0), [2, 1, 0]);
  assert.equal(path(chain.marks, 5, 8), null);
  // Closing 0–1–4 leaves the mark in 4 and 5 hanging on the loop: it has to go to 5 either way.
  const { marks, loop } = place(chain, 0, 4);
  assert.deepEqual([...loop].sort(), [0, 1, 3]);
  const [one, two] = outcomes({ marks, loop });
  assert.deepEqual(one.marks, [[1, 1], [4, 4], [5, 5], [0, 0]]);
  assert.deepEqual(two.marks, [[0, 0], [1, 1], [5, 5], [4, 4]]);
  assert.deepEqual([one.order[0], one.order.length], [3, 4], "from the last mark on, each once");
  // Marks that share no square with them stay as they were.
  assert.deepEqual(settle([...marks, [7, 8]], 3, 0).marks.at(-1), [7, 8]);
  // Two marks in the same two squares are a loop of two.
  assert.deepEqual(after([2, 6], [2, 6]).loop, [0, 1]);
});
test("a mark goes to two free squares, but the last free square takes both halves", () => {
  const { marks } = outcomes(after([0, 1], [0, 1]))[0];
  assert.deepEqual(free({ marks }), [2, 3, 4, 5, 6, 7, 8]);
  for (const [a, b] of [[0, 2], [2, 2]]) assert.throws(() => place({ marks, loop: null }, a, b), RangeError);
  assert.throws(() => place(after([0, 1], [0, 1]), 2, 3), RangeError, "not while a loop waits");
  const full = [0, 1, 2, 4, 3, 5, 7, 6].map((s) => [s, s]);
  assert.deepEqual(place({ marks: full, loop: null }, 8, 8).marks.at(-1), [8, 8]);
  assert.throws(() => place({ marks: full, loop: null }, 7, 8), RangeError);
});
test("of two lines at once the one complete with an earlier move is worth a point, and the other half", () => {
  const at = (list) => list.map((s) => [s, s]);
  assert.deepEqual(score(at([0, 3, 1, 4, 2])).points, [1, 0]);
  assert.deepEqual(score(at([0, 3, 1, 4, 2, 5])).points, [1, 0.5]); // crosses with move 5, noughts with move 6
  assert.deepEqual(score(at([0, 3, 1, 4, 8, 5, 2])).points, [0.5, 1]); // crosses with move 7
  assert.deepEqual(score([[0, 0], [3, 3], [1, 1], [4, 4], [2, 5]]), { points: [0, 0], lines: [], over: false }, "a mark in two squares counts for nothing");
  assert.deepEqual(score(at([0, 1, 2, 4, 3, 5, 7, 6, 8])), { points: [0, 0], lines: [], over: true });
});
test("a game always ends within nine moves, with every loop the only one in its group", () => {
  const random = randomFrom(1);
  for (let g = 0; g < 400; g++) {
    let last = START;
    for (const it of wander(random)) {
      last = it;
      if (it.loop) assert.ok(it.loop.length >= 2 && it.loop.every((i) => !settled(it.marks[i])));
    }
    assert.ok(score(last.marks).over && last.marks.length <= 9);
  }
});

// --- the state --------------------------------------------------------------------------------------------------------------------------
/** (|a⟩ + |b⟩)/√2 for every mark, less the terms with two in a square: amplitudes by which half each mark is in, and what is left of the norm. */
function amplitudes(marks) {
  const n = marks.length;
  const psi = new Float64Array(2 ** n);
  for (let q = 0; q < psi.length; q++) {
    const at = marks.map((pair, i) => pair[(q >> i) & 1]);
    if (new Set(at).size === n && marks.every((pair, i) => !settled(pair) || !((q >> i) & 1))) psi[q] = marks.reduce((s, pair) => (settled(pair) ? s : s / Math.SQRT2), 1);
  }
  const norm = psi.reduce((s, v) => s + v * v, 0);
  return { psi: psi.map((v) => v / Math.sqrt(norm)), norm };
}
/** The state of mark `i` alone, [[p, c], [c, 1 − p]], and its entropy from the eigenvalues. */
function alone(psi, i) {
  let [p, r, c] = [0, 0, 0];
  psi.forEach((v, q) => {
    if ((q >> i) & 1) r += v * v;
    else [p, c] = [p + v * v, c + v * psi[q | (1 << i)]];
  });
  const root = Math.sqrt((p - r) ** 2 / 4 + c * c);
  return { p, bits: -[0.5 + root, 0.5 - root].reduce((s, v) => (v > 1e-12 ? s + v * Math.log2(v) : s), 0) };
}
test("the boards, the odds and the entanglement are those of the amplitudes added up one by one", () => {
  const random = randomFrom(2);
  let most = 0;
  for (let g = 0; g < 250; g++) {
    for (const { marks } of wander(random)) {
      const { psi, norm } = amplitudes(marks);
      const all = boards(marks);
      most = Math.max(most, all.length);
      assert.equal(new Set(all.map(String)).size, all.length);
      assert.equal(psi.filter(Boolean).length, all.length);
      near(kept(marks), norm, 1e-12, "runs that are kept");
      odds(marks).forEach(({ first, bits }, i) => {
        const it = alone(psi, i);
        near(first, it.p, 1e-12, "odds");
        near(bits, it.bits, 1e-9, "bits");
      });
    }
  }
  assert.ok(most > 12 && most <= 27, `${most}`);
  assert.equal(boards(after([0, 1], [1, 2], [3, 4], [4, 5], [6, 7], [7, 8]).marks).length, 27, "three groups of three squares");
});
test("a chain of n marks has n + 1 boards, a loop has two, and each mark of a loop holds one bit", () => {
  const line = [0, 1, 2, 5, 4, 3, 6, 7, 8];
  for (let n = 1; n <= 8; n++) {
    const chain = after(...Array.from({ length: n }, (_, i) => [line[i], line[i + 1]]));
    assert.equal(boards(chain.marks).length, n + 1);
    near(kept(chain.marks), (n + 1) / 2 ** n, 1e-15);
    // Cut at mark i, the free square is on one side or the other: i + 1 boards of one kind and n − i of the other.
    odds(chain.marks).forEach(({ first, bits }, i) => {
      near(first, (n - i) / (n + 1), 1e-15);
      const r = Math.hypot(n - 1 - 2 * i, 2) / (n + 1);
      near(bits, -[(1 + r) / 2, (1 - r) / 2].reduce((s, v) => (v > 1e-12 ? s + v * Math.log2(v) : s), 0), 1e-12);
    });
    if (n < 2) continue;
    const { marks, loop } = place(after(...Array.from({ length: n - 1 }, (_, i) => [line[i], line[i + 1]])), line[n - 1], line[0]);
    assert.equal(loop.length, n);
    near(kept(marks), 2 / 2 ** n, 1e-15);
    // A GHZ state: two terms of equal weight that differ in every mark.
    const terms = boards(marks);
    assert.equal(terms.length, 2);
    assert.ok(terms[0].every((s, i) => s !== terms[1][i]));
    for (const { first, bits } of odds(marks)) assert.deepEqual([first, bits], [0.5, 1]);
  }
});
test("a nought that shares a square with a cross moves the odds of the cross from 1/2 to 2/3, as the notes say", () => {
  assert.equal(odds(after([0, 1]).marks)[0].first, 1 / 2);
  assert.equal(odds(after([0, 1], [1, 2]).marks)[0].first, 2 / 3);
});

// --- perfect play -------------------------------------------------------------------------------------------------------------------------
/** What a position is worth, by the rules alone. */
function plain({ marks, loop }, chance) {
  if (score(marks).over) return margin(marks);
  const top = mover(marks.length) ? Math.min : Math.max;
  if (loop) {
    const [p, q] = outcomes({ marks }).map((it) => plain({ marks: it.marks, loop: null }, chance));
    return chance ? (p + q) / 2 : top(p, q);
  }
  return top(...moves({ marks }).map((m) => plain(place({ marks, loop }, ...m), chance)));
}
test("the search finds what going through every game by the rules finds, and so do the moves it calls best", () => {
  for (const chance of [false, true]) {
    const random = randomFrom(5);
    const search = new Search({ chance });
    let seen = 0;
    while (seen < 60) {
      for (const it of wander(random)) {
        if (free(it).length > (it.loop ? 7 : 5) || score(it.marks).over || (it.marks.length < 6 && !it.loop)) continue;
        if (it.loop && it.marks.length < 6) continue;
        seen++;
        const worth = plain(it, chance);
        assert.equal(search.value(it), worth);
        const sign = mover(it.marks.length) ? -1 : 1;
        const next = it.loop ? outcomes(it).map(({ marks }, i) => [i, { marks, loop: null }]) : moves(it).map((m) => [m, place(it, ...m)]);
        const values = next.map(([, to]) => sign * plain(to, chance));
        assert.deepEqual(search.best(it), next.map(([m]) => m).filter((_, i) => values[i] === Math.max(...values)));
      }
    }
  }
});
const OPENINGS = [[0, 1], [0, 2], [0, 4], [0, 5], [0, 8], [1, 3], [1, 4], [1, 7]]; // all there are but for turns and flips
for (const [chance, worth] of [[false, [0, 0, 0, 0, 0.5, 0, 0, 0]], [true, [1 / 4, 1 / 2, 5 / 16, 1 / 8, 1 / 4, 1 / 8, 1 / 4, 5 / 32]]]) {
  test(`what each first mark is worth where ${chance ? "chance" : "a player"} settles loops, and the best replies in the book`, () => {
    const book = BOOK[chance ? "chance" : "player"];
    const search = new Search({ chance });
    OPENINGS.forEach((pair, i) => {
      const it = after(pair);
      assert.equal(search.value(it), worth[i], `${pair}`);
      for (const reply of book[pair]) assert.ok(search.value(place(it, ...reply), worth[i], worth[i] + 1 / 64) <= worth[i], `${reply} after ${pair}`);
    });
    assert.deepEqual(Object.keys(book), ["", ...OPENINGS.map(String)]);
    const top = OPENINGS[worth.indexOf(Math.max(...worth))];
    assert.ok(book[""].some((m) => String(m) === String(top)));
    // The other ways round are found through the book too.
    for (const [a, b] of moves(START)) for (const m of best(after([a, b]), chance)) assert.ok(m.every((s) => s >= 0 && s < 9) && m[0] !== m[1]);
  });
}
test("crosses that never slip always get a lead of at least half a point", () => {
  const random = randomFrom(8);
  for (let g = 0; g < 60; g++) {
    let it = START;
    while (!score(it.marks).over) {
      const mine = mover(it.marks.length) === 0;
      if (it.loop) it = { marks: outcomes(it)[pick(mine ? best(it) : [0, 1], random)].marks, loop: null };
      else it = place(it, ...pick(mine ? best(it) : moves(it), random));
    }
    assert.ok(margin(it.marks) >= 0.5);
  }
});

// --- the game with its clock ------------------------------------------------------------------------------------------------------------------
const own = defaults(run("noughts").demo);
const game = (more = {}, seed = 1) => new Noughts({ ...own, ...more }, { random: randomFrom(seed) });
test("the show plays its script to two lines at once, rests and starts over", () => {
  const it = game();
  const loops = SHOW.filter((s) => !Array.isArray(s)).length;
  let time = 0;
  for (let i = 0; i < SHOW.length; i++) time += !Array.isArray(SHOW[i]) ? WAIT.loop : i && !Array.isArray(SHOW[i - 1]) ? WAIT.after : WAIT.mark;
  it.advance(time + 0.01);
  assert.deepEqual([it.over, it.score.points, it.past.length, loops], [true, [1, 0.5], SHOW.length, 2]);
  assert.deepEqual(it.frame().points, [0, 0], "nobody has played");
  it.advance(WAIT.over);
  assert.equal(it.position.marks.length, 0);
  const still = run("noughts", {}, { seed: 1 });
  still.seek(still.demo.still);
  assert.equal(still.frame.loop.length, 3, "a still shows a loop about to settle");
});
test("the first mark by hand clears the show, and the computer answers after a while", () => {
  const it = game({ level: "perfect" });
  it.advance(3);
  it.mark(0, 8);
  assert.deepEqual([it.show, it.position.marks, it.next], [false, [[0, 8]], "computer"]);
  it.mark(1, 2); // not its turn
  assert.equal(it.position.marks.length, 1);
  it.advance(WAIT.mark - 0.01);
  assert.equal(it.position.marks.length, 1);
  it.advance(0.02);
  assert.deepEqual([it.position.marks.length, it.next], [2, "hand"]);
  it.mark(3, 3); // nothing that the rules do not have
  assert.equal(it.position.marks.length, 2);
  it.back();
  assert.deepEqual([it.position.marks.length, it.next, it.frame().back], [0, "hand", false], "back to what a hand last decided");
  const noughts = game({ side: "noughts" });
  noughts.begin();
  noughts.advance(1);
  assert.deepEqual([noughts.position.marks.length, noughts.next], [1, "hand"]);
});
test("two people take turns, who did not close the loop settles it, and points add up and can be taken back", () => {
  const it = game({ rival: "friend" });
  const play = () => {
    for (const [a, b] of [[0, 1], [0, 1]]) it.mark(a, b);
    assert.deepEqual([it.position.loop.length, it.next, it.frame().turn], [2, "hand", 0]);
    it.mark(2, 3);
    assert.equal(it.position.marks.length, 2, "no mark while a loop waits");
    it.settle(1); // the nought in 1, the cross in 0
    assert.deepEqual(it.position.marks, [[0, 0], [1, 1]]);
    for (const [a, b] of [[4, 8], [2, 3], [4, 8]]) it.mark(a, b);
    it.settle(0);
  };
  play();
  assert.deepEqual([it.over, it.points, it.next], [true, [1, 0], null]); // 0, 4 and 8
  it.back();
  assert.deepEqual([it.over, it.points], [false, [0, 0]]);
  it.settle(0);
  it.begin();
  assert.deepEqual(it.points, [1, 0]);
  play();
  assert.deepEqual(it.points, [2, 0]);
  it.set({ ...it.params, pick: "chance" }, ["pick"]);
  assert.deepEqual([it.points, it.position.marks.length], [[0, 0], 0]);
});
test("left to chance, a loop settles each way half the time, and nobody can choose", () => {
  let ones = 0;
  const it = game({ rival: "friend", pick: "chance" }, 3);
  for (let i = 0; i < 1000; i++) {
    it.begin();
    it.mark(0, 1);
    it.mark(0, 1);
    assert.equal(it.next, "chance");
    it.settle(0);
    assert.ok(it.position.loop);
    it.advance(WAIT.loop);
    ones += it.position.marks[1][0];
  }
  near(ones, 500, 64, "ways"); // four standard deviations
});
test("every opponent plays whole games by the rules, on either side", () => {
  for (const level of ["easy", "medium", "perfect"]) {
    for (const side of ["crosses", "noughts"]) {
      for (const by of ["player", "chance"]) {
        const it = game({ level, side, pick: by }, 6);
        const random = randomFrom(9);
        for (let g = 0; g < 4; g++) {
          it.begin();
          for (let k = 0; !it.over; k++) {
            assert.ok(k < 200);
            if (it.next === "hand") it.position.loop ? it.settle(pick([0, 1], random)) : it.mark(...pick(moves(it.position), random));
            it.advance(0.5);
          }
        }
      }
    }
  }
});

// --- the picture and hands --------------------------------------------------------------------------------------------------------------------
test("everything has room, wide or narrow, with one board or 27", () => {
  for (const [w, h, room] of [[1440, 850, 50], [390, 700, 50], [300, 200, 50], [440, 260, 0], [200, 120, 0], [500, 420, 100]]) {
    const at = lay({ w, h, room });
    assert.ok(at.x >= 0 && at.y >= 0 && at.x + at.size <= w && at.y + at.size <= h - room, `${w} by ${h}`);
    const { side } = at;
    assert.ok(side.x >= at.x + at.size || side.y >= at.y + at.size);
    for (let count = 1; count <= 27; count++) {
      const all = rack(side, count);
      assert.equal(all.length, count);
      for (const b of all) assert.ok(b.size > 3 && b.x >= side.x && b.x + 1.12 * b.size <= w && b.y + b.size <= h - room, `${count} boards on ${w} by ${h}: ${b.size}`);
    }
  }
});
test("points and odds read as people write them", () => {
  assert.deepEqual([0, 0.5, 1, 2.5].map(points), ["0", "½", "1", "2½"]);
  assert.deepEqual([fraction(2 / 3, 12), fraction(0.5, 2), fraction(5 / 27, 27)], ["2/3", "1/2", "5/27"]);
});
parse('<body><div id="a"></div></body>');
const shown = async (n = 3) => {
  watch([$("a")]);
  await pass(n);
};
const box = { w: 300, h: 200, room: 50 };
const middle = (s) => {
  const { x, y, size } = lay(box);
  return [x + ((s % 3) + 0.5) * (size / 3), y + (Math.floor(s / 3) + 0.5) * (size / 3)];
};
const spot = ([clientX, clientY], more = {}) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0, ...more });
const button = (text) => $("a").querySelectorAll("button").find((b) => b.textContent === text);
test("a press on two squares, or a drag, makes a mark, a press on a board settles a loop, and keys do it all", async () => {
  const view = mount($("a"), "noughts", { seed: 2, buttons: true, params: { rival: "friend" }, play: false });
  await shown();
  const { canvas } = view.main;
  const marks = () => view.shown.frame.marks;
  const tap = async (at) => {
    canvas.fire("pointerdown", spot(at));
    canvas.fire("pointerup", spot(at));
    await view.settled();
    view.pause();
  };
  assert.equal(button("Take back").disabled, true);
  assert.match(view.caption, /This is a show game/);
  await tap(middle(0)); // clears the show, and is the first half of a mark
  assert.deepEqual([view.shown.frame.show, marks()], [false, []]);
  await tap(middle(0)); // the same square again lets go of it
  await tap(middle(4));
  assert.deepEqual(marks(), []);
  await tap(middle(0));
  assert.deepEqual(marks(), [[4, 0]]);
  canvas.fire("pointerdown", spot(middle(4)));
  canvas.fire("pointermove", spot(middle(8)));
  canvas.fire("pointerup", spot(middle(8)));
  await view.settled();
  assert.deepEqual(marks(), [[4, 0], [4, 8]]);
  assert.equal(button("Take back").disabled, false);
  for (const key of ["ArrowUp", "ArrowUp", "ArrowLeft", "ArrowLeft", "Enter", "ArrowDown", "ArrowDown", "ArrowRight", "ArrowRight", " "]) {
    assert.ok(canvas.fire("keydown", { key }).stopped, key);
    await view.settled();
  }
  assert.deepEqual([marks().at(-1), view.shown.frame.loop.length], [[0, 8], 3]);
  assert.match(view.caption, /closed a loop of 3.*Noughts did not close it, so they choose/);
  // One of the two boards beside the game.
  const board = rack(lay(box).side, 2)[1];
  await tap([board.x + board.size / 2, board.y + board.size / 2]);
  assert.deepEqual(marks(), [[0, 0], [4, 4], [8, 8]]);
  button("Take back").click();
  await view.settled();
  assert.equal(view.shown.frame.loop.length, 3);
  // A press on the board keeps the mark under it where it is: cross 1 in the middle square.
  const { x, y, size } = lay(box);
  await tap([x + size / 2 - size / 10, y + size / 2 - size / 10]);
  assert.deepEqual(marks(), [[4, 4], [8, 8], [0, 0]]);
  button("Take back").click();
  await view.settled();
  for (const key of ["ArrowLeft", "ArrowRight", "Enter"]) canvas.fire("keydown", { key });
  await view.settled();
  assert.equal(view.shown.frame.loop, null);
  button("New game").click();
  await view.settled();
  assert.deepEqual([marks(), view.shown.frame.show], [[], false]);
  canvas.fire("pointerdown", spot(middle(1), { pointerType: "touch" }));
  canvas.fire("pointercancel", spot(middle(1), { pointerType: "touch" })); // the page scrolled
  await tap(middle(2));
  assert.deepEqual(marks(), []);
  // A first square is forgotten with the turn that it was pressed in.
  button("New game").click();
  await view.settled();
  await tap(middle(4));
  assert.deepEqual(marks(), []);
  await tap(middle(5));
  assert.deepEqual(marks(), [[4, 5]]);
  await tap(middle(0));
  button("Take back").click();
  await view.settled();
  await tap(middle(1));
  assert.deepEqual(marks(), []);
  view.destroy();
});
test("a first square is forgotten when the computer's opening is taken back and it opens again", async () => {
  const view = mount($("a"), "noughts", { seed: 1, buttons: true, params: { side: "noughts", level: "easy" }, play: false });
  await shown();
  const tap = async (s) => {
    for (const type of ["pointerdown", "pointerup"]) view.main.canvas.fire(type, spot(middle(s)));
    await view.settled();
  };
  const opened = async () => {
    for (let i = 0; i < 60 && view.shown.frame.next !== "hand"; i++) await pass(1);
    assert.deepEqual([view.shown.frame.marks.length, view.shown.frame.next], [1, "hand"]);
  };
  button("New game").click();
  await opened();
  await tap(0);
  button("Take back").click();
  await view.settled();
  assert.equal(view.shown.frame.marks.length, 0);
  await opened();
  await tap(4);
  assert.equal(view.shown.frame.marks.length, 1, "only the first half of a new mark");
  await tap(8);
  assert.deepEqual(view.shown.frame.marks[1], [4, 8]);
  view.destroy();
});
