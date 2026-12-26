// Teleportation: what the demo says is what it does.
//
//     node tests/js/demos/teleportation.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { Run, randomFrom } from "../../../demos/kit/run.js";
import { cat } from "../../../demos/parts/cat-picture.js";
import * as Cat from "../../../demos/parts/teleport-cat.js";
import { bounce, ease } from "../../../demos/parts/teleport-steps.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { STEPS, Teleporting, arrowOf } from "../../../demos/teleportation.js";

const settings = (more = {}) => ({ ...defaults(find("teleportation")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

for (const [more, want] of [[{}, 1], [{ quality: 60 }, 0.8], [{ bits: "ignore" }, 0.5], [{ quality: 0 }, 0.5]]) {
  test(`runs that pass: ${JSON.stringify(more)}`, () => {
    const run = new Teleporting(settings({ rate: 2000, ...more }), { random: randomFrom(9) });
    run.advance(20000);
    const f = run.frame();
    assert.equal(f.runs, 20000);
    assert.equal(f.expected, want);
    near(f.share, want, 4 * f.error);
    f.answers.forEach((v) => near(v / 20000, 0.25, 0.013)); // whatever is sent
  });
}
test("one run: Bob has no arrow, then four that cancel out, and at the end Alice's", () => {
  const p = settings();
  const v = arrowOf(p);
  for (const seed of [1, 2, 3, 4, 5, 6]) {
    const run = new Teleporting(p, { random: randomFrom(seed) });
    assert.deepEqual([run.frame().held, run.frame().answer], [null, null]);
    run.advance(STEPS.send + 0.01);
    const f = run.frame();
    assert.ok(f.answer !== null && f.held === null);
    [0, 1, 2].forEach((k) => near(total(f.arrows.map((a) => a[k])), 0, 1e-15));
    run.advance(0.95 - STEPS.send - 0.01);
    run.frame().held.forEach((x, k) => near(x, v[k], 1e-12));
  }
});
test("the story of one run promises Bob no more than the pair gives him", () => {
  const demo = find("teleportation");
  const said = (quality, s, seed) => {
    const p = settings({ quality });
    const run = new Teleporting(p, { random: randomFrom(seed) });
    run.advance(s);
    const frame = run.frame();
    return { story: demo.tell(frame, p).story, held: frame.held && Math.hypot(...frame.held), expected: frame.expected };
  };
  const answers = new Set();
  for (let seed = 1; seed <= 24; seed++) {
    for (const [quality, words] of [[100, /the one that Alice had|the state that Alice had/], [50, /points as Alice's did, but it has only 50% of the length/], [0, /no arrow, and the check is a coin toss/]]) {
      const { story, held, expected } = said(quality, 0.95, seed);
      assert.match(story, words);
      assert.equal(/(one|state) that Alice had/.test(story), quality === 100);
      near(held, quality / 100, 1e-12);
      near(expected, (1 + quality / 100) / 2, 1e-12);
      answers.add(/say (\d\d)/.exec(story)[1]);
    }
  }
  assert.equal(answers.size, 4, "every answer has been heard");
  // White noise leaves the pair entangled only while more than a third of its correlation is left.
  for (const [quality, words] of [[100, /half of an entangled pair/], [34, /still entangled/], [33, /too worn to be entangled/], [0, /nothing but noise/]]) assert.match(said(quality, 0.1, 1).story, words);
  assert.match(said(0, STEPS.ask + 0.05, 1).story, /still has no arrow/);
});

// --- a cat, half of a pair, and entanglement swapped -------------------------------------------------------------------------------
const at = (more, s, seed = 1) => {
  const run = new Run(find("teleportation"), more, { seed });
  run.advance(s);
  return run;
};
const squares = ({ re, im }) => re.map((v, i) => v * v + im[i] * im[i]);
const farthest = (a, b) => a.reduce((m, v, i) => Math.max(m, Math.abs(v - b[i])), 0);

test("the cat is one state: its chances add up to 1, at any size", () => {
  for (const side of [16, 32, 64, 128]) {
    const psi = cat(side);
    assert.equal(psi.re.length, side * side);
    near(total(squares(psi)), 1, 1e-12);
  }
});
test("the cat goes from Alice to Bob, and in between nobody has it", () => {
  const psi = cat(64);
  const p = squares(psi);
  const even = p.map(() => 1 / p.length);
  for (const seed of [1, 2, 3]) {
    const start = at({ send: "cat" }, 0.05, seed).frame;
    assert.ok(farthest(start.alice.p, p) < 1e-15 && farthest(start.bob.p, even) < 1e-15);
    assert.ok(start.bob.re.every((v) => v === 0), "no phase where there is no wave");
    const half = at({ send: "cat" }, (Cat.STEPS.ask + Cat.STEPS.done) / 2, seed).frame;
    assert.ok(half.gone > 3 && half.gone < 9);
    for (const { p: seen, re, im } of [half.alice, half.bob]) {
      near(total(seen), 1, 1e-12);
      assert.ok(seen.every((v, i) => re[i] ** 2 + im[i] ** 2 <= v + 1e-15), "the wave is part of what is there");
    }
    const sent = at({ send: "cat" }, Cat.STEPS.send + 0.02, seed).frame;
    assert.ok(farthest(sent.alice.p, even) < 1e-15, "the original is gone");
    assert.ok(farthest(sent.bob.p, p) > 1e-4 && farthest(sent.bob.p.toSorted(), p.toSorted()) < 1e-15, "the same pixels in other places");
    const end = at({ send: "cat" }, 0.95, seed).frame;
    assert.ok(farthest(end.bob.re, psi.re) < 1e-14 && farthest(end.bob.im, psi.im) < 1e-14, "the cat, phases and all");
    assert.ok(farthest(end.alice.p, even) < 1e-15);
  }
});
test("what is seen of some of the qubits is what a trace over the others leaves", () => {
  const re = [0.1, 0.5, -0.2, 0.3, 0.4, 0, 0.2, -0.6];
  const im = [0, 0.1, 0.3, 0, -0.2, 0.1, 0, 0.1];
  const p = squares({ re, im });
  const first = Cat.alone({ re, im }, 0b100); // the first of three
  near(first.p[0], total(p.slice(0, 4)) / 4, 1e-15);
  near(first.p[7], total(p.slice(4)) / 4, 1e-15);
  assert.deepEqual(Cat.alone({ re, im }, 0b111).p, Float64Array.from(p));
  // Two digits, each flipped with the chance 0.1.
  const f = 0.1;
  const now = Cat.blurred(Float64Array.of(1, 0, 0, 0), 0b11, 1 - 2 * f);
  [(1 - f) ** 2, f * (1 - f), f * (1 - f), f * f].forEach((v, i) => near(now[i], v, 1e-15));
});
test("Bob's looks: a dot a run, the cat with the bits, noise without them, and ghosts with worn pairs", () => {
  const p = squares(cat(16));
  const dots = (more) => {
    const run = at({ send: "cat", pixels: 16, rate: 2000, ...more }, 40000);
    assert.equal(total(run.frame.bob.dots), 40000);
    return Array.from(run.frame.bob.dots, (v) => v / 40000);
  };
  const off = (a, b) => a.reduce((s, v, i) => s + (v - b[i]) ** 2 / (b[i] * (1 - b[i]) / 40000 + 1e-12), 0) / a.length; // about 1 where b is what they are drawn from
  assert.ok(off(dots({}), p) < 1.4);
  const none = dots({ bits: "ignore" });
  assert.ok(off(none, p.map(() => 1 / 256)) < 1.4 && off(none, p) > 5);
  assert.ok(off(dots({ quality: 80 }), Cat.blurred(p, 255, 0.8)) < 1.4);
});
test("half of a pair and swapping: sorted by the answer there is entanglement, and in one heap there is none", () => {
  for (const [more, want] of [[{ send: "half" }, 3], [{ send: "half", quality: 50 }, 1.5], [{ send: "half", bits: "ignore" }, 0], [{ send: "swap" }, 3], [{ send: "swap", order: "last" }, 3],
    [{ send: "swap", quality: 80 }, 1.92], [{ send: "swap", middle: "apart" }, 1], [{ send: "swap", middle: "apart", quality: 60 }, 0.36]]) {
    const { frame } = at({ rate: 2000, ...more }, 30000);
    near(frame.expected, want, 1e-12, JSON.stringify(more));
    near(frame.strength, want, 4.5 * frame.error, JSON.stringify(more));
    frame.heaps.forEach(({ found, expected, error }) => found.forEach((v, k) => near(v, expected[k], 5 * error[k])));
    if (more.send === "swap") {
      assert.equal(frame.heaps.length, 5);
      frame.heaps[4].expected.forEach((v) => near(v, 0, 1e-15));
    }
  }
});
test("when the middle measures makes no difference to any result", () => {
  const [first, last] = ["first", "last"].map((order) => at({ send: "swap", rate: 50, order }, 500, 4).frame.heaps);
  assert.deepEqual(first, last);
});
test("the words keep to what happens: no copy, nothing faster than light, and no promise that worn pairs break", () => {
  const demo = find("teleportation");
  const said = (more, s) => {
    const run = at(more, s);
    return demo.tell(run.frame, run.params).story;
  };
  assert.match(said({ send: "cat" }, 0.25), /destroys the original, so nothing gets copied/);
  assert.match(said({ send: "cat" }, 0.45), /no faster than light/);
  assert.match(said({ send: "cat" }, 0.95), /No matter came across/);
  assert.match(said({ send: "cat", quality: 90 }, 0.95), /some noise in it.* 39%/);
  assert.match(said({ send: "cat", bits: "ignore" }, 0.95), /never arrive/);
  assert.match(said({ send: "cat", rate: 2000 }, 100), /thousands of runs/);
  assert.match(said({ send: "half", quality: 20, rate: 2000 }, 100), /no entanglement comes through/);
  assert.match(said({ send: "swap", quality: 50, rate: 2000 }, 100), /no longer entangled/);
  assert.match(said({ send: "swap", order: "last" }, 0.6), /changes nothing on Alice's and Bob's lists/);
});
test("a new setting starts a new count, and what is sent starts the run anew", () => {
  const run = at({ send: "cat", rate: 50 }, 300);
  run.set({ quality: 90 });
  run.advance(10);
  assert.ok(run.frame.runs <= 11 && total(run.frame.bob.dots) === run.frame.runs);
  run.set({ send: "swap" });
  assert.equal(run.t, 0);
  assert.equal(run.frame.heaps.length, 5);
});
test("the words promise entanglement only where the two at the ends have it, however worn the pairs", () => {
  const demo = find("teleportation");
  for (const [send, power] of [["half", 1], ["swap", 2]]) for (const quality of [0, 20, 33, 34, 50, 57, 58, 80, 100]) {
    const there = 3 * (quality / 100) ** power > 1;
    const { story, rows } = (({ frame, params }) => demo.tell(frame, params))(at({ send, quality }, 0.3));
    assert.equal(/qubit entangled with Bob's|They are entangled/.test(story), there, `${send} ${quality}: ${story}`);
    assert.equal(Object.fromEntries(rows)["Entangled at the end"], there ? "yes" : "no");
    const late = at({ send, quality }, send === "half" ? 0.75 : 0.45);
    if (send === "half") assert.equal(/entangle(d with|ment has moved)/.test(demo.tell(late.frame, late.params).story), there);
  }
  for (const quality of [0, 20, 100]) {
    const run = at({ send: "half", quality, bits: "ignore" }, 0.5);
    const { story, rows } = demo.tell(run.frame, run.params);
    assert.equal(/share one of four entangled states/.test(story), quality === 100);
    assert.equal(Object.fromEntries(rows)["Entangled at the end"], quality === 100 ? "not without the bits" : "no");
  }
});
test("a cat that stands still is drawn anew when the quality of the pairs changes", () => {
  const run = at({ send: "cat" }, 0.95);
  const before = run.frame.bob;
  run.set({ quality: 0 });
  const after = run.frame.bob;
  assert.notEqual(after.key, before.key);
  assert.ok(farthest(after.p, before.p) > 1e-4);
});
test("lost pairs: going on is a worn pair to the heap of dots, and sending others keeps the cat whole", () => {
  const p = squares(cat(16));
  const dots = (more) => Array.from(at({ send: "cat", pixels: 16, rate: 2000, ...more }, 40000).frame.bob.dots, (v) => v / 40000);
  const off = (a, b) => a.reduce((s, v, i) => s + (v - b[i]) ** 2 / (b[i] * (1 - b[i]) / 40000 + 1e-12), 0) / a.length;
  assert.ok(off(dots({ loss: 30 }), Cat.blurred(p, 255, 0.7)) < 1.4);
  assert.ok(off(dots({ loss: 30, quality: 80 }), Cat.blurred(p, 255, 0.56)) < 1.4);
  assert.ok(off(dots({ loss: 30, lost: "again" }), p) < 1.4);
  // A single run: what is lost is an even mixture, and the rest is what a trace leaves.
  const psi = cat(64);
  let seen = 0;
  for (let seed = 1; seed < 12; seed++) {
    const { bob, lost, tries } = at({ send: "cat", loss: 20 }, 0.95, seed).frame;
    const held = lost.reduce((mask, it, q) => (it ? mask : mask | (1 << (11 - q))), 0);
    assert.ok(farthest(bob.p, Cat.alone(psi, held).p) < 1e-15);
    assert.ok(tries.every((n) => n === 1));
    seen += lost.filter(Boolean).length;
    const again = at({ send: "cat", loss: 20, lost: "again" }, 0.95, seed).frame;
    assert.ok(!again.lost.some(Boolean) && farthest(again.bob.p, squares(psi)) < 1e-15);
  }
  assert.ok(seen > 10 && seen < 45, `${seen} of 132 lost, about 26 expected`);
});
test("the log keeps what each run measured, and its answers are four even odds", () => {
  const run = at({ send: "cat" }, 20.5);
  const { log, runs } = run.frame;
  assert.equal(runs, 20);
  assert.deepEqual(log.map((l) => l.run), Array.from({ length: 12 }, (_, i) => 20 - i));
  const before = at({ send: "cat" }, 19.5).frame; // the run that is on becomes a line
  assert.deepEqual(log[0].answers, before.answers);
  assert.ok(log.every(({ at: [row, column] }) => row >= 1 && row <= 64 && column >= 1 && column <= 64));
  const count = [0, 0, 0, 0];
  for (let seed = 1; seed <= 60; seed++) at({ send: "cat" }, 12.5, seed).frame.log.forEach((l) => l.answers.forEach((a) => count[a]++));
  const all = total(count);
  assert.equal(all, 60 * 12 * 12);
  count.forEach((n) => near(n / all, 1 / 4, 4.5 * Math.sqrt(3 / 16 / all)));
  assert.equal(at({ send: "cat", rate: 2000 }, 9500).frame.log[0].run, 9000);
});
test("one by one or in one batch, the same cat arrives, and halfway through it is at both ends", () => {
  const psi = cat(64);
  for (const more of [{}, { quality: 90 }, { loss: 20 }]) for (const seed of [1, 2, 3]) {
    const [one, all] = ["single", "batch"].map((way) => at({ send: "cat", way, ...more }, 0.96, seed).frame);
    assert.equal(one.right, 12);
    assert.deepEqual(one.answers, all.answers);
    assert.ok(farthest(one.bob.p, all.bob.p) < 1e-15 && farthest(one.bob.re, all.bob.re) < 1e-14);
  }
  for (let s = 0.02; s < 1; s += 0.013) {
    const { gone, right, rows, alice, bob, order } = at({ send: "cat", way: "single" }, s).frame;
    assert.ok(gone - right <= 1, "never more than one on its way");
    assert.ok(rows.filter((r) => r.busy).length <= 1);
    if (gone !== right) continue;
    const there = order.slice(0, right).reduce((mask, q) => mask | (1 << (11 - q)), 0);
    assert.ok(farthest(bob.p, Cat.alone(psi, there).p) < 1e-15 && farthest(alice.p, Cat.alone(psi, 4095 & ~there).p) < 1e-15);
  }
  const cut = at({ send: "cat", way: "single", bits: "ignore" }, 0.95).frame;
  assert.ok(cut.gone === 12 && cut.right === 0);
  const demo = find("teleportation");
  const said = Array.from({ length: 98 }, (_, i) => at({ send: "cat", way: "single" }, i / 100)).map((run) => demo.tell(run.frame, run.params).story).join(" ");
  for (const n of [1, 7, 12]) assert.match(said, new RegExp(`Qubit ${n} of 12, .*gone from her picture.*Qubit ${n} of 12, .*travel to Bob.*Qubit ${n} of 12, .*the bits say`));
});
test("in a batch too, one qubit follows another, slowly enough to be seen", () => {
  const step = 1 / 60 / Cat.LASTS;
  let was = at({ send: "cat" }, 0).frame.rows;
  const last = {};
  for (let s = step; s < 0.99; s += step) {
    const { rows } = at({ send: "cat", pixels: 16 }, s).frame;
    if (was.length !== rows.length) was = rows;
    for (const what of ["asked", "told", "mended"]) {
      const now = rows.filter((r, k) => r[what] && !was[k][what]).length;
      assert.ok(now <= 1, `${what} for ${now} at once at ${s}`);
      if (!now) continue;
      if (last[what] !== undefined) assert.ok((s - last[what]) * Cat.LASTS > 0.2, `${what} again after ${(s - last[what]) * Cat.LASTS} s`);
      last[what] = s;
    }
    was = rows;
  }
  assert.equal(Object.keys(last).length, 3);
});
test("a gate grows and settles, and what flashes or grows does so when the qubit is measured or put right", () => {
  for (const t of [-1, 0, 1, 5, Infinity, NaN]) assert.equal(bounce(t), 1);
  const sizes = Array.from({ length: 1000 }, (_, i) => bounce(i / 1000));
  near(Math.max(...sizes), 1.45, 1e-3);
  assert.ok(Math.min(...sizes) > 0.7);
  sizes.slice(1).forEach((v, i) => assert.ok(Math.abs(v - sizes[i]) < 0.01, "no jumps"));
  assert.deepEqual([ease(-1, 2), ease(1, 2), ease(3, 2)], [0, 0.5, 1]);
  for (const more of [{}, { way: "single" }, { pixels: 16 }]) for (let s = 0.003; s < 1; s += 0.007) {
    for (const { ask, fix, asked, mended } of at({ send: "cat", ...more }, s).frame.rows) assert.deepEqual([asked, mended], [s >= ask, s >= fix]);
  }
});
/** Notes each disc that is filled, with its colour. */
class Discs extends Recorder {
  discs = [];
  beginPath() {
    super.beginPath();
    this.round = null;
  }
  arc(x, y, r, ...more) {
    super.arc(x, y, r, ...more);
    this.round = [x, y];
  }
  fill(...more) {
    super.fill(...more);
    if (this.round) this.discs.push({ at: this.round, colour: this.fillStyle });
  }
}
test("the dots: full ones for the cat's qubits, open ones for halves of pairs, and none that goes from Alice to Bob", () => {
  const { pictures: { stage } } = find("teleportation");
  const drawn = (more, s) => {
    const { frame, params, t } = at({ send: "cat", ...more }, s);
    const c = new Discs("t");
    stage.still(c, { frame, params, t, w: 900, h: 560, theme: themes.dark, angle: { yaw: 0, pitch: 0 }, keep: {}, still: true, room: 0, head: 0, ratio: 1 });
    const of = (colour) => c.discs.filter((it) => it.colour === colour).map((it) => it.at);
    return { full: of(themes.dark.strong), open: of(themes.dark.paper), svg: c.svg(900, 560, { title: "" }) };
  };
  const { ask, done, send, turn } = Cat.STEPS;
  const count = ({ full, open }) => [full.length, open.length];
  assert.deepEqual(count(drawn({}, ask - 0.001)), [12, 24]);
  assert.deepEqual(count(drawn({}, (ask + done) / 2 + 0.001)), [5, 17]); // seven are measured
  const waits = drawn({}, send);
  assert.deepEqual(count(waits), [0, 12]);
  assert.deepEqual(drawn({}, turn - 0.001).open, waits.open, "Bob's halves stay where they are while the bits travel");
  assert.deepEqual(count(drawn({}, 0.99)), [0, 0]);
  assert.notEqual(drawn({}, 0.075).svg, drawn({}, 0.077).svg, "the first one runs into the measurement");
  const many = drawn({ rate: 50 }, 100.1);
  assert.deepEqual([count(many), many.svg], [[0, 0], drawn({ rate: 50 }, 100.4).svg]); // a heap of looks, with nothing that moves
});
