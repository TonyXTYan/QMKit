// Name that star: the lines against what NIST measured, the stars against what astronomers see in each class, every light that can be dealt
// against the rule the player is told, and what a hand does.
//
//     node tests/js/demos/starlight.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle as watch } from "../page.mjs";
import { mount, run } from "../../../demos/index.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { CLASSES, ELEMENTS, FAINT, KINDS, MEASURED, RANGE, apart, darkness, hydrogenLine, inAir, ionised, oneElectron, ready, star, thickness } from "../../../demos/parts/spectra.js";
import { glowing, light } from "../../../demos/kit/light.js";
import { CLEAR, COST, WAIT, deal, lay, missing, oneIn, under, why } from "../../../demos/starlight.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const thick = (key, kelvin, i = 0) => thickness(KINDS[key], KINDS[key].lines[i], kelvin);
/** Where a line is strongest, in steps of 100 K. */
const peak = (key, i = 0) => {
  let best = 3000;
  for (let kelvin = 3000; kelvin <= 50000; kelvin += 100) if (thick(key, kelvin, i) > thick(key, best, i)) best = kelvin;
  return best;
};

// --- the lines --------------------------------------------------------------------------------------------------------------------------
test("hydrogen's lines, from QMKit's own atom, are where NIST has them, to 0.01 nm", () => {
  for (const [n, nm] of Object.entries(MEASURED.H)) near(hydrogenLine(Number(n)).nm, nm, 0.01, `level ${n}`);
  near(oneElectron(2, 7294.3).line(3, 4).nm, MEASURED["He+"][4], 0.02);
});
test("hydrogen's strengths are NIST's, and an ion with one electron has the same", () => {
  // log gf of H-alpha and H-beta, each for all its parts together, from the NIST Atomic Spectra Database.
  [[3, 0.71], [4, -0.01996]].forEach(([n, lg]) => near(Math.log10(hydrogenLine(n).gf), lg, 1e-3, `level ${n}`));
  const [one, two] = [oneElectron(1, Infinity), oneElectron(2, Infinity)].map((it) => it.line(2, 5));
  near(one.gf, two.gf, 1e-9);
  near(two.low / one.low, 4, 1e-12);
});
test("wavelengths in air are shorter by the refraction of air", () => {
  near(656.4696 / inAir(656.4696), 1.000276, 1e-6);
  near(393.4777, inAir(393.4777) * 1.000283, 5e-4);
});
test("parts of a line are added up, and every line lies in the picture", () => {
  assert.equal(KINDS.He.lines.length, 8);
  near(KINDS.He.lines.find(({ nm }) => Math.abs(nm - 587.56) < 0.1).gf, 10 ** -0.34 + 10 ** 0.409 + 10 ** -0.339 + 10 ** 0.138, 1e-9);
  for (const { key, lines, more } of Object.values(KINDS)) {
    for (const { nm, gf, low } of [...lines, ...more]) assert.ok(nm > RANGE[0] + 3 && nm < RANGE[1] - 3 && gf > 0 && low >= 0, `${key} ${nm}`);
    for (let i = 1; i < lines.length; i++) assert.ok(lines[i].nm > lines[i - 1].nm, key);
  }
});

// --- the stars --------------------------------------------------------------------------------------------------------------------------
test("the shares of an element's ions add up to one, and move up with the temperature", () => {
  for (const name of Object.keys(ELEMENTS)) {
    let last = 0;
    for (let kelvin = 3000; kelvin <= 45000; kelvin += 1000) {
      const shares = ionised(name, kelvin);
      near(shares.reduce((a, b) => a + b), 1, 1e-12);
      const mean = shares.reduce((s, v, i) => s + i * v, 0);
      assert.ok(mean >= last - 1e-12, `${name} at ${kelvin}`);
      last = mean;
    }
  }
  // Half of hydrogen is ionised where Saha's equation, written out by hand, says so: x²/(1 − x) with the electrons' pressure fixed.
  const saha = (T) => (2 * Math.PI * 9.1093837e-31 * 1.380649e-23 * T) ** 1.5 / 6.62607015e-34 ** 3 * 1.380649e-23 * T * Math.exp(-13.5984 / (8.617333e-5 * T));
  for (const T of [7000, 10000, 14000]) near(ionised("H", T)[1] / ionised("H", T)[0], saha(T) / 10, 2e-3 * saha(T) / 10);
});
test("each line is strongest in the class where astronomers find it so", () => {
  const within = (key, name, i) => {
    const { range: [lo, hi] } = CLASSES[name];
    const at = peak(key, i);
    assert.ok(at >= lo && at <= hi, `${key} at ${at}`);
  };
  within("H", "A"); // strongest hydrogen lines
  within("He", "B", 5); // neutral helium
  within("He+", "O", 1); // ionised helium
  assert.ok(peak("Na") <= CLASSES.K.range[1] && peak("Ca") <= CLASSES.K.range[1], "neutral metals in the cool ones");
  assert.ok(peak("Ca+") > 4500 && peak("Ca+") < 7500, "ionised calcium between");
  assert.ok(thick("H", 5800) < thick("H", 9500) && thick("H", 4500) < FAINT);
});
test("in the Sun one hydrogen atom in some 200 million is ready for a visible line", () => {
  const n = 1 / ready(5700); // the figure that the American Physical Society quotes for 5,700 K
  assert.ok(n > 1.5e8 && n < 3.5e8, `${n}`);
});
test("a line is left out or at least 40% dark, and never lighter where it is thicker", () => {
  assert.equal(darkness(FAINT - 1e-9), 0);
  assert.equal(darkness(FAINT), 0.4);
  assert.equal(darkness(99), 1);
  assert.ok(darkness(3) < darkness(4));
});
test("the hidden elements are the ones that the words speak of", () => {
  assert.equal(star(4300).shows.H, "none");
  assert.equal(star(18000).shows.Na, "none");
  assert.equal(star(18000).shows.Fe, "none");
  const { lines } = star(5800);
  const darkest = Object.keys(KINDS).sort((a, b) => Math.max(...KINDS[b].lines.map((l) => thickness(KINDS[b], l, 5800))) - Math.max(...KINDS[a].lines.map((l) => thickness(KINDS[a], l, 5800))))[0];
  assert.equal(darkest, "Ca+");
  near(10 ** (12 - ELEMENTS.Ca.atoms), 500000, 2000);
  assert.ok(lines.length > 35);
  const most = (name) => Math.max(...CLASSES[name].range.map(ready));
  for (const name of Object.keys(CLASSES)) if (name !== "A") assert.ok(most(name) < most("A"), name);
  for (const name of Object.keys(CLASSES)) assert.match(why(name, CLASSES[name].range[0]), /^[A-Z].*\.$/);
  assert.equal(oneIn(1 / 1.834e8), "one atom in 180 million");
  assert.equal(oneIn(1 / 2.84e6), "one atom in 2.8 million");
  assert.equal(oneIn(1 / 187400), "one atom in 190,000");
});

// --- what is dealt ------------------------------------------------------------------------------------------------------------------------
test("the right elements have a dark line for each of theirs, and a wrong one has a line far from all", () => {
  const random = randomFrom(3);
  const met = new Set();
  for (let i = 0; i < 4000; i++) {
    const turn = i % 7;
    const lamp = i % 4 === 0;
    const { lines, options, kind, kelvin } = deal(random, { lamp, turn });
    const right = options.filter((it) => it.fits);
    assert.equal(options.length, [4, 4, 5, 5, 6, 6, 6][turn], `${kind} ${kelvin}`);
    assert.equal(new Set(options.map((it) => it.key)).size, options.length);
    assert.ok(right.length >= (lamp ? 1 : 2) && right.length <= 3 && right.length < options.length);
    for (const { key, fits } of options) {
      met.add(`${fits} ${key}`);
      if (fits) assert.deepEqual(missing(key, lines), []);
      else {
        assert.ok(apart(key, lines) >= CLEAR, `${key} in ${kind}`);
        assert.ok(missing(key, lines).length);
      }
    }
    if (lamp) continue;
    const { range: [lo, hi] } = CLASSES[kind];
    assert.ok(kelvin >= lo && kelvin <= hi);
  }
  for (const key of ["H", "He", "He+", "Na", "Mg", "Ca", "Ca+", "Fe"]) assert.ok(met.has(`true ${key}`), key);
  for (const key of Object.keys(KINDS)) assert.ok(met.has(`false ${key}`), key);
});
test("every temperature of every class has enough to choose from", () => {
  for (const [name, { range: [lo, hi], round }] of Object.entries(CLASSES)) {
    for (let kelvin = lo; kelvin <= hi; kelvin += round) {
      const { shows, lines } = star(kelvin);
      const all = Object.keys(shows).filter((key) => shows[key] === "all").length;
      const clear = Object.keys(shows).filter((key) => shows[key] === "none" && apart(key, lines) >= CLEAR).length;
      assert.ok(all >= 2 && Math.min(all, 3) + clear >= 6, `${name} ${kelvin}: ${all} and ${clear}`);
    }
  }
});

// --- the game ---------------------------------------------------------------------------------------------------------------------------
const right = (game) => game.frame.options.findIndex((it) => it.fits && !it.state);
const wrong = (game) => game.frame.options.findIndex((it) => !it.fits && !it.state);
const finish = (game) => {
  while (game.frame.phase === "find") game.act("pick", right(game));
};
test("a star is named once all are found, the clock waits while its name shows, and a new class comes next", () => {
  const game = run("starlight", {}, { seed: 4 });
  assert.ok(game.frame.show);
  game.act("begin");
  const seen = new Set();
  for (let i = 0; i < 6; i++) {
    game.advance(1);
    const { left } = game.frame;
    finish(game);
    assert.equal(game.frame.phase, "named");
    assert.equal(game.frame.stars, i + 1);
    seen.add(game.frame.kind);
    game.advance(3);
    assert.equal(game.frame.left, left);
    game.act("next");
    assert.equal(game.frame.phase, "find");
  }
  assert.equal(seen.size, 6, "all six classes before any comes again");
  near(game.frame.left, 84, 1e-9);
});
test("a wrong pick costs time and stays struck out, and the last seconds end the game", () => {
  const game = run("starlight", { clock: 60 }, { seed: 5 });
  game.act("begin");
  const i = wrong(game);
  game.act("pick", i);
  assert.equal(game.frame.left, 60 - COST);
  assert.equal(game.frame.options[i].state, "wrong");
  assert.ok(game.frame.tried.missing.length);
  game.act("pick", i);
  assert.equal(game.frame.left, 60 - COST, "once");
  game.advance(60 - COST - 1);
  game.act("pick", wrong(game));
  assert.equal(game.frame.phase, "over");
  assert.equal(game.frame.left, 0);
  finish(game);
  assert.equal(game.frame.stars, 0);
  // Left alone, it goes back to its show game. That is what a stall needs.
  game.advance(WAIT.idle + 0.1);
  assert.ok(game.frame.show);
});
test("the best game is kept from one to the next, and a change of settings starts a new count", () => {
  const game = run("starlight", { clock: 60 }, { seed: 6 });
  game.act("begin");
  finish(game);
  game.advance(WAIT.named + 61);
  assert.deepEqual([game.frame.phase, game.frame.best], ["over", 1]);
  game.act("begin");
  assert.deepEqual([game.frame.stars, game.frame.best], [0, 1]);
  game.set({ level: "lamp" });
  assert.deepEqual([game.frame.best, game.frame.show, game.frame.kelvin], [0, false, null]);
  game.set({ clock: 0 });
  game.advance(500);
  assert.equal(game.frame.phase, "find", "without a clock it waits for ever");
  game.act("stop");
  assert.equal(game.frame.phase, "over");
});
test("the show game names stars by itself, with one mistake in each, and takes no picks", () => {
  const game = run("starlight", {}, { seed: 7 });
  game.act("pick", right(game));
  assert.ok(game.frame.options.every((it) => it.state === null));
  let named = 0;
  for (let i = 0; i < 600; i++) {
    const { phase } = game.frame;
    game.advance(0.1);
    if (phase === "find" && game.frame.phase === "named") {
      named++;
      assert.equal(game.frame.options.filter((it) => it.state === "wrong").length, 1);
    }
  }
  assert.ok(named >= 3, `${named}`);
});

// --- the page ---------------------------------------------------------------------------------------------------------------------------
test("a press on a row picks it, a slide off it does not, and keys do the same", async () => {
  parse('<body><div id="a"></div></body>');
  const box = $("a");
  const view = mount(box, "starlight", { seed: 8, play: true, buttons: true });
  watch([box]);
  await pass(3);
  const { canvas } = view.main;
  const { w, h } = { w: canvas.clientWidth, h: canvas.clientHeight };
  const row = (i) => {
    const it = lay({ w, h, room: 50, head: 0 }, view.shown.frame.options.length);
    return { clientX: it.x + 20, clientY: it.top + (i + 0.5) * it.row, pointerId: 1 };
  };
  const press = async (i, off = i) => {
    canvas.fire("pointerdown", row(i));
    assert.equal(view.main.keep.at, i);
    canvas.fire("pointerup", row(off));
    await pass(3);
  };
  await press(0);
  assert.equal(view.shown.frame.show, false, "the first press starts a game");
  const fit = () => view.shown.frame.options.findIndex((it) => it.fits && !it.state);
  const first = fit();
  await press(first, (first + 1) % 4);
  assert.equal(view.shown.frame.options[first].state, null);
  await press(first);
  assert.equal(view.shown.frame.options[first].state, "found");
  canvas.fire("keydown", { key: String(fit() + 1) });
  await pass(3);
  assert.equal(view.shown.frame.phase, "named");
  await pass(60);
  canvas.fire("keydown", { key: "Enter" });
  await pass(3);
  assert.equal(view.shown.frame.phase, "find");
  assert.equal(view.readings.stars, 1);
  view.destroy();
});
test("rows are big enough for a finger on a phone, and all fit on it, on a slide and on a wall", () => {
  for (const [w, h, room, least] of [[375, 620, 60, 44], [360, 560, 60, 44], [440, 260, 0, 18], [1200, 700, 50, 44], [3840, 2100, 50, 44], [700, 380, 50, 24]]) {
    const it = lay({ w, h, room }, 6);
    assert.ok(it.row >= least, `${w} by ${h}: ${it.row}`);
    assert.ok(it.top + 6 * it.row <= h - room, `${w} by ${h}`);
    assert.equal(under({ x: 5, y: it.top + 5.5 * it.row }, { w, h, room, frame: { options: Array(6) } }), 5);
    assert.equal(under({ x: 5, y: it.top - 2 }, { w, h, room, frame: { options: Array(6) } }), null);
  }
});
test("no line's colour is hard to see, on black or under a black line", () => {
  for (let nm = RANGE[0]; nm <= RANGE[1]; nm++) {
    const [r, g, b] = light(nm);
    const y = 0.2126 * r + 0.7152 * g + 0.0722 * b;
    assert.ok(Math.min(r, g, b) >= -1e-9 && Math.max(r, g, b) <= 1 + 1e-9, `${nm}`);
    assert.ok((y + 0.05) / 0.05 >= 4.5, `${nm}: ${y}`);
  }
  const [hot, cool] = [glowing(30000), glowing(4500)];
  assert.ok(hot[2] === 1 && hot[0] < 0.7 && cool[0] === 1 && cool[2] < 0.7);
});
