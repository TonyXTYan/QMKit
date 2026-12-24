// Build the periodic table: the sums on atoms that are known by other means, the table against the one on the wall, and what a hand does.
//
//     node tests/js/demos/periodic.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle as watch } from "../page.mjs";
import { mount, run } from "../../../demos/index.js";
import { themes } from "../../../demos/kit/draw.js";
import { draw } from "../../../demos/kit/pictures.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { HARTREE, POINTS, REACH, RULES, agrees, field, level, pictures, radius, settleField, size, step } from "../../../demos/parts/atoms.js";
import { ELEMENTS, IONISATION, LISTED, REGULAR, SHELLS, ground, irregular, pour } from "../../../demos/parts/elements.js";
import { Periodic, TIME, aim, closes, depth, energyAt, given, lay, lightName, lineAt, message, place, shelves, strength, under, written } from "../../../demos/periodic.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (config) => Object.values(config).reduce((s, v) => s + v, 0);
const all = Array.from({ length: 118 }, (_, i) => i + 1);
const symbol = (z) => ELEMENTS[z - 1][0];
const number = (name) => ELEMENTS.findIndex(([it]) => it === name) + 1;

// --- what is known ------------------------------------------------------------------------------------------------------------------------
test("every ground state has as many electrons as the element's number, and none more than a subshell has states", () => {
  assert.equal(ELEMENTS.length, 118);
  assert.equal(new Set(ELEMENTS.map(String)).size, 118);
  assert.equal(IONISATION.length, LISTED);
  for (const z of all) {
    const config = ground(z);
    assert.equal(total(config), z, symbol(z));
    for (const [key, count] of Object.entries(config)) assert.ok(count > 0 && count <= SHELLS[key].room, `${symbol(z)} ${key}`);
    assert.equal(irregular(z), JSON.stringify(Object.entries(config).sort()) !== JSON.stringify(Object.entries(pour(z)).sort()), symbol(z));
  }
  assert.equal(all.filter(irregular).length, 20);
  assert.deepEqual(REGULAR.slice(0, 19).map(({ key }) => key), "1s 2s 2p 3s 3p 4s 3d 4p 5s 4d 5p 6s 4f 5d 6p 7s 5f 6d 7p".split(" "));
  assert.deepEqual([written("real", 24), written("real", 46), written("real", 29)], ["[Ar] 3d⁵ 4s¹", "[Kr] 4d¹⁰", "[Ar] 3d¹⁰ 4s¹"]);
  assert.deepEqual(["Fe", "Au", "U", "Og"].map(number), [26, 79, 92, 118]);
});
test("from one element to the next one subshell gains, and at most one electron moves over with it", () => {
  for (const z of all) {
    const [a, b] = [ground(z - 1), ground(z)];
    const moved = [...new Set([...Object.keys(a), ...Object.keys(b)])].map((key) => (b[key] ?? 0) - (a[key] ?? 0));
    assert.equal(moved.filter((v) => v > 0).length, 1, symbol(z));
    assert.ok(moved.filter((v) => v < 0).every((v) => v === -1) && moved.filter((v) => v < 0).length <= 1, symbol(z));
  }
});

// --- the sums --------------------------------------------------------------------------------------------------------------------------------
test("one electron alone has the levels of hydrogen, and the cloud that goes with them", () => {
  const V = field(5, new Float64Array(420), true);
  for (const it of REGULAR.filter(({ n }) => n < 6)) near(level(V, it, 5) / (-25 / (2 * it.n * it.n)), 1, 2e-4, it.key);
  near(size("alone", 1), 1.337, 0.03, "half of 1s"); // where (1 + 2r + 2r²)e^(−2r) = 1/2
  const { cloud, wave } = pictures("alone", 11, "3s");
  // The cloud is given per unit of √r, so its sum over √r is every electron there is.
  near(cloud.reduce((s, v) => s + v) * (Math.sqrt(REACH) / (POINTS - 1)), 11, 0.15, "electrons");
  near(radius(POINTS - 1), REACH, 1e-12);
  assert.equal(wave.slice(1).filter((v, i) => v * wave[i] < 0).length, 2, "3s changes sign twice");
});
test("a self-consistent field gives the energies that are known for it", () => {
  // The exchange-only local density approximation gives 1s of helium −0.517 hartrees.
  near(settleField(2, { "1s": 2 }).energies["1s"], -0.517, 2e-4);
  // Without exchange, two electrons that each feel only the other are the Hartree–Fock helium atom, −0.91796 hartrees.
  near(settleField(2, { "1s": 2 }, { exchange: false }).energies["1s"], -0.91796, 2e-4);
  // Where it starts from makes no difference.
  const again = settleField(26, ground(25));
  near(again.energies["3d"] * HARTREE, step("real", 26).levels.find(({ key }) => key === "3d").energy, 0.03);
});
test("the lowest level with room is the measured one for 109 of the 118 elements, and wrong for those that the notes name", () => {
  const wrong = all.filter((z) => !agrees(z)).map(symbol);
  assert.deepEqual(wrong, "Mn Tc La Gd Ra Ac Th Cm Lr".split(" "));
  const notes = run("periodic").demo.notes.map(([, text]) => text).join(" ");
  assert.match(notes, /109 of the 118/);
  assert.ok(notes.includes(`wrong for ${wrong.slice(0, -1).join(", ")} and ${wrong.at(-1)}`));
  // The one that everybody asks about.
  const potassium = step("real", 19).levels.map(({ key }) => key);
  assert.ok(potassium.indexOf("4s") < potassium.indexOf("3d"));
});
test("atoms grow at the start of a row and shrink along it, and shrink all the way if electrons can share a state", () => {
  for (const [end, start] of [[2, 3], [10, 11], [18, 19], [36, 37], [54, 55], [86, 87]]) assert.ok(size("real", start) > 2 * size("real", end), symbol(start));
  for (const z of [4, 5, 6, 7, 8, 9, 10]) assert.ok(size("real", z) < size("real", 3));
  for (let z = 2; z <= 118; z++) assert.ok(size("shared", z) <= size("shared", z - 1), `${z}`);
});

// --- the table --------------------------------------------------------------------------------------------------------------------------------
const rows = (rule) => {
  const out = [];
  for (let z = 1; z <= RULES[rule].last; z++) out[place(rule, z).row - 1] = (out[place(rule, z).row - 1] ?? 0) + 1;
  return out;
};
test("the real table has the rows and the columns of the one on the wall; without repulsion rows would be 2, 8, 18 and 32", () => {
  assert.deepEqual(rows("real"), [2, 8, 8, 18, 18, 32, 32]);
  assert.deepEqual(rows("alone"), [2, 8, 18, 32]);
  assert.equal(new Set(all.map((z) => JSON.stringify(place("real", z)))).size, 118, "no two on one square");
  const column = (name) => place("real", number(name)).column;
  for (const family of ["H Li Na K Rb Cs Fr", "Be Mg Ca Sr Ba Ra", "Sc Y Lu Lr", "Cu Ag Au Rg", "C Si Ge Sn Pb Fl", "F Cl Br I At Ts", "He Ne Ar Kr Xe Rn Og", "La Ac"]) {
    assert.equal(new Set(family.split(" ").map(column)).size, 1, family);
  }
  assert.deepEqual(all.filter((z) => closes("real", z)).map(symbol), "He Ne Ar Kr Xe Rn Og".split(" "));
  // The peaks of the measured energies are where rows end.
  for (const name of ["He", "Ne", "Ar", "Kr", "Xe", "Rn"]) assert.ok(IONISATION[number(name) - 1] > 2 * IONISATION[number(name)], name);
});

// --- the game --------------------------------------------------------------------------------------------------------------------------------
const game = (more = {}) => new Periodic({ rule: "real", clock: "race", ...more });
const says = (it) => message(it.frame(), it.params);
test("a full level turns an electron away, one too high falls, and both cost time; the right one costs none", () => {
  const it = game();
  it.begin();
  it.advance(5);
  assert.equal(it.left, TIME.race, "the clock waits for the first electron");
  it.drop("1s");
  it.drop("1s");
  assert.deepEqual([it.z, it.slips, it.left], [2, 0, TIME.race]);
  it.drop("1s");
  assert.deepEqual([it.z, it.slips, it.left, it.last.what], [2, 1, TIME.race - TIME.slip, "full"]);
  assert.match(says(it), /^1s is full: 2 states, 2 electrons\. No two can share one\. 2 s lost\.$/);
  it.drop("2p");
  assert.deepEqual([it.z, it.slips, it.last.what, it.last.key], [3, 2, "fell", "2s"], "it falls to where it belongs");
  assert.match(says(it), /falls from 2p to 2s and gives off light/);
  it.drop("7s"); // there is no such level in the picture
  assert.equal(it.z, 3);
  it.advance(1);
  assert.equal(it.left, TIME.race - 2 * TIME.slip - 1);
});
test("chromium takes an electron from 4s, and where the sums and nature differ either level will do", () => {
  const it = game({ clock: "calm" });
  it.begin();
  const build = (z) => {
    while (it.z < z) it.drop(it.next.right[0]);
  };
  build(23);
  it.drop("3d");
  assert.deepEqual([it.last.what, it.last.from], ["fits", "4s"]);
  assert.match(says(it), /^Chromium: one 4s electron moves over to 3d/);
  it.drop("3d"); // by the sums the lowest, but manganese fills 4s again
  assert.deepEqual([it.z, it.slips, it.last.what, it.last.key], [25, 0, "near", "4s"]);
  build(56);
  it.drop("5d");
  assert.deepEqual([it.z, it.slips, it.last.what], [57, 0, "fits"]);
  assert.match(says(it), /^Lanthanum: this one goes to 5d, out of the regular order/);
  build(118);
  assert.deepEqual([it.over, it.best, it.slips], [true, 118, 0]);
  it.drop("1s");
  assert.equal(it.z, 118, "nothing goes on after the end");
});
test("a race ends when the time is up, also on a slip; the best is kept, and after a while the show comes back", () => {
  const it = game();
  it.drop("1s"); // the first press ends the show
  assert.deepEqual([it.show, it.z], [false, 1]);
  it.drop("1s");
  it.advance(TIME.race + 1);
  assert.deepEqual([it.over, it.left, it.best, it.z], [true, 0, 2, 2]);
  it.begin();
  assert.deepEqual([it.over, it.z, it.left, it.best], [false, 0, TIME.race, 2]);
  it.drop("1s");
  it.advance(TIME.race - 1);
  it.drop("4f");
  assert.deepEqual([it.over, it.left], [true, 0]);
  it.advance(TIME.idle - 0.1);
  assert.equal(it.show, false);
  it.advance(0.2);
  assert.deepEqual([it.show, it.best], [true, 2]);
  it.set({ rule: "alone", clock: "race" }, ["rule"]);
  assert.equal(it.best, 0, "every kind of electron has a record of its own");
  it.set({ rule: "real", clock: "race" }, ["rule"]);
  assert.equal(it.best, 2);
});
test("the record goes up with the player, never with the show, and can be brought back or cleared", () => {
  const it = game({ clock: "calm" });
  it.recall({ "real calm": 3, "real race": 50 });
  it.begin();
  assert.match(says(it), /^The record is lithium, element 3\. Press the lowest level that has room\.$/);
  for (const [i, best] of [3, 3, 3, 4, 5].entries()) {
    it.drop(it.next.right[0]);
    assert.deepEqual([it.z, it.best, it.mark], [i + 1, best, 3], "also when the game is not over");
  }
  it.recall({ "real calm": 2 });
  assert.equal(it.best, 5, "the further one stands");
  it.begin();
  assert.equal(it.mark, 5);
  it.forget();
  assert.deepEqual([it.best, it.records], [0, {}]);
  const show = game();
  show.recall({ "real race": 7 });
  show.advance(9);
  assert.ok(show.z > 7 && show.best === 7);
  // What was reached before is outlined, with its letters.
  const drawn = (records) => {
    const run_ = run("periodic", { clock: "calm" }, { seed: 1 });
    run_.act("recall", records);
    run_.act("begin");
    return draw(run_.demo, run_, { theme: themes.dark, width: 1200, height: 700 });
  };
  assert.ok(drawn({ "real calm": 36 }).includes(">Kr<") && !drawn({ "real calm": 35 }).includes(">Kr<"));
});
test("an electron let go at any height falls to the lowest level with room, and what it loses leaves as light", () => {
  const it = game({ clock: "calm" });
  it.begin();
  it.release(0);
  assert.deepEqual([it.z, it.slips, it.last.what, it.last.key], [1, 1, "fell", "1s"]);
  near(it.last.lost, 13.606, 0.01, "hydrogen, from outside");
  assert.match(says(it), /^Too high: it falls to 1s and gives off light: 13\.6 eV, ultraviolet\.$/);
  it.begin();
  it.drop("2p");
  near(it.flash.lost, 10.204, 0.01, "Lyman alpha");
  it.release(-1e5);
  assert.deepEqual([it.z, it.last.what, it.slips], [1, "low", 2]);
  assert.match(says(it), /no state below 1s/);
  while (it.z < 10) it.drop(it.next.right[0]);
  it.release(-30); // between 2p, which is full, and 3s
  assert.deepEqual([it.z, it.last.what, it.config["3s"] ?? 0], [10, "low", 0]);
  assert.match(says(it), /every state down here is taken/);
  assert.doesNotThrow(() => it.frame());
  // Where nature disagrees with the sums, the height between the two is not held against the player.
  while (it.z < 24) it.drop(it.next.right[0]);
  const { levels, lowest, right } = it.next;
  const [a, b] = [lowest[0], right[0]].map((key) => levels.find((o) => o.key === key).energy);
  const { slips } = it;
  it.release((a + b) / 2);
  assert.deepEqual([it.z, it.last.what, it.last.key, it.slips], [25, "near", "4s", slips]);
  // Without a table that fills, and without repulsion, it is the same.
  for (const rule of ["alone", "shared"]) {
    const other = game({ rule, clock: "race" });
    other.begin();
    for (let i = 0; i < 20; i++) other.release(0);
    assert.ok(other.z === 20 && other.last.lost > 0 && other.left === TIME.race - 20 * TIME.slip, rule);
  }
});
test("a fall gives about the light that is measured: hydrogen, the noble gases and the alkali metals", () => {
  // The strongest line to the ground state, in eV, from the wavelengths in the NIST Atomic Spectra Database, both of a doublet taken together.
  const LINES = [["H", "2p", "1s", 10.2], ["He", "2p", "1s", 21.22], ["Li", "2p", "2s", 1.848], ["Ne", "3s", "2p", 16.8], ["Na", "3p", "3s", 2.104], ["Ar", "4s", "3p", 11.7],
    ["K", "4p", "4s", 1.615], ["Kr", "5s", "4p", 10.3], ["Rb", "5p", "5s", 1.58], ["Xe", "6s", "5p", 8.9], ["Cs", "6p", "6s", 1.43]];
  for (const [name, from, to, measured] of LINES) {
    const z = number(name);
    const at = (key) => step("real", z).levels.find((it) => it.key === key).energy;
    near(given("real", z, at(from), at(to)) / measured, 1, 0.1, name);
    near(given("real", z, 0, at(to)), IONISATION[z - 1], 1e-12, `${name}, from outside`);
  }
  assert.equal(given("real", LISTED + 1, -2, -8), 6, "nothing is measured there");
  assert.equal(given("alone", 2, -13.6, -54.4), 54.4 - 13.6);
  const it = game({ clock: "calm" });
  it.begin();
  it.drop("1s");
  it.drop("2p");
  near(it.last.lost, 21.6, 0.05, "as the notes say");
  assert.match(run("periodic").demo.notes.map(([, text]) => text).join(" "), /from 2p to 1s gives 21\.6 eV, and 21\.2 eV is measured/);
});
test("light has its name and its strength by its energy, and is drawn for every fall", () => {
  assert.deepEqual([0.5, 1.89, 2.55, 2.86, 10.2, 1000].map(lightName), ["infrared", "red", "blue", "violet", "ultraviolet", "X-rays"]); // 1.89, 2.55 and 2.86 are hydrogen's
  assert.ok([0, 0.1, 1, 3, 10, 25, 1e3].map(strength).every((v, i, list) => v >= 0 && (!i || v > list[i - 1])));
  const rings = (energy) => {
    const it = run("periodic", { clock: "calm" }, { seed: 1 });
    it.act("begin");
    it.act("release", energy, [0.5, 0.6]);
    it.advance(0.8);
    const svg = draw(it.demo, it, { theme: themes.light, width: 900, height: 600 });
    assert.doesNotMatch(svg, /NaN|undefined/);
    return svg;
  };
  assert.ok(rings(0).includes("13.6 eV") && rings(-13).includes("0.61 eV"));
  assert.ok(rings(0).length > rings(-13).length);
});
test("the show builds the whole table by itself, with one electron turned away and one that falls, and starts over", () => {
  const it = game();
  const seen = new Set();
  let time = 0;
  while (!it.over && time < 60) {
    it.advance(0.05);
    time += 0.05;
    if (it.last) seen.add(`${it.last.what} ${it.last.tried}`);
  }
  assert.ok(it.z === 118 && time < 25, `${it.z} in ${time} s`);
  assert.ok(seen.has("full 1s") && seen.has("fell 3d"));
  it.advance(TIME.rest + 0.1);
  assert.equal(it.z, 0);
  assert.equal(it.best, 0, "nobody has played");
});
test("the other two kinds of electron: any level of a shell will do, and 1s never fills", () => {
  const alone = game({ rule: "alone", clock: "calm" });
  alone.begin();
  for (const key of ["1s", "1s", "2p"]) alone.drop(key);
  assert.deepEqual([alone.z, alone.slips, alone.last.what], [3, 0, "fits"]);
  assert.deepEqual([alone.next.lowest, alone.next.right], [["2s", "2p"], ["2s", "2p"]]);
  assert.deepEqual(alone.config, { "1s": 2, "2p": 1 }, "it stays where the player put it");
  assert.equal(written("alone", 4, { "2p": 1, "1s": 2, "2s": 1 }), "… 2s¹ 2p¹");
  // Whatever order the levels of a row are filled in, every electron has a place of its own, and the picture can be drawn.
  const random = randomFrom(4);
  const free = run("periodic", { rule: "alone", clock: "calm" }, { seed: 1 });
  free.act("begin");
  while (!free.frame.over) {
    const { right, levels, z } = free.frame;
    free.act("drop", right[Math.floor(random() * right.length)]);
    const { frame } = free;
    assert.deepEqual([frame.z, frame.slips, total(frame.config)], [z + 1, 0, z + 1], `${levels.map(({ key }) => key)}`);
    assert.ok(frame.seat >= 0 && frame.seat < SHELLS[frame.key].room && frame.wave.every(Number.isFinite), `${z + 1} ${frame.key} ${frame.seat}`);
    if (z % 7 === 2) assert.doesNotMatch(draw(free.demo, free, { theme: themes.dark, width: 300, height: 180 }), /NaN|undefined/);
  }
  assert.deepEqual(free.frame.config, RULES.alone.config(60));
  assert.equal(new Set(free.frame.spots.map((it) => JSON.stringify(it))).size, 60);
  const shared = game({ rule: "shared", clock: "calm" });
  shared.begin();
  for (let i = 0; i < 118; i++) shared.drop("1s");
  assert.deepEqual([shared.z, shared.slips, shared.over], [118, 0, true]);
});

// --- the picture and the hand -------------------------------------------------------------------------------------------------------------------
const SIZES = [[1920, 1000], [1440, 800], [1024, 700], [768, 900], [390, 740], [360, 600], [440, 260]];
test("on any screen everything is inside the picture, levels keep apart, and a finger finds the level that it is put on", () => {
  assert.ok([0, -0.9, -13.6, -200, -1e5].map(depth).every((v, i, list) => v >= 0 && v <= 1 && (!i || v > list[i - 1])));
  for (const [w, h] of SIZES) {
    for (const rule of Object.keys(RULES)) {
      const it = game({ rule, clock: "calm" });
      it.begin();
      const state = () => ({ w, h, room: h > 300 ? 60 : 0, head: h > 300 ? 60 : 0, frame: it.frame(), params: it.params, keep: {} });
      while (!it.over) {
        const now = state();
        const L = lay(now);
        const list = shelves(L, now.frame, rule);
        for (const s of list) {
          assert.ok(s.y - s.r >= L.space.y - 1 && s.y + s.r <= h - now.room + 1, `${w} ${rule} ${it.z} ${s.key}`);
          assert.ok(s.lane.x >= 0 && s.lane.x + s.lane.w <= w + 0.5, `${w} ${s.key}`);
          assert.equal(under({ x: s.lane.x + s.lane.w / 2, y: s.y }, now), s.key, `${w} ${rule} ${it.z} ${s.key}`);
        }
        // Anywhere else, the height is an energy: the higher, the more.
        let last = Infinity;
        for (let y = L.space.y; y <= L.space.y + L.space.h; y += 7) {
          const { key, energy } = aim({ x: w / 2, y, touch: false }, now);
          assert.ok(key || (energy <= last && energy <= 0), `${w} ${rule} ${it.z} ${y}`);
          if (!key) last = energy;
        }
        assert.equal(aim({ x: w / 2, y: L.top }, now), null, "not on the table");
        // What can be pressed next is large enough for a finger, or for a mouse on a slide.
        for (const key of it.next.right) assert.ok(list.find((s) => s.key === key).r > (h > 300 ? 7 : 3), `${w}×${h} ${rule} ${it.z} ${key}`);
        for (let k = 0; k < (it.z < 30 ? 1 : 7) && !it.over; k++) it.drop(it.next.right[0]);
      }
      for (let z = 1; z <= RULES[rule].last; z++) {
        const L = lay(state());
        const [x, y] = L.at(place(rule, z));
        assert.ok(x >= 0 && x + L.tile <= w + 0.5 && y >= L.top - 0.5 && y + L.tile <= L.under + 0.5, `${w} ${rule} ${z}`);
      }
    }
  }
});
test("heights and energies turn into each other", () => {
  for (const e of [-0.7, -3.4, -13.6, -79, -81, -5e3, -1.6e5]) near(energyAt(depth(e)) / e, 1, 1e-9);
  assert.equal(energyAt(-0.1), 0);
});
test("the line that shows the time touches neither the buttons over it nor the table under it", () => {
  // On the site the buttons along the top end 56 points down, 12 and their 44, and the picture is told to keep 50 free.
  for (const [w, h] of SIZES) {
    const L = lay({ w, h, room: 50, head: 50 });
    assert.ok(lineAt(L) >= 56 + 2 && lineAt(L) + 3 <= L.top - 2, `${w} ${lineAt(L)} ${L.top}`);
  }
});
test("on a page: a press starts a game, presses and keys let electrons go, and a new game starts from nothing", async () => {
  parse('<body><div id="a"></div></body>');
  const view = mount($("a"), "periodic", { seed: 1, buttons: true, worker: false });
  watch([$("a")]);
  await pass(8);
  const { canvas } = view.main;
  const wait = async () => {
    await view.settled();
    await pass(2);
  };
  const { w, h } = { w: canvas.clientWidth, h: canvas.clientHeight };
  const r = canvas.getBoundingClientRect();
  const at = (key) => {
    const { room, head } = view.main;
    const L = lay({ w, h, room, head, params: view.params });
    const s = shelves(L, view.shown.frame, view.params.rule).find((it) => it.key === key);
    return { clientX: r.left + ((s.lane.x + s.lane.w / 2) * r.width) / w, clientY: r.top + (s.y * r.height) / h, pointerId: 1, pointerType: "touch", button: 0 };
  };
  const tap = async (key) => {
    const spot = at(key);
    canvas.fire("pointerdown", spot);
    canvas.fire("pointerup", spot);
    await wait();
  };
  assert.equal(view.shown.frame.show, true);
  await tap("1s");
  assert.deepEqual([view.shown.frame.show, view.readings.elements], [false, 0]);
  await tap("1s");
  assert.equal(view.readings.elements, 1);
  canvas.fire("keydown", { key: "s" });
  await wait();
  assert.equal(view.readings.elements, 2);
  await tap("1s");
  assert.deepEqual([view.readings.elements, view.readings.slips], [2, 1]);
  view.act("begin");
  await wait();
  assert.equal(view.readings.elements, 0);
  for (const key of ["ArrowUp", "Enter"]) canvas.fire("keydown", { key }); // the first arrow finds 1s
  await wait();
  assert.equal(view.readings.elements, 1);
  // Dragged from one level to a height where there is none, and let go there.
  const from = at("1s");
  const L = lay({ w, h, room: view.main.room, head: view.main.head, params: view.params });
  const now = { ...view.shown, w, h, room: view.main.room, head: view.main.head };
  const high = shelves(L, now.frame, "real").find(({ key }) => key === "1s").y;
  const y = Array.from({ length: 400 }, (_, i) => high - i).find((v) => aim({ x: w / 2, y: v, touch: false }, now)?.energy <= 0);
  const over = { ...from, clientX: r.left + r.width / 2, clientY: r.top + (y * r.height) / h, pointerType: "mouse" };
  canvas.fire("pointerdown", { ...from, pointerType: "mouse" });
  canvas.fire("pointermove", over);
  await wait();
  assert.equal(view.readings.elements, 1, "it is still in hand");
  canvas.fire("pointerup", over);
  await wait();
  assert.deepEqual([view.readings.elements, view.shown.frame.last.what, view.shown.frame.last.tried], [2, "fell", null]);
  // A finger on the table scrolls the page, and one that is taken away lets nothing go.
  const table = { ...from, clientY: r.top + ((L.top + 4) * r.height) / h };
  canvas.fire("pointerdown", table);
  assert.equal(canvas.fire("touchmove", { cancelable: true }).stopped ?? false, false);
  canvas.fire("pointerup", table);
  canvas.fire("pointerdown", from);
  canvas.fire("pointercancel", from);
  await wait();
  assert.equal(view.readings.elements, 2);
  view.destroy();
});
test("on the site, records are kept from one visit to the next, and cleared when asked", async () => {
  parse('<body><div id="a"></div><div id="b"></div></body>');
  const kept = new Map([["qmkit-periodic-records", '{"real race":36,"real calm":"x","alone race":-4}']]);
  const before = [globalThis.localStorage, globalThis.confirm];
  Object.defineProperty(globalThis, "localStorage", { configurable: true, value: { getItem: (k) => kept.get(k) ?? null, setItem: (k, v) => kept.set(k, v) } });
  globalThis.confirm = () => true;
  const view = mount($("a"), "periodic", { seed: 1, worker: false, params: { clock: "race" } });
  const box = $("b");
  view.demo.tools(view, box);
  const [words, clear] = box.children;
  watch([$("a")]);
  await pass(8);
  assert.equal(view.readings.best, 36);
  assert.match(words.textContent, /Real, 60 seconds.*krypton, element 36 of 118/);
  view.set({ clock: "calm" });
  view.act("begin");
  view.act("drop", "1s");
  await view.settled();
  await pass(2);
  assert.deepEqual(JSON.parse(kept.get("qmkit-periodic-records")), { "real race": 36, "real calm": 1 }, "what is not a record is left out");
  clear.fire("click");
  await view.settled();
  await pass(4);
  assert.deepEqual([kept.get("qmkit-periodic-records"), view.readings.best, clear.hidden], ["{}", 0, true]);
  view.destroy();
  Object.defineProperty(globalThis, "localStorage", { configurable: true, value: before[0] });
  globalThis.confirm = before[1];
});
