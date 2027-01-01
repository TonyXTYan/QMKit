// The cooling arcade: the atoms' data, the light against the library, clouds against the theory of Doppler cooling, the rounds, and what a hand does.
//
//     node tests/js/demos/cooling-arcade.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, run as pass, settle } from "../page.mjs";
import { mount, run } from "../../../demos/index.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { ATOMS, Cloud, Light, balance, fastest, lineOf, stops } from "../../../demos/parts/mot.js";
import { ROUNDS, Rounds, starsOf, worth } from "../../../demos/parts/mot-rounds.js";
import { plan } from "../../../demos/parts/mot-view.js";
import { cooling } from "../../../js/qmkit.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const demo = run("cooling-arcade").demo;
const own = (more = {}) => ({ ...defaults(demo), ...more });
const still = { detuning: -1, power: 0.3, gradient: 15, waist: 10 };

// --- the physics ------------------------------------------------------------------------------------------------------------------------------
test("the lines give the numbers of the published tables", () => {
  const { rubidium, sodium, helium } = Object.fromEntries(Object.keys(ATOMS).map((name) => [name, lineOf(name)]));
  near(rubidium.coldest, 145.57, 0.01, "Steck, µK");
  near(1e3 * rubidium.recoil, 5.8845, 1e-4, "mm/s");
  near(rubidium.isat, 1.66933, 1e-4, "mW/cm²");
  near(sodium.coldest, 235.03, 0.01);
  near(1e3 * sodium.recoil, 29.461, 1e-3);
  near(sodium.isat, 6.26, 1e-3);
  near(helium.coldest, 39, 0.1);
});
test("the light pushes as the library says, for slow atoms and fast ones", () => {
  const random = randomFrom(5);
  for (let i = 0; i < 300; i++) {
    const line = lineOf(["rubidium", "helium"][i % 2]);
    const set = { detuning: -6 * random() - 0.1, power: 6 * random() + 0.05, gradient: 40 * random(), waist: 6 + 8 * random() };
    const light = new Light(line, set);
    const far = i % 3 ? 1 : 0.01;
    const [at, v] = [6, 4 * line.slow].map((most) => Array.from({ length: 3 }, () => far * most * (2 * random() - 1)));
    const all = light.at(...at, ...v);
    const theirs = cooling.trap({ detuning: set.detuning, saturation: set.power, gradient: light.zeeman, waist: set.waist, k: light.doppler }).rates(at, v);
    theirs.forEach((rate, n) => near(light.beams[n], rate, 1e-3 * all, `beam ${n}`));
  }
});
test("clouds settle at the temperature of Doppler cooling, and light above the line drives them out", () => {
  for (const name of ["rubidium", "sodium"]) {
    const line = lineOf(name);
    const cloud = new Cloud(new Light(line, still), randomFrom(3));
    for (let i = 0; i < 300; i++) cloud.add(0, 0, 0, 0, 0, 0);
    cloud.run(500);
    let kelvin = 0;
    for (let i = 0; i < 12; i++) {
      cloud.run(50);
      kelvin += cloud.read().kelvin / 12;
    }
    near(kelvin / balance(line, still), 1, 0.06, name);
    assert.equal(cloud.n, 300);
    cloud.light.set({ ...still, detuning: 1 });
    cloud.run(2500);
    assert.ok(cloud.read().many < 30, "above the line hardly one is left");
  }
});
test("the fastest atom that is stopped: more for more light, none above the line, and it is stopped indeed", () => {
  const line = lineOf("rubidium");
  const reach = (more) => fastest(new Light(line, { ...still, ...more }));
  assert.ok(reach({ detuning: -4, power: 5 }) > 1.3 * reach({ detuning: -2, power: 1 }));
  assert.equal(reach({ detuning: 0.5 }), 0);
  const set = { detuning: -4, power: 5, gradient: 15, waist: 10 };
  const held = (speed) => {
    const cloud = new Cloud(new Light(line, set), randomFrom(1));
    for (let i = 0; i < 40; i++) cloud.add(-24, 0, 0, speed, 0, 0);
    cloud.run(2500);
    return cloud.n;
  };
  assert.ok(held(0.95 * reach(set)) > 36 && held(1.08 * reach(set)) < 4, `${held(0.95 * reach(set))}, ${held(1.08 * reach(set))}`);
});
test("an atom that is still flying is not taken for one that is stopped", () => {
  // Faint light and hardly any field: a helium atom at 20 m/s crosses it with nearly all its speed.
  const line = lineOf("helium");
  const light = new Light(line, { detuning: -0.5, power: 0.02, gradient: 2, waist: 10 });
  const ends = (v) => {
    let x = -24;
    for (const dt = 1e-4; x < 24 && v > 0.05 * line.slow; x += v * dt) v += light.push(x, v) * dt;
    return v;
  };
  const reach = fastest(light);
  assert.ok(ends(21) > 20.9 && !stops(light, 21));
  assert.ok(ends(0.97 * reach) <= 0.05 * line.slow && ends(1.03 * reach) > line.slow, `${reach}`);
});
test("pairs of helium atoms vanish at the rate that was measured, however small the cloud is, and other atoms do not", () => {
  // dN/dt = −β ∫n², and for a bell curve of width σ that is −βN²/(4π)^{3/2}σ³.
  for (const [name, size, weight] of [["helium", 0.12, 3e5], ["helium", 0.3, 5e6], ["rubidium", 0.12, 3e5]]) {
    const light = new Light(lineOf(name), still);
    const random = randomFrom(7);
    const bell = () => size * Math.sqrt(-2 * Math.log(1 - random())) * Math.cos(2 * Math.PI * random());
    let [share, tries, many] = [0, 300, 400];
    for (let i = 0; i < tries; i++) {
      const cloud = new Cloud(light, random, { weight });
      for (let k = 0; k < many; k++) cloud.add(bell(), bell(), bell(), 0, 0, 0);
      cloud.run(50, true);
      assert.equal(cloud.n, many - cloud.lost.pairs);
      share += cloud.lost.pairs / tries;
    }
    const wanted = name === "helium" ? (1.6e-10 * weight * 50 * new Cloud(light, random).dt * many * (many - 1)) / ((4 * Math.PI) ** 1.5 * size ** 3) : 0;
    near(share, wanted, 0.2 * wanted + 1e-9, `${name}, ${size} mm`);
  }
});

// --- the rounds -------------------------------------------------------------------------------------------------------------------------------
/** Plays a round with one set of hands, ten times a second. */
function play(game, hands, seed = 1) {
  const it = new Rounds(own({ game }), { random: randomFrom(seed) });
  it.begin();
  const { load, cool } = ROUNDS[game];
  for (let i = 0; i < 10 * (load + cool) + 2; i++) {
    it.set({ ...it.params, ...hands(it.since, it) }, ["detuning", "power", "gradient"]);
    it.advance(0.1);
  }
  return it;
}
const careless = () => ({ detuning: -2, power: 1, gradient: 15 });
const careful = (helium) => (since) => {
  if (since < 20) return helium ? { detuning: -10, power: 8, gradient: 40 } : { detuning: -6, power: 8, gradient: 22 };
  const late = Math.min((since - 20) / 5, 1);
  return { detuning: -6 + 5.3 * late, power: 8 * 0.006 ** late, gradient: helium ? 40 * 0.12 ** late : 15 };
};
for (const game of ["first", "metastable"]) test(`care pays in the round "${game}"`, () => {
  const [one, two] = [play(game, careless), play(game, careful(game === "metastable"))];
  assert.equal(one.phase, "over");
  assert.ok(two.result.points > 1.8 * one.result.points && two.result.stars > one.result.stars, `${one.result.points} and ${two.result.points}`);
  assert.equal(two.result.points, worth(two.result.many, two.result.kelvin, two.light.line.coldest));
});
test("every round shows itself, ends with a photograph, and shows itself again", () => {
  for (const [game, { load, cool }] of Object.entries(ROUNDS)) {
    if (!load) continue;
    const it = new Rounds(own({ game }), { random: randomFrom(2) });
    it.advance(load + cool + 0.5);
    assert.deepEqual([it.show, it.phase], [true, "over"], game);
    assert.ok(it.result.stars >= 1, `${game}: ${it.result.points}`);
    it.advance(6);
    assert.deepEqual([it.phase, it.result], ["load", null]);
  }
  assert.deepEqual([299, 300, 800, 5000].map((points) => starsOf("first", points)), [0, 1, 2, 3]);
});
test("a seed gives the same run however it is cut", () => {
  const [a, b] = [0, 1].map(() => new Rounds(own({ game: "drift" }), { random: randomFrom(9) }));
  a.advance(4);
  for (let i = 0; i < 97; i++) b.advance(4 / 97);
  assert.deepEqual(a.frame().at, b.frame().at);
  assert.equal(a.drift, b.drift);
});
test("without light the cloud of the free laboratory falls and spreads", () => {
  const it = new Rounds(own({ game: "free" }), { random: randomFrom(4) });
  it.advance(8);
  const before = it.frame();
  assert.ok(before.read.many > 20 && !before.show, `${before.read.many}`);
  it.drop(true);
  it.advance(1);
  assert.match(demo.tell(it.frame(), it.params).story, /falls and spreads/);
  assert.ok(it.frame().read.size === null || it.frame().read.size[0] > 1.3 * before.read.size[0]);
});
test("the panel says what is wrong", () => {
  const it = new Rounds(own(), { random: randomFrom(4) });
  assert.match(demo.tell(it.frame(), it.params).story, /show round/);
  it.set({ ...it.params, detuning: 1 }, ["detuning"]);
  assert.equal(it.show, false, "whoever takes hold of the light plays");
  assert.match(demo.tell(it.frame(), it.params).story, /above the atoms' frequency/);
  const { rows } = demo.tell(it.frame(), it.params);
  assert.equal(rows.find(([name]) => name.startsWith("Where kicks"))[1], "nowhere");
});

// --- hands -------------------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');
const spot = (clientX, clientY) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0 });
test("the band, the two sliders, the trap itself and the keys answer to a hand", async () => {
  const view = mount($("a"), "cooling-arcade", { seed: 2, buttons: true, play: false });
  settle([$("a")]);
  await pass(3);
  const { canvas, room, head } = view.main;
  for (const [name, value] of [["clientWidth", 900], ["clientHeight", 700]]) Object.defineProperty(canvas, name, { value });
  await pass(2);
  const { speeds, bars, scene } = plan({ w: 900, h: 700, room, head, hands: true });
  const drag = async (x, y, dx, dy) => {
    canvas.fire("pointerdown", spot(x, y));
    canvas.fire("pointermove", spot(x + dx, y + dy));
    canvas.fire("pointerup", spot(x + dx, y + dy));
    await view.settled();
    view.pause();
  };
  assert.equal(view.shown.frame.show, true);
  await drag(speeds.x + 50, speeds.y + 20, 0, -speeds.h / 4);
  assert.equal(view.shown.frame.show, false);
  near(view.params.detuning, -2 - 14.5 / 2, 0.02, "up is further below the line");
  for (const [bar, name, least, most] of [[bars[0], "power", 0.02, 10], [bars[1], "gradient", 2, 60]]) {
    await drag(bar.x + bar.w / 2, bar.y + bar.h / 2, 0, -bar.h / 2);
    near(view.params[name], most, 1e-9, name);
    await drag(bar.x + bar.w / 2, bar.y + bar.h / 2, 0, 0);
    near(view.params[name], Math.sqrt(least * most), 0.01 * most, name);
  }
  const { turn } = view.shown.frame;
  await drag(scene.x + 40, scene.y + 30, 20, 0);
  assert.notEqual(view.shown.frame.turn.yaw, turn.yaw);
  const { detuning, power } = view.params;
  canvas.fire("keydown", { key: "ArrowUp" });
  canvas.fire("keydown", { key: "s" });
  await view.settled();
  near(view.params.detuning, detuning - 0.2, 1e-9);
  assert.ok(view.params.power < power);
  const low = view.params.power;
  canvas.fire("keydown", { key: "W" });
  await view.settled();
  assert.ok(view.params.power > low, "with Caps Lock too");
  view.destroy();
});
