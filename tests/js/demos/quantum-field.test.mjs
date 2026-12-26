// A free field: the race, a poke, one wave and the vacuum of demos/parts/quantum-field.js against the closed forms of docs/quantum-field.md, and the lab's own doings.
//
//     node tests/js/demos/quantum-field.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { Field, share } from "../../../demos/quantum-field.js";
import { find } from "../../../demos/all.js";
import { qm } from "../../../demos/kit/qm.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { mount } from "../../../demos/index.js";
import { lookAt } from "../../../demos/parts/field-view.js";
import { between } from "../../../demos/parts/field-glass.js";
import { IN_JS } from "../../../demos/parts/field-work.js";
import {
  FINEST, HBARC, MOST, NEUTRAL_PION, PATCH, Pokes, RACE, RING, Race, SHEET, besselJ0, chanceOf, expected, pokeWave, ringsOf, seenIn, speedOf, throwVacuum, turning, vacuumOf, waveOf,
} from "../../../demos/parts/quantum-field.js";
import { $, parse, run as pass, settle } from "../page.mjs";

const { PI, abs, cos, exp, hypot, max, sin, sqrt } = Math;
const near = (a, b, by, words = "") => assert.ok(abs(a - b) <= by, `${words} got ${a}, wanted ${b} to ${by}`);
const sum = (list) => list.reduce((a, b) => a + b, 0);
const lab = find("quantum-field");
const field = (more = {}, seed = 1) => new Field({ ...Object.fromEntries(Object.entries(lab.params).map(([name, p]) => [name, p.value ?? p.default])), ...more }, { random: randomFrom(seed) });

/** The middle and the width of the packet of `one` of the two at `t`. */
function shape({ psi, grid: { x }, grid }, one, t) {
  const at = one.it.particle(psi, grid, t).psi;
  const density = at.re.map((v, j) => v * v + at.im[j] ** 2);
  const mean = (f) => sum(density.map((v, j) => v * f(x[j]))) / sum(density);
  const middle = mean((q) => q);
  return [middle, sqrt(mean((q) => (q - middle) ** 2))];
}

test("a packet goes at pc²/E, and at c without a mass", () => {
  near(speedOf(0, 250), 1, 0);
  near(speedOf(250, 250), Math.SQRT1_2, 1e-15);
  for (const mass of [600, 250, NEUTRAL_PION, 1]) {
    near(speedOf(mass, 250), (250 * HBARC) / HBARC / hypot(250, mass), 1e-15);
    near((turning(mass, 1.2 + 1e-5) - turning(mass, 1.2 - 1e-5)) / 2e-5, speedOf(mass, 1.2 * HBARC), 1e-9, "the slope of ω");
    assert.ok(1 - speedOf(mass, 250) <= (mass / 250) ** 2 / 2, "the bound for the lag");
    assert.ok(speedOf(mass, 250) < 1);
  }
});

test("in the race the middle of the packet is where the mean speed says, for every mass, and light's is at ct", () => {
  for (const mass of [0, NEUTRAL_PION, 300, 600]) {
    const race = new Race({ mass, momentum: 250, size: 3.5 });
    let before = -1;
    for (const t of [0, 17, 40]) {
      const { place, light } = race.at(t);
      near(shape(race, race.light, t)[0], t, 1e-9, "light"); // all of the track, more than shows
      near(shape(race, race.own, t)[0], place, 1e-9, `mass ${mass}`);
      near(light, t, 1e-12);
      if (mass === 0) near(place, light, 1e-12, "level");
      else if (t) assert.ok(light - place > before + 1e-3, "it falls further and further behind");
      before = light - place;
    }
  }
});

test("the lag goes to zero with the mass, as its square", () => {
  const lag = (mass) => { const r = new Race({ mass, momentum: 250, size: 7 }); return r.light.speed - r.own.speed; };
  near(lag(8) / lag(4), 4, 0.02);
  near(lag(4) / lag(2), 4, 0.01);
  assert.equal(lag(0), 0);
});

test("without a mass the packet keeps its shape, and with one it spreads", () => {
  const wide = (mass, t) => { const race = new Race({ mass, momentum: 250, size: 3 }); return shape(race, race.own, t)[1]; };
  near(wide(0, 0), 3, 1e-3);
  near(wide(0, 40), wide(0, 0), 1e-9);
  assert.ok(wide(250, 40) > 3.3);
});

test("the trail under the race is the same wave as the picture above it, and follows the mass", () => {
  const race = new Race({ mass: 250, momentum: 250, size: 3.5 });
  for (const mass of [250, 90, 0]) {
    race.set(mass);
    const row = 45;
    const { re, im } = race.at((RACE.end * row) / (RACE.rows - 1));
    const { data, wide } = race.trail;
    assert.equal(re.length, wide);
    for (let j = 0; j < wide; j += 7) {
      near(data[2 * (row * wide + j)], re[j], 1e-4);
      near(data[2 * (row * wide + j) + 1], im[j], 1e-4);
    }
  }
});

test("Bessel's function and the waves in a poke", () => {
  for (const [x, v] of [[0, 1], [1, 0.7651976865579666], [5, -0.1775967713143383], [2.404825557695773, 0], [20, 0.1670246643405832], [40, 0.0073668905842374], [100, 0.0199858503042232]])
    near(besselJ0(x), v, 1e-10, `J₀(${x})`);
  near(besselJ0(28 - 1e-9), besselJ0(28), 1e-9, "where the two ways meet");
  for (const z of [0, 1, 5.99, 6.01, 13, 30]) { // against the integral itself
    let by = 0;
    for (let i = 0; i < 4000; i++) { const r = (i + 0.5) / 4000; by += ((1 - r * r) ** 3 * besselJ0(z * r) * r) / 4000; }
    near(pokeWave(z), by, 2e-8, `z = ${z}`);
  }
});

/** The field without a mass, from the past: Poisson's formula for the sheet, φ = ∂/∂t [ (1/2π) ∫ φ₀/√(t² − s²) over the disc s < t ]. */
function byPoisson(r, t, a) {
  const start = (q) => (q < a ? (1 - (q / a) ** 2) ** 3 : 0);
  const inside = (T) => { // with s = T sin u, which takes the root away
    let all = 0;
    const [nu, nv] = [400, 240];
    for (let i = 0; i < nu; i++) {
      const u = ((i + 0.5) / nu) * (PI / 2);
      const s = T * sin(u);
      let round = 0;
      for (let j = 0; j < nv; j++) round += start(sqrt(r * r + s * s + 2 * r * s * cos((2 * PI * (j + 0.5)) / nv)));
      all += (T * sin(u) * round) / nv;
    }
    return (all * PI) / 2 / nu;
  };
  return (inside(t + 1e-3) - inside(t - 1e-3)) / 2e-3;
}
/** A list of radii read at r, as the balls of a sheet read it: one of the two balls along an edge is that far from the poke. */
const readAt = (list, r) => IN_JS.sheet([{ x: r - 1, y: -1, end: Infinity, fade: 1, list }], 2, 2)[0];
test("a poke without a mass is what Poisson's formula gives", () => {
  const a = 1.4;
  for (const t of [0.8, 3, 7]) {
    const rings = ringsOf(0, a, t);
    for (const r of [0, 0.6, 2, 3.4, 6.2]) near(readAt(rings, r), byPoisson(r, t, a), 4e-3, `r ${r}, t ${t}`);
  }
  const rest = ringsOf(300, a, 0);
  for (const r of [0, 0.4, 1, 1.6, 3]) near(readAt(rest, r), r < a ? (1 - (r / a) ** 2) ** 3 : 0, 2e-3, "at the start");
});

test("nothing gets out of the ring of light, whatever the mass: the sum over waves is as good as zero there by itself", () => {
  // On a line, by the library and without any cut: the same poke, which is zero outside.
  const grid = qm.Grid.periodic({ n: 2048, length: 40 });
  const push = grid.x.map((x) => (abs(x) < 1.4 ? (1 - (x / 1.4) ** 2) ** 3 : 0));
  for (const mass of [0, 1, 4]) {
    const { phi } = qm.field.scalar({ mass }).evolve(push, new Float64Array(2048), grid, 9);
    assert.ok(max(...phi.map((v, j) => (abs(grid.x[j]) > 1.4 + 9 ? abs(v) : 0))) < 1e-6, `outside, mass ${mass}`);
    assert.ok(max(...phi.map((v, j) => (abs(grid.x[j]) > 1.4 + 8 && abs(grid.x[j]) < 1.4 + 9 ? abs(v) : 0))) > 1e-3, "and right behind it there is something");
  }
  for (const mass of [0, NEUTRAL_PION, 600]) {
    for (const t of [2, 6]) {
      const a = 1.4;
      const rings = ringsOf(mass, a, t);
      rings.forEach((v, i) => { if (i * 0.2 > a + t) assert.equal(v, 0); });
      // On the sheet it is cut there, and may be: the sum over waves is zero by itself, to what the shortest waves left out are worth.
      const top = max(...rings.map(abs));
      for (const r of [a + t + 0.3, a + t + 2]) {
        let by = 0;
        for (let k = 0.025; k < 46 / a; k += 0.05) by += 0.05 * k * a * a * pokeWave(k * a) * besselJ0(k * r) * cos(turning(mass, k) * t);
        assert.ok(abs(by) < 2e-3 * top, `outside the ring: ${by}`);
      }
    }
  }
});

test("on the sheet itself nothing stands outside the ring either, wherever the poke and however young", () => {
  for (const [radius, x, y, t] of [[0.9, 0, 0, 0.15], [1.4, 1.3, -2.2, 3.33], [2.5, -4, 0.7, 6.01]]) {
    const p = new Pokes(radius);
    p.add(x, y, 0);
    const { heights } = p.at(NEUTRAL_PION, t, 37);
    let inside = 0;
    heights.forEach((v, q) => {
      const far = hypot(((q % 37) / 36 - 0.5) * 18 - x, (Math.floor(q / 37) / 36 - 0.5) * 18 - y);
      if (far >= radius + t) assert.equal(v, 0, `${far} from a poke that has got to ${radius + t}`);
      else inside = max(inside, abs(v));
    });
    assert.ok(inside > 0.01);
  }
});

test("a finer sheet has the same balls among its own, and the strokes show every so many", () => {
  const p = new Pokes(1.4);
  for (const [x, y, t] of [[0, 0, 0], [2.3, -4.1, 1], [-7, 8, 2.5]]) p.add(x, y, t);
  const [coarse, fine] = [37, 145].map((n) => p.at(NEUTRAL_PION, 6, n).heights);
  coarse.forEach((v, q) => near(fine[4 * (Math.floor(q / 37) * 145 + (q % 37))], v, 1e-6));
  assert.deepEqual([between(37, 20), between(73, 6), between(145, 3), between(289, 1.5), between(289, 0.1), between(47, 3)], [1, 2, 4, 8, 16, 2]);
});

test("without a mass the wave without a crest has no rungs, and the lab says so", () => {
  for (const quanta of [0, 3]) for (const state of ["ripple", "particle"]) {
    const f = field({ show: "modes", mass: 0, number: 0, quanta, state });
    assert.equal(sum(f.frame().chances), 0);
    const { story, figure } = lab.tell(f.frame(), f.params);
    assert.match(story, /no rungs/);
    assert.doesNotMatch(story, /lowest rung|Exactly|on average/);
    assert.equal(figure[0], "none");
  }
  assert.equal(sum(field({ show: "modes", mass: 1, number: 0, quanta: 3, state: "particle" }).frame().chances), 1);
});

test("pokes add up, and a hand's poke takes the place of the first", () => {
  const two = new Pokes(1.4);
  two.add(-3, 1, 0);
  const one = two.at(NEUTRAL_PION, 5).heights;
  two.add(2, -2, 3);
  const both = two.at(NEUTRAL_PION, 5).heights;
  const other = new Pokes(1.4);
  other.add(2, -2, 3);
  const alone = other.at(NEUTRAL_PION, 5).heights;
  both.forEach((v, i) => near(v, one[i] + alone[i], 1e-6));

  const f = field({ show: "poke" });
  f.seek(4);
  assert.equal(f.frame().fronts.length, 1);
  f.poke(3, 3);
  assert.deepEqual(f.frame().fronts.map(({ x, y }) => [x, y]), [[3, 3]]);
  f.poke(-3, 0);
  assert.equal(f.frame().fronts.length, 2);
  f.poke(40, 0); // off the sheet
  assert.equal(f.frame().fronts.length, 2);
  assert.equal(f.end, Infinity, "it goes on once a hand has poked");
});

test("one wave: Einstein's formula for a rung, and chances that make a whole", () => {
  for (const n of [0, 3, 8]) {
    const { energy, momentum, speed } = waveOf(NEUTRAL_PION, n);
    near(energy, hypot(momentum, NEUTRAL_PION), 1e-9);
    near(momentum, (2 * PI * HBARC * n) / RING, 1e-9);
    near(speed, momentum / energy, 1e-12);
  }
  const step = 0.01;
  const over = (g) => { let all = 0; for (let q = -12; q < 12; q += step) all += g(q) * step; return all; };
  for (const quanta of [0, 1, 3, MOST]) {
    near(over((q) => chanceOf("particle", quanta, 0.7, q)), 1, 1e-9);
    near(over((q) => q * q * chanceOf("particle", quanta, 0.7, q)), quanta + 0.5, 1e-9, "the haze widens with every quantum");
    near(over((q) => q * chanceOf("particle", quanta, 0.7, q)), 0, 1e-12, "no ball moves on average");
    near(over((q) => q * chanceOf("ripple", quanta, 0.7, q)), sqrt(2 * quanta) * cos(0.7), 1e-9, "in a ripple it does");
  }
  const { chances } = field({ show: "modes", quanta: 2, state: "ripple" }).frame();
  near(chances[2], 2 * exp(-2), 1e-15);
  assert.deepEqual(field({ show: "modes", quanta: 2, state: "particle" }).frame().chances, [0, 0, 1, 0, 0, 0, 0]);
});

test("empty space: many draws have the correlations that the sum over waves gives", () => {
  const random = randomFrom(5);
  const n = 13;
  for (const mass of [100, 500]) {
    const { correlation } = expected(mass, n);
    const mean = new Float64Array(correlation.length);
    const square = new Float64Array(correlation.length);
    const runs = 1500;
    for (let i = 0; i < runs; i++) seenIn(vacuumOf(mass, n, throwVacuum(random)), n).forEach((v, j) => { mean[j] += v / runs; square[j] += (v * v) / runs; });
    mean.forEach((v, j) => near(v, correlation[j], 4.5 * sqrt((square[j] - v * v) / runs), `mass ${mass}, ${j} apart`));
  }
});

test("empty space: a finer sheet keeps the long waves and adds short ones, and its energy grows eightfold", () => {
  const luck = throwVacuum(randomFrom(2));
  // The mean over all points of the coarse sheet's longest wave is the same number on both.
  const long = (n) => {
    const heights = vacuumOf(300, n, luck);
    let [a, b] = [0, 0];
    heights.forEach((v, i) => { const u = (2 * PI * (i % n)) / n; a += (v * cos(u)) / (n * n); b += (v * sin(u)) / (n * n); });
    return [a, b];
  };
  const [one, two] = [long(13), long(FINEST)];
  one.forEach((v, i) => near(v, two[i], 1e-7));
  near(expected(0, 47).energy / expected(0, 23).energy, (47 / 23) ** 3, 0.02);
  assert.ok(expected(0, 47).correlation[0] > expected(0, 23).correlation[0]);
  near(expected(0, 13).energy, (HBARC * sum(Array.from({ length: 169 }, (_, i) => 0.5 * ((2 * PI) / PATCH) * hypot((i % 13) - 6, Math.floor(i / 13) - 6)))) / PATCH ** 2, 1e-9);
});

test("the lab: what it reads out, and another measurement changes the sheet and nothing else", () => {
  const f = field({ mass: 0 });
  f.seek(30);
  near(lab.readings(f.frame()).behind, 0, 1e-12);
  near(lab.readings(f.frame()).speed, 1, 1e-12);
  f.set({ ...f.params, mass: 250 });
  assert.ok(lab.readings(f.frame()).behind > 5);
  assert.equal(f.t, 30, "a new mass does not start the race again");
  const v = field({ show: "vacuum" });
  const before = v.frame();
  v.again();
  const after = v.frame();
  assert.notDeepEqual(before.heights, after.heights);
  assert.deepEqual(before.correlation, after.correlation);
  assert.equal(share(1), "1");
  assert.equal(share(0.70711), "0.71");
  assert.equal(share(0.999993), "0.9999930");
});

test("a press on the sheet pokes it there, from wherever it is looked at, and a drag turns it", async () => {
  parse('<body><div id="a"></div></body>');
  for (const yaw of [0.52, -1.1]) {
    const view = mount($("a"), "quantum-field", { seed: 1, params: { show: "poke" }, play: false, yaw });
    settle([$("a")]);
    await pass(4);
    const { canvas, room, head } = view.main;
    const eye = () => lookAt({ w: canvas.clientWidth, h: canvas.clientHeight, room, head, angle: view.main.table }, SHEET.size, 2.2);
    const fire = (type, [clientX, clientY]) => canvas.fire(type, { clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0 });
    const at = eye().put(3, -2, 0);
    fire("pointerdown", at);
    fire("pointerup", at);
    await view.settled();
    view.pause();
    const { fronts } = view.shown.frame;
    assert.equal(fronts.length, 1, "in the place of the one that was there");
    near(fronts[0].x, 3, 1e-9);
    near(fronts[0].y, -2, 1e-9);
    // Further than a press shakes, and it is the view that moves.
    fire("pointerdown", at);
    for (const by of [5, 40, 90]) fire("pointermove", [at[0] - by, at[1]]);
    fire("pointerup", [at[0] - 90, at[1]]);
    await view.settled();
    assert.equal(view.shown.frame.fronts.length, 1);
    near(view.main.table.yaw, yaw + 0.006 * 85, 1e-9);
    view.destroy();
  }
});
