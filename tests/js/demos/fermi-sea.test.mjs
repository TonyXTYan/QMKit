// The Fermi sea: atoms on levels against every filling there is, two gases that touch against the virial theorem and the published limits, and the lab's own numbers.
//
//     node tests/js/demos/fermi-sea.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { MOST, energyOf, forcesOf, kindsOf, pairAt } from "../../../demos/fermi-sea.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { Run } from "../../../demos/kit/run.js";
import { above, bosons, fermions, heat, means } from "../../../demos/parts/fillings.js";
import { atoms, fieldFor, lengthIn, pairs } from "../../../demos/parts/isotopes.js";
import { ALONE, climb, mixes, spinsMix, through, trapped, withBosons, withSpins } from "../../../demos/parts/mixture.js";

const near = (a, b, by, words = "") => assert.ok(Math.abs(a - b) <= by, `${words} got ${a}, wanted ${b} to ${by}`);
const demo = find("fermi-sea");
const frameOf = (params, time) => {
  const run = new Run(demo, params, { seed: 3 });
  run.seek(time);
  return [run.frame, run.params];
};

test("the mean fillings are the sums over every way to fill the levels, for bosons and for fermions", () => {
  const [levels, q] = [26, 0.55];
  for (const n of [1, 2, 3, 4]) {
    for (const [kind, apart] of [["bosons", 0], ["fermions", 1]]) {
      const [held, sums] = [new Float64Array(levels), [0, 0]];
      const fill = (from, left, taken, energy) => {
        if (left === 0) {
          const w = q ** energy;
          sums[0] += w;
          sums[1] += w * energy;
          for (const level of taken) held[level] += w;
          return;
        }
        for (let level = from; level < levels; level++) fill(level + apart, left - 1, [...taken, level], energy + level);
      };
      fill(0, n, [], 0);
      const mean = means(n, q, levels)[kind];
      for (let i = 0; i < 12; i++) near(mean[i], held[i] / sums[0], 2e-4, `${kind}, ${n} atoms, level ${i}:`);
      near(heat(n, q) + (apart * n * (n - 1)) / 2, sums[1] / sums[0], 2e-3, `${kind}, ${n} atoms, energy:`);
    }
  }
});

test("a draw of the fillings has the chances that the weights q^energy give, and cooling lets no atom rise", () => {
  const q = 0.6;
  const seen = new Map();
  const m = 60; // luck on a grid of midpoints, so that no chance is left in the test
  for (let i = 0; i < m; i++) for (let j = 0; j < m; j++) for (let k = 0; k < m; k++) {
    const key = above([(i + 0.5) / m, (j + 0.5) / m, (k + 0.5) / m], q).join();
    seen.set(key, (seen.get(key) ?? 0) + 1 / m ** 3);
  }
  const ways = (1 - q) * (1 - q ** 2) * (1 - q ** 3);
  for (const quanta of [[0, 0, 0], [1, 0, 0], [1, 1, 0], [2, 1, 0], [1, 1, 1]]) near(seen.get(quanta.join()), ways * q ** quanta.reduce((a, b) => a + b), 0.012, quanta.join());
  const luck = Array.from({ length: MOST }, (_, i) => ((i * 0.618) % 1) * 0.999);
  let last = above(luck, 0.95);
  for (let s = 0.9; s > 0; s -= 0.05) {
    const now = above(luck, s);
    now.forEach((v, i) => assert.ok(v <= last[i]));
    assert.equal(new Set(fermions(now)).size, MOST, "one fermion in a level");
    assert.deepEqual(fermions(now).map((v, i) => v - (MOST - 1 - i)), bosons(now));
    last = now;
  }
  assert.deepEqual(fermions(above(luck, 0)), Array.from({ length: MOST }, (_, i) => MOST - 1 - i));
});

test("a place's two densities have the chemical potentials that they should, and mix up to the published density and no further", () => {
  for (const [q, top] of [[0.2, 1], [0.3333, 1], [1e-9, 1], [0.05, 0.6]]) {
    const k = climb(q, top);
    near(k * k - (2 * k ** 3) / (3 * top), q, 1e-15);
    assert.ok(k <= top);
  }
  assert.equal(climb(0.34, 1), null);
  for (const [f, s, b, c] of [[1, 0.3, 0.02, 0.05], [0.6, 0.5, 0.3, -0.2], [0.4, 1, 0.1, 0.02]]) {
    const [k, n] = withBosons(f, s, b, c);
    near(k * k + c * n, f, 1e-9);
    near(b * n + c * k ** 3, s, 1e-9);
    assert.ok(k < mixes(b, c));
  }
  for (const [f, s, c] of [[1, 0.8, 0.3], [1, 1, -0.2], [0.5, 0.9, 0.2]]) {
    const [k, n] = withSpins(f, s, c);
    near(k * k + c * n, f, 1e-9);
    near(Math.cbrt(n) ** 2 + c * k ** 3, s, 1e-9);
  }
  assert.equal(withSpins(5, 5, -1), null);
  // c = 4k°a/3π, so two spin states of one density part at k·a = π/2: Stoner's limit.
  near(spinsMix((4 / (3 * Math.PI)) * 0.2) * 0.2, Math.PI / 2, 1e-12);
});

test("two gases in a trap hold the atoms they should and keep the virial theorem, also where one ends or jumps", () => {
  const cases = [{ ratio: 1, b: 0.008, c: 0.02 }, { ratio: 3, b: 0.02, c: -0.03 }, { ratio: 0.1, b: 0.003, c: 0.12 }, { ratio: 0.5, c: 0.25 }, { ratio: 3000, c: 0.02 }, { ratio: 2000, b: 0.004, c: -0.002 }, { ratio: 500, b: 0.01, c: 0.02 }, { ratio: 1, c: -0.2 }];
  for (const { ratio, b = null, c } of cases) {
    const it = trapped({ ratio, b, c });
    assert.ok(!it.why, JSON.stringify({ ratio, b, c }));
    const h = it.r[1];
    const sum = (f) => it.r.reduce((all, r, i) => all + 4 * Math.PI * r * r * h * f(it.first[i], it.second[i], r), 0);
    const loose = it.jumps.length ? 0.06 : 2e-3;
    near(sum((x) => x) / ALONE, 1, loose, "the first kind:");
    near(sum((_, y) => y) / ALONE / ratio, 1, loose, "the second:");
    // Stretching the whole cloud a little changes its energy by nothing: 2·(kinetic) + 3·(contact) = 2·(trap).
    const motion = sum((x, y) => 0.6 * (x ** (5 / 3) + (b === null ? y ** (5 / 3) : 0)));
    const touch = sum((x, y) => c * x * y + (b === null ? 0 : (b * y * y) / 2));
    const trap = sum((x, y, r) => r * r * (x + y));
    near((2 * motion + 3 * touch) / (2 * trap), 1, loose, "virial:");
    // A picture from the side holds as many.
    const column = through(it, it.first);
    let seen = 0;
    const far = it.r.at(-1);
    for (let i = 0; i < 400; i++) seen += (2 * Math.PI * (i + 0.5) * far ** 2 * column(((i + 0.5) / 400) * far)) / 400 ** 2;
    near(seen / ALONE, 1, 0.03, "from the side:");
  }
  const wide = trapped({ ratio: 0.1, b: 0.003, c: 0.12 });
  assert.equal(wide.first[0], 0, "a strong push leaves no fermion in the middle");
  assert.equal(wide.jumps.length, 1);
  const none = trapped({ ratio: 1.5, b: 0.01, c: -0.5 });
  assert.equal(none.why, "collapse");
  assert.ok(Math.abs(none.most) > 0 && Math.abs(none.most) < 0.5);
  assert.equal(trapped({ ratio: 1, c: 1 }).why, "strong");
  // Two spin states go on up to Stoner's limit in the middle, whatever way the force got there.
  const near_ = trapped({ ratio: 1, c: 0.6 });
  assert.ok(!trapped({ ratio: 1, c: 0.65, from: near_ }).why);
  const most = [null, near_].map((from) => trapped({ ratio: 1, c: 1, from }).most);
  near(most[0], most[1], 2e-3, "the limit from another start:");
  const last = trapped({ ratio: 1, c: 0.998 * most[0] });
  near(Math.cbrt(last.first[0]) * 1.5 * last.c, 1, 0.02, "how near to the limit it gets:");
});

test("an atom is a fermion if its neutrons are odd in number, and every pair has a fermion first and says where its value is from", () => {
  const protons = { He: 2, Li: 3, Na: 11, K: 19, Rb: 37, Sr: 38, Yb: 70 };
  for (const { symbol, mass, fermion, name } of Object.values(atoms)) {
    const [, element] = symbol.match(/([A-Z][a-z]?)/);
    const all = Math.round(mass / 1.66053906892e-27);
    assert.equal((all - protons[element]) % 2 === 1, fermion, name);
    assert.ok(name.endsWith(`-${all}`));
  }
  for (const [id, it] of Object.entries(pairs)) {
    assert.ok(atoms[it.first].fermion && (it.first === it.second || !atoms[it.second].fermion), id);
    assert.equal(id, `${it.first}-${it.second}`);
    assert.ok(/\d{4}\)/.test(it.from) && it.states && it.field, id);
    assert.equal(Boolean(it.own), !atoms[it.second].fermion, id);
    if (it.tuned) near(lengthIn(it.tuned, fieldFor(it.tuned, 900)), 900, 1e-6);
  }
});

test("the forces in the lab's units are those of the SI", () => {
  const p = defaults(demo);
  const [one, two] = kindsOf(p);
  const { ratio, k, b, c, E } = forcesOf(p);
  const hbar = 1.054571817e-34;
  near(E / (hbar * Math.cbrt(one.gas.radial ** 2 * one.gas.axial) * Math.cbrt(6 * p.fermions)), 1, 1e-9);
  near(ratio, p.partners / p.fermions, 1e-12);
  const [a, own] = [p.between, p.own].map((v) => v * 5.29177210544e-11);
  near(b / ((4 / (3 * Math.PI)) * (one.mass / two.mass) * k * own), 1, 1e-9);
  near(c / ((2 / (3 * Math.PI)) * (1 + one.mass / two.mass) * k * a), 1, 1e-9);
  near(one.mass * one.gas.radial ** 2, two.mass * two.gas.radial ** 2, 1e-20, "one potential for both:");
});

test("the two clouds: the energies end where they should, and the camera sees every atom", () => {
  const [warm] = frameOf({ mode: "clouds", hottest: 3 }, 0);
  for (const kind of warm.kinds) near(kind.energy / (3 * warm.warm), 1, 0.01, "a warm gas:");
  const [cold] = frameOf({ mode: "clouds" }, 1);
  near(cold.kinds[0].energy, 0.75, 0.02);
  assert.ok(cold.kinds[1].energy < 1e-3 && cold.kinds[1].condensed > 0.99);
  const [boson] = [kindsOf(defaults(demo))[1]];
  const Tc = boson.gas.kTc;
  near(energyOf(boson, Tc * (1 - 1e-9)) / energyOf(boson, Tc * (1 + 1e-9)), 1, 1e-6, "no jump where it condenses:");
  for (const kind of cold.kinds) {
    const cell = ((2 * cold.half[0]) / 176) * ((2 * cold.half[1]) / cold.ny);
    near((kind.image.reduce((a, b) => a + b) * cell) / 5e5, 1, 0.01, kind.name);
  }
});

test("helium-4 pushes helium-3 out, potassium and rubidium collapse with enough atoms, and pairs form only when far colder", () => {
  const [he] = frameOf({ mode: "mixture" }, 1);
  assert.ok(!he.gone && he.share < 0.15 && he.middle[0] < 0.2 * he.free.first[0]);
  const [gone, p] = frameOf(demo.presets["Too much pull"], 1);
  assert.equal(gone.gone, "collapse");
  assert.ok(gone.limit.a < -150 && gone.limit.a > -215, `${gone.limit.a}`);
  assert.match(demo.tell(gone, settle(demo, p)).story, /no such gas/);
  near(pairAt(0.2), 0.277 * Math.exp(-Math.PI / 0.4), 1e-6);
  const [shell] = frameOf(demo.presets["A shell of lithium"], 1);
  assert.equal(shell.middle[0], 0);
  assert.equal(frameOf({ mode: "mixture", pair: "yb173-yb173", between: 1500, across: 2000 }, 1)[0].gone, "strong");
  const pairs_ = (partners) => {
    const [frame, params] = frameOf({ mode: "mixture", pair: "li6-li6", fermions: 1e6, partners }, 1);
    return demo.tell(frame, params).rows.find(([name]) => name === "Pairs would form below")[1];
  };
  assert.match(pairs_(1e6), /Fermi temperature/);
  assert.match(pairs_(1e4), /as many atoms of each spin/, "the formula for pairs is for two equal Fermi seas");
});
