// Hanbury Brown-Twiss, a condensate, Stern-Gerlach, spin squeezing and teleportation: what each demo says is what it does.
//
//     node tests/js/five-demos.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../demos/all.js";
import { ATOMS, Cooling, trapOf } from "../../demos/condensate.js";
import { BINS, REACH, Shots, inBin } from "../../demos/hanbury-brown-twiss.js";
import { defaults } from "../../demos/kit/define.js";
import { Run, randomFrom } from "../../demos/kit/run.js";
import { SpinMap } from "../../demos/parts/phase-space.js";
import { bestTwist, results } from "../../demos/squeezing.js";
import { Beam, chances } from "../../demos/stern-gerlach.js";
import { STEPS, Teleporting, arrowOf } from "../../demos/teleportation.js";
import * as qm from "../../js/qmkit.js";

const settings = (name, more = {}) => ({ ...defaults(find(name)), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

// --- Hanbury Brown and Twiss -------------------------------------------------------------------------------------------------------------
for (const [words, more] of [["as it starts", {}], ["with a condensate", { four: "condensate" }], ["with a blurred detector", { blur: 300 }]]) {
  test(`atoms drawn from the many-atom state pair up as g⁽²⁾ says, ${words}`, () => {
    const p = settings("hanbury-brown-twiss", more);
    const run = new Shots(p, { random: randomFrom(4) });
    run.advance(220);
    for (const kind of ["four", "three"]) {
      const statistics = kind === "three" ? "fermions" : p.four === "condensate" ? "coherent" : "bosons";
      const g = (d) => qm.hbt.g2(d, { length: run.length[kind], statistics, blur: p.blur / 1000, axes: 2 });
      const measured = run.measured(kind);
      const misfit = total(measured.map((m, i) => ((m.value - inBin(g, i)) / m.error) ** 2)) / BINS;
      assert.ok(misfit > 0.15 && misfit < 2.6, `${kind}: χ² per bin ${misfit}`); // bins share their atoms, so it scatters more than usual
      near(run.tally[kind].atoms / run.done, run.mean[kind], 3.5);
    }
  });
}
test("the atoms of a slow shot arrive all over the detector, and not from one side to the other", () => {
  const run = new Shots(settings("hanbury-brown-twiss"), { random: randomFrom(9) });
  for (const kind of ["four", "three"]) {
    let [early, late] = [[], []];
    for (let k = 0; k < 40; k++) {
      const x = run.shot[kind].map(([v]) => v / run.side);
      const half = x.length >> 1;
      early.push(...x.slice(0, half));
      late.push(...x.slice(-half));
      run.advance(1);
    }
    near(total(early) / early.length, 0.5, 0.05, `${kind}, the first half:`);
    near(total(late) / late.length, 0.5, 0.05, `${kind}, the second half:`);
  }
});
test("helium-3 knows of itself over 4/3 of the length of helium-4, as in the experiment", () => {
  const { length, side } = new Shots(settings("hanbury-brown-twiss"), { random: randomFrom(1) });
  near(length.three / length.four, 4 / 3, 0.01);
  near(length.four, 0.56, 0.09, "Jeltes and others: 0.56 ± 0.08 mm,");
  near(length.three, 0.75, 0.13, "0.75 ± 0.07 mm,");
  assert.ok(side > 2 * REACH, "no pair is counted round the back");
});

// --- a condensate -------------------------------------------------------------------------------------------------------------------------
test("the landscape holds every atom, and its colour is the condensed share", () => {
  for (const push of ["yes", "no"]) {
    const run = new Cooling(settings("condensate", { push }), { random: randomFrom(1) });
    run.advance(0.8);
    const { data, grid, half, share } = run.frame();
    const cell = ((2 * half) / grid.nx) ** 2;
    let [all, cold] = [0, 0];
    for (let i = 0; i < data.length; i += 2) {
      all += data[i] ** 2 * run.peak * cell;
      cold += data[i] ** 2 * run.peak * cell * data[i + 1];
    }
    near(all / ATOMS, 1, 0.01);
    near(cold / ATOMS, share, 0.01);
  }
});
test("cooling grows the peak, and a flight turns the condensate inside out but leaves the thermal cloud round", () => {
  const cool = new Run(find("condensate"), {}, { seed: 1 });
  const seen = [0.1, 0.4, 0.7, 1].map((t) => {
    cool.seek(t);
    return cool.readings.fraction;
  });
  assert.ok(seen[0] === 0 && seen[1] > 0 && seen[2] > seen[1] && seen[3] > 0.95, `${seen}`);
  const fly = new Run(find("condensate"), { mode: "fly", temperature: 40, flight: 20 }, { seed: 1 });
  near(fly.readings.core, 5, 1e-9);
  fly.seek(1);
  assert.ok(fly.readings.core < 0.4 && Math.abs(fly.readings.cloud - 1) < 0.01, JSON.stringify(fly.readings));
  // A share of the critical temperature of about a microkelvin.
  near(trapOf(settings("condensate")).kTc / 1.380649e-23, 0.84e-6, 0.02e-6);
});

// --- Stern and Gerlach ----------------------------------------------------------------------------------------------------------------------
test("chains of magnets: the textbook numbers", () => {
  const of = (more) => chances(settings("stern-gerlach", more));
  near(of({ chain: 2, second: 60 }).beams[0], 0.75, 1e-14); // cos² 30°
  near(of({}).beams[1], 0.5, 1e-14, "asking sideways forgets up,");
  near(of({}).through, 0.25, 1e-14);
  near(of({ middle: "rejoin" }).beams[0], 1, 1e-14, "beams brought together unseen change nothing,");
  near(of({ middle: "look" }).beams[0], 0.5, 1e-14, "but looking does,");
  near(of({ second: 180 }).through, 0, 1e-14);
  const one = of({ atoms: "one", chain: 2, second: 90 }).beams;
  [0.25, 0.5, 0.25].forEach((v, i) => near(one[i], v, 1e-14));
});
for (const more of [{}, { second: 60, third: 120 }, { middle: "rejoin", second: 35, third: 70 }, { middle: "look", atoms: "one", second: 50, third: 20 }, { atoms: "classical", chain: 1 }, { atoms: "classical", chain: 2, second: 60 }]) {
  test(`atoms sent one by one land as they should: ${JSON.stringify(more)}`, () => {
    const run = new Beam(settings("stern-gerlach", more), { random: randomFrom(6) });
    run.advance(60000);
    const f = run.frame();
    near(f.landed / f.n, f.through, 4 * Math.sqrt((f.through * (1 - f.through)) / f.n));
    near(f.share, f.expected, 4 * f.error);
    if (f.spots) f.spots.forEach((v, i) => near(v / f.landed, f.beams[i], 4 * Math.sqrt((f.beams[i] * (1 - f.beams[i]) + 1e-9) / f.landed)));
    near(total(f.shape) * ((2 * 1.6) / f.shape.length), 1, 0.01);
    f.fans.forEach((fan) => near(total(fan), 1, 1e-12, "the beams drawn at each magnet share out all that reach it,"));
    const wide = (2 * 1.6) / f.bins.length;
    f.bins.forEach((v, i) => near(v / f.landed, f.shape[i] * wide, 0.012));
  });
}
for (const atoms of ["half", "one", "classical"]) {
  test(`with the second magnet upside down nothing gets through, and nothing is expected: ${atoms}`, () => {
    const run = new Beam(settings("stern-gerlach", { atoms, second: 180, third: 60 }), { random: randomFrom(6) });
    run.advance(5000);
    const f = run.frame();
    assert.deepEqual([f.landed, f.share, f.expected], [0, null, null]);
    assert.ok(f.shape.every((v) => v === 0) && f.through < 1e-12 && Number.isFinite(f.error));
    const { figure, rows } = find("stern-gerlach").tell(f, run.params);
    assert.ok(!/NaN|null|undefined/.test(JSON.stringify([figure, rows])));
  });
}
test("a classical smear is flat, where quantum atoms leave a gap", () => {
  const middle = (atoms) => {
    const { shape } = new Beam(settings("stern-gerlach", { atoms, chain: 1 })).frame();
    return shape[Math.floor(shape.length / 2)];
  };
  near(middle("classical"), 0.5, 0.02);
  assert.ok(middle("half") < 1e-6);
});

// --- squeezing -----------------------------------------------------------------------------------------------------------------------------
test("a noise below or above the limit is given as a size, since the words say which way", () => {
  const demo = find("squeezing");
  const run = new Run(demo, { reach: "cat" }, { seed: 1 });
  const said = [0.5, 4].map((share) => {
    run.seek(share * bestTwist(run.params.atoms));
    const { frame, params } = run;
    const [value, words] = demo.tell(frame, params).figure;
    near(Number(value.replace(" dB", "")), Math.abs(10 * Math.log10(frame.wineland)), 0.051);
    return words.split(" ")[0];
  });
  assert.deepEqual(said, ["below", "above"]);
});
/** The mean over the sphere of a map, with a weight, by the trapezium rule in φ and Clenshaw and Curtis's in θ. */
const average = (map, f) => {
  const [rows, columns] = [65, 128];
  let sum = 0;
  for (let i = 1; i < rows - 1; i++) {
    const a = (Math.PI * i) / (rows - 1);
    let w = 0;
    for (let k = 1; k < rows - 1; k += 2) w += Math.sin(k * a) / k;
    for (let j = 0; j < columns; j++) sum += ((4 * w * Math.sin(a)) / (rows - 1)) * f(map[i * columns + j], a, (2 * Math.PI * j) / columns);
  }
  return sum / (2 * columns);
};
test("the picture on the ball is the state: its norm, its purity and its mean, from the picture alone", () => {
  for (const [n, angle] of [[12, 0.4], [40, 0.08], [30, Math.PI / 2]]) {
    const state = qm.spin.twisted({ n, angle });
    const map = new SpinMap(n);
    const w = map.wigner(state);
    near(average(w, (v) => v) * (n + 1), 1, 1e-6);
    near(average(w, (v) => v * v) * (n + 1), 1, 1e-6, "a pure state,");
    const j = n / 2;
    near(average(w, (v, a, b) => v * Math.sin(a) * Math.cos(b)) * (n + 1) * Math.sqrt((j + 1) / j), qm.spin.twist({ n, angle }).mean, 1e-6);
    const q = map.husimi(state);
    near(average(q, (v) => v) * (n + 1), 1, 1e-6);
    assert.ok(Math.min(...q) >= 0 && Math.min(...w) < -0.02);
  }
});
test("results along the quiet and the loud direction have the variances of the closed form", () => {
  for (const n of [10, 40]) {
    const angle = bestTwist(n);
    const { tilt, least, most, wineland } = qm.spin.twist({ n, angle });
    for (const [a, want] of [[tilt + Math.PI / 2, least], [tilt, most]]) {
      const p = results(qm.spin.twisted({ n, angle }), n, a);
      near(total(p), 1, 1e-12);
      near(total(p.map((v, k) => v * (n / 2 - k))), 0, 1e-10);
      near(total(p.map((v, k) => v * (n / 2 - k) ** 2)) / (n / 4), want, 1e-10);
    }
    for (const off of [0.9, 1.1]) assert.ok(qm.spin.twist({ n, angle: off * angle }).wineland > wineland, "it is the best");
  }
});
test("twisted all the way it is a cat: only the first and the last result along x, half and half", () => {
  const n = 20;
  const { re, im } = qm.spin.twisted({ n, angle: Math.PI / 2 });
  const d = qm.spin.rotation({ j: n / 2, angle: Math.PI / 2 });
  const p = Array.from({ length: n + 1 }, (_, k) => {
    const [a, b] = [re, im].map((part) => total(Array.from(part, (v, m) => v * d[m * (n + 1) + k])));
    return a * a + b * b;
  });
  near(p[0], 0.5, 1e-10);
  near(p[n], 0.5, 1e-10);
});

// --- teleportation -------------------------------------------------------------------------------------------------------------------------
for (const [more, want] of [[{}, 1], [{ quality: 60 }, 0.8], [{ bits: "ignore" }, 0.5], [{ quality: 0 }, 0.5]]) {
  test(`runs that pass: ${JSON.stringify(more)}`, () => {
    const run = new Teleporting(settings("teleportation", { rate: 2000, ...more }), { random: randomFrom(9) });
    run.advance(20000);
    const f = run.frame();
    assert.equal(f.runs, 20000);
    assert.equal(f.expected, want);
    near(f.share, want, 4 * f.error);
    f.answers.forEach((v) => near(v / 20000, 0.25, 0.013)); // whatever is sent
  });
}
test("one run: Bob has no arrow, then four that cancel out, and at the end Alice's", () => {
  const p = settings("teleportation");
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
    const p = settings("teleportation", { quality });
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
