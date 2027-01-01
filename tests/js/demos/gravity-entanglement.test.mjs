// Entangled by gravity: the phases, what they entangle, what takes it away again, and what the picture says about it.
//
//     node tests/js/demos/gravity-entanglement.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { concurrence } from "../../../demos/density-matrix.js";
import { Pair, layoutOf, times } from "../../../demos/gravity-entanglement.js";
import { G, HBAR, WITNESS, amplitude, apart, bell, both, casimir, chances, distances, entanglement, entangles, hits, joint, known, mean, most, pairOf, pull, radius, verdict, witness } from "../../../demos/parts/gravity.js";

const demo = find("gravity-entanglement");
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const frameOf = (more, t = 1, seed = 1) => {
  const run = new Pair(settle(demo, more), { random: randomFrom(seed) });
  run.seek(t);
  return run.frame();
};
const shared = (phase) => [phase / 4, -phase / 4, -phase / 4, phase / 4];

test("the numbers of the 2017 proposal", () => {
  const rates = distances({ layout: "line", split: 250e-6, gap: 200e-6 }).map((r) => pull(1e-14, r));
  // Bose et al.: Δφ(near) + Δφ(far) from their equation 2, by hand
  const k = (G * 1e-28 * 2.5) / HBAR;
  near(joint(rates) * -2.5, k * (1 / 200e-6 + 1 / 700e-6 - 2 / 450e-6), 1e-12);
  near(joint(rates) * -2.5, 0.314, 5e-4);
  // Chevalier et al.: their witness works for a loss below 0.0627 a second there
  near(Math.abs(joint(rates)) / 2, 0.0627, 2e-4);
  // van de Kamp et al.: for diamond, ε = 5.7, gravity is ten times the Casimir–Polder attraction at 157 µm, whatever the mass
  for (const mass of [1e-15, 1e-14, 1e-12]) near(pull(mass, 157e-6) / casimir(radius(mass, 3500), 5.7, 157e-6), 10, 0.1);
});

test("two ways to the entanglement agree with a third, for any phase and any loss", () => {
  for (const phase of [0, 0.31, 1.7, Math.PI, 4, 6.1, -2.2]) {
    for (const keep of [1, 0.97, 0.7, 0.4, 0.1]) {
      const rho = pairOf(shared(phase), keep);
      near(entanglement(rho), known(phase, keep), 1e-9, `Φ ${phase}, kept ${keep}:`);
      near(concurrence(rho), known(phase, keep), 1e-6, `Wootters, Φ ${phase}, kept ${keep}:`);
      assert.equal(entangles(phase, -Math.log(keep)), known(phase, keep) > 1e-12);
      // the witness is four times the negative eigenvalue
      if (known(phase, keep) > 0) near(witness(WITNESS.map((n) => mean(rho, n)), -Math.sign(phase)), -2 * known(phase, keep), 1e-12);
      const all = chances(rho, 1.1, "Z");
      near(all.reduce((a, b) => a + b), 1, 1e-12);
    }
  }
  near(bell(pairOf(shared(Math.PI), 1)), 2 * Math.SQRT2, 1e-9);
  near(bell(pairOf(shared(0), 1)), 2, 1e-9);
  near(joint(apart([1, 2.5, -3, 7])), 0, 1e-12);
});

test("neither classical gravity entangles, whatever the settings, and without gravity only the Casimir attraction does", () => {
  for (const gravity of ["measured", "mean", "none"]) {
    for (const layout of ["line", "beside"]) for (const mass of [1, 30, 2000]) for (const gap of [40, 200, 900]) for (const t of [0.05, 0.3, 1]) {
      const f = frameOf({ gravity, layout, mass, gap, casimir: "off" }, t);
      assert.ok(f.entangled < 1e-9, `${gravity} ${layout} ${mass} ${gap}: ${f.entangled}`);
      assert.ok(f.witness > -1e-9);
    }
  }
  assert.ok(frameOf({ gravity: "none", gap: 70, held: 0.3 }, 0.5).entangled > 0.1);
  // the measuring gravity sits right on the edge: a hair less noise and there is entanglement
  const f = frameOf({ gravity: "measured", casimir: "off", pressure: -19 }, 0.02);
  assert.ok(known(f.phase, Math.exp(-0.99 * f.noise * f.time)) > 0);
});

test("the map is the chance of both upper exits, and its edges are each mass by itself", () => {
  for (const phase of [0, 0.7, Math.PI, 5, -2]) for (const keep of [1, 0.6]) {
    const rho = pairOf(shared(phase), keep);
    // A's phase at will and B's at 0, and the other way round, from the matrix itself
    for (const a of [0.3, 2, -4]) {
      near(both(phase, keep, a, 0), chances(rho, a, "X")[0], 1e-12);
      near(both(phase, keep, 0, a), chances(rho, a, "X")[0], 1e-12);
      // any two phases: half of 1 + cos X + sin Y on either side
      const b = 1.9;
      let sum = 1;
      for (const [p, u] of [["X", Math.cos(a)], ["Y", Math.sin(a)]]) {
        sum += u * mean(rho, `${p}I`);
        for (const [q, v] of [["X", Math.cos(b)], ["Y", Math.sin(b)]]) sum += u * v * mean(rho, p + q);
      }
      sum += Math.cos(b) * mean(rho, "IX") + Math.sin(b) * mean(rho, "IY");
      near(both(phase, keep, a, b), sum / 4, 1e-12);
      if (keep === 1) near(Math.hypot(...amplitude(phase, a, b)) ** 2, sum / 4, 1e-12);
    }
    // A's arrow for B left is −Φ/2 round the equator, and its length what is kept
    near((mean(rho, "XI") + mean(rho, "XZ")), keep * Math.cos(phase / 2), 1e-12);
    near((mean(rho, "YI") + mean(rho, "YZ")), -keep * Math.sin(phase / 2), 1e-12);
  }
});

test("counts are throws of the dice by the chances, and the same time gives the same counts", () => {
  const more = { runs: 20000, pressure: -14, pairs: 4000 };
  const f = frameOf(more, 0.4);
  assert.deepEqual(f.landed, frameOf(more, 0.4).landed);
  near(f.seen, f.witness, 4 * f.error);
  near(f.landed.length, f.tried / 4, 4 * Math.sqrt((f.tried * 3) / 16));
  // the dots lie where the map is bright: the mean of 4P over them is that of 16P² over all phases
  const got = f.landed.reduce((s, [a, b]) => s + 4 * both(f.phase, f.keep, a, b), 0) / f.landed.length;
  const g = f.keep * Math.cos(f.phase / 2);
  near(got, 1 + g * g + f.keep ** 4 / 4, 0.1);
});

test("the second picture says what the first one does", () => {
  const p = { layout: "line", split: 350e-6, density: 3510, eps: 5.7, near: true, pressure: 1e-14, temperature: 4, loss: 0 };
  for (const mass of [2, 10, 40, 300]) for (const gap of [60, 200, 500]) {
    const { why, time } = verdict({ ...p, mass: mass * 1e-15, gap: gap * 1e-6 });
    const f = frameOf({ mass, gap, split: 350, pressure: -14, casimir: "off", held: 1 }, 1);
    near(time * Math.abs(f.pull), Math.PI, 1e-9);
    if (why === "gas") assert.ok(f.gas >= Math.abs(f.pull) / 2);
    if (why === null) assert.ok(f.gas < Math.abs(f.pull) / 2 && gap > 107, "gravity cannot win below 107 µm");
  }
});

test("the 2017 proposal has the vacuum that it names, right at the limit by this rate of hits, and a better one lets it show", () => {
  const { "The 2017 proposal": named, "2017 in a better vacuum": better } = demo.presets;
  assert.deepEqual([named.pressure, named.temperature, named.held], [-15, 0.15, 2.5]);
  assert.deepEqual({ ...better, pressure: named.pressure }, named);
  const [as, free] = [frameOf(named), frameOf(better)];
  near(as.lost / (Math.abs(as.pull) / 2), 1.05, 0.03, "loss against its limit");
  assert.equal(as.entangled, 0);
  assert.match(demo.tell(as, named).story, /close call/);
  near(free.entangled, 0.163, 0.002);
});

test("where the Casimir force can entangle them the second picture says so, however fast the gas is", () => {
  const p = settle(demo, { mass: 10, split: 250, gap: 70, held: 0.1, temperature: 4, pressure: -13 });
  const f = frameOf(p);
  assert.ok(f.lost > Math.abs(f.pull) / 2, "gravity alone would lose");
  near(f.entangled, 0.3876, 1e-3);
  const at = { ...p, split: 250e-6, gap: 70e-6, mass: 1e-14, density: 1000 * p.density, pressure: 1e-13 };
  assert.equal(verdict({ ...at, near: true }).why, "casimir");
  assert.equal(verdict({ ...at, near: false }).why, "gas");
});

test("the most entanglement that the second picture promises is what the run reaches", () => {
  for (const more of [{}, { loss: 0.1 }, { loss: 0.3 }, { loss: 0.55, casimir: "off", pressure: -19 }]) {
    const { curve, rate, lost, held } = frameOf(more);
    const top = most(Math.abs(rate), lost);
    const best = Math.max(...curve);
    near(top.value, best, 2e-4, JSON.stringify(more));
    near(top.time, (curve.indexOf(best) * held) / (curve.length - 1), held / 100, "when");
  }
  near(most(1, 0).value, 1, 1e-12);
  near(most(1, 0).time, Math.PI, 1e-9);
  assert.deepEqual(most(1, 0.5), { value: 0, time: 0 });
});

test("a purer vacuum, a longer way and a colder start do what they should", () => {
  const at = { pressure: 1e-15, temperature: 4, size: 1e-6 };
  near(hits({ ...at, pressure: 2e-15 }), 2 * hits(at), 1e-12);
  near(hits({ ...at, temperature: 16 }), hits(at) / 2, 1e-12);
  assert.ok(frameOf({ pressure: -13.8 }, 1).entangled === 0);
  const beside = frameOf({ layout: "beside", casimir: "off" });
  assert.ok(Math.abs(beside.pull) > Math.abs(frameOf({ casimir: "off" }).pull)); // side by side is faster for these
});

test("every setting at its ends and every preset gives finite numbers, words and masses that do not overlap", () => {
  const usual = defaults(demo);
  const tries = [{}, ...Object.values(demo.presets)];
  for (const [name, p] of Object.entries(demo.params)) {
    if (p.kind === "range") tries.push({ [name]: p.min }, { [name]: p.max });
    else for (const [v] of p.options) tries.push({ [name]: v });
  }
  for (const more of tries) {
    for (const layout of ["line", "beside"]) {
      const p = settle(demo, { ...usual, ...more, layout });
      for (const t of [0, 0.5, 1]) {
        const f = frameOf(p, t);
        for (const [k, v] of Object.entries(demo.readings(f))) assert.ok(Number.isFinite(v), `${JSON.stringify(more)}: ${k} is ${v}`);
        assert.ok(f.entangled >= 0 && f.entangled <= 1 + 1e-9);
        assert.ok(Math.min(...f.apart) > 2 * f.size, "they would touch");
        assert.doesNotMatch(JSON.stringify(demo.tell(f, p)), /NaN|undefined|Infinity/);
      }
    }
  }
});

test("numbers read well", () => {
  assert.deepEqual([3e-14, 1e-14, 9.99e-15, 2.5e-3, 1e-17].map((v) => times(v)), ["3 × 10⁻¹⁴", "10⁻¹⁴", "10⁻¹⁴", "2.5 × 10⁻³", "10⁻¹⁷"]);
  for (const size of [{ w: 390, h: 850 }, { w: 360, h: 820 }, { w: 1000, h: 700 }, { w: 880, h: 560 }, { w: 1500, h: 1000 }, { w: 390, h: 500 }, { w: 360, h: 480 }]) {
    const { map, lab, arrows, curve } = layoutOf({ ...size, room: 50, head: 50 });
    for (const [w, h] of [[map.size, map.size], [lab.w, lab.h], [2 * arrows[2], 2 * arrows[2]], curve.slice(2)]) assert.ok(w > 55 && h > 50, `${JSON.stringify(size)}: ${w} by ${h}`);
    assert.ok(map.x + map.size <= size.w && curve[0] + curve[2] <= size.w && curve[1] + curve[3] <= size.h - 50);
  }
});

test("the arrow keys pull the masses, and the point of the second picture", () => {
  const { hand } = demo.pictures.stage;
  let params = settle(demo, {});
  const view = { set: (p) => (params = settle(demo, { ...params, ...p })) };
  const press = (key) => {
    const was = params;
    assert.equal(hand.key(key, { params }, view), true);
    return Object.fromEntries(["mass", "split", "gap"].map((name) => [name, Math.sign(params[name] - was[name])]));
  };
  assert.deepEqual(press("ArrowUp"), { mass: 0, split: 0, gap: 1 });
  assert.deepEqual(press("ArrowDown"), { mass: 0, split: 0, gap: -1 });
  assert.deepEqual(press("ArrowRight"), { mass: 0, split: 1, gap: 0 });
  assert.deepEqual(press("ArrowLeft"), { mass: 0, split: -1, gap: 0 });
  view.set({ show: "where" });
  assert.deepEqual([press("ArrowRight"), press("ArrowLeft")], [{ mass: 1, split: 0, gap: 0 }, { mass: -1, split: 0, gap: 0 }]);
  view.set({ gap: 1000 });
  press("ArrowUp");
  assert.equal(params.gap, 1000);
  assert.equal(hand.key("Enter", { params }, view), false);
});
