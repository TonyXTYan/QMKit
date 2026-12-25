// Quantum reference frames: what the demo says is what it does.
//
//     node tests/js/demos/reference-frames.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../../demos/all.js";
import { defaults } from "../../../demos/kit/define.js";
import { randomFrom } from "../../../demos/kit/run.js";
import { still } from "../../../demos/kit/still.js";
import { run } from "../../../demos/index.js";
import { enlarged, scene } from "../../../demos/parts/clock-picture.js";
import { SCHEMES, chance, ofThree, overlap, rates } from "../../../demos/parts/clock-schemes.js";
import * as qm from "../../../js/qmkit.js";
import { BINS as DISTANCES, Frames, carry, eased, lumps } from "../../../demos/reference-frames.js";

const settings = (more = {}) => ({ ...defaults(find("reference-frames")), ...more });
const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);
const total = (a) => a.reduce((s, v) => s + v, 0);

test("a jump is a third of a turn, and its picture ends where the library's change of frame puts the state", () => {
  for (const at of [[1.2, -0.7], [-2, 3]]) {
    const [a, b] = at;
    carry(at, 1).forEach((v, i) => near(v, [b - a, -a][i], 1e-12));
    carry(at, 3).forEach((v, i) => near(v, at[i], 1e-12));
    carry(carry(at, 0.37), -0.37).forEach((v, i) => near(v, at[i], 1e-12));
  }
  for (const [t, s] of [[0, 0], [0.4, 0], [1, 1], [1.3, 1], [3, 3]]) near(eased(t), s, 1e-12);
  const p = settings();
  const run = new Frames(p, { random: randomFrom(1) });
  const { x, n } = run.grid;
  // The state in A's frame at a point, from the lumps as the picture draws them, against the relabelled array.
  for (const [i, j] of [[95, 92], [80, 68], [103, 90]]) {
    const [a, b] = carry([x[i], x[j]], -1);
    let [re, im] = [0, 0];
    for (const l of lumps(p)) {
      const g = Math.exp(-((a - l.a) ** 2) / (4 * p.sharp ** 2) - (b - l.b) ** 2 / (4 * p.wide ** 2)) / Math.sqrt(2 * Math.PI * p.sharp * p.wide);
      re += (l.z[0] * g) / Math.SQRT2;
      im += (l.z[1] * g) / Math.SQRT2;
    }
    near(run.states[1].re[i * n + j], re, 1e-9);
    near(run.states[1].im[i * n + j], im, 1e-9);
  }
});
test("which frame sees entanglement is as the words say", () => {
  const terms = (more) => new Frames(settings(more), { random: randomFrom(1) }).terms;
  const [split, together, both] = ["split", "together", "both"].map((state) => terms({ state }));
  near(split[0], 1, 1e-9);
  assert.ok(split[1] > 1.95 && split[1] < 2.4, `A's view of A split: ${split[1]}`);
  near(together[0], 2, 1e-3);
  assert.ok(together[1] < 1.15, `A's view of A and B together: ${together[1]}`);
  near(both[0], 1, 1e-9);
  assert.ok(both[1] > 1.9 && both[2] > 1.5);
  // What is left for B comes from B's own spread, and fades as B gets sharper than A.
  assert.ok(split[2] > 2 && terms({ wide: 0.12, sharp: 0.5 })[2] < 1.05);
});
test("both frames measure the same distances", () => {
  for (const state of ["split", "together", "both"]) {
    const { distance, exact } = new Frames(settings({ state }), { random: randomFrom(4) }).frame();
    const [lab, own] = distance;
    near(lab.mean, own.mean, 4 * Math.hypot(lab.spread, own.spread) / Math.sqrt(3000));
    near(total(exact.p), 1, 1e-9);
    let [sum, bins] = [0, 0];
    for (let i = 0; i < DISTANCES; i++) {
      if (lab.bins[i] + own.bins[i] < 10) continue;
      sum += (lab.bins[i] - own.bins[i]) ** 2 / (lab.bins[i] + own.bins[i]);
      bins++;
    }
    assert.ok(sum / bins < 1.9, `χ² per bin ${sum / bins}`);
  }
});

// --- The clock at two heights ---------------------------------------------------------------------------------------------------
const C = 299792458;
const clock = (more = {}, t = 0) => {
  const it = run("reference-frames", { part: "clock", ...more });
  it.seek(t);
  return it;
};

test("a link or a slide that knows nothing of the clock still gets the jump", () => {
  const demo = find("reference-frames");
  assert.equal(defaults(demo).part, "jump");
  assert.ok(demo.simulate(settings(), { random: randomFrom(1) }) instanceof Frames);
  assert.equal(run("reference-frames", {}).end, 3);
});
test("the clock's lead is the proper time between two paths round a mass, with the moves up and down in it", () => {
  // Schwarzschild's metric. One path goes up and then waits, the other waits and then goes up, as in the paper. What each clock loses
  // against a far one is added up in small steps, always as a difference from 1, since the paths differ by a femtosecond.
  const [R, g, height, T, climb] = [6.371e6, 9.81, 10, 1.3, 0.7];
  const rs = (2 * g * R * R) / C ** 2;
  const lag = (h, v) => {
    const f = 1 - rs / (R + h);
    const x = -rs / (R + h) - (v / C) ** 2 / f;
    return x / (1 + Math.sqrt(1 + x));
  };
  const up = (t) => (t <= 0 ? [0, 0] : t >= climb ? [height, 0] : [height * Math.sin((Math.PI * t) / climb / 2) ** 2, ((height * Math.PI) / climb / 2) * Math.sin((Math.PI * t) / climb)]);
  const steps = 200000;
  const dt = (T + climb) / steps;
  let ahead = 0;
  for (let i = 0; i < steps; i++) {
    const t = (i + 0.5) * dt;
    ahead += (lag(...up(t)) - lag(...up(t - T))) * dt;
  }
  const { frame } = clock({ height }, T);
  near(ahead / frame.ahead, 1, 1e-4);
  near(frame.lead, 429228004229873 * frame.ahead, 1e-12);
});
test("the contrast is what is left of the path's coherence when path and clock evolve together", () => {
  // The clock's own energy is σx here, so that it does tick between its two states, and the upper path runs 7% faster.
  const [omega, faster] = [2 * Math.PI, 0.07];
  const H = new Float64Array(16);
  for (const [path, rate] of [[0, 1], [1, 1 + faster]]) for (const [a, b] of [[0, 1], [1, 0]]) H[4 * (2 * path + a) + 2 * path + b] = (omega / 2) * rate;
  const times = [0.4, 3, 7.1, 11, 14.3];
  const psi = { re: Float64Array.of(Math.SQRT1_2, 0, Math.SQRT1_2, 0), im: new Float64Array(4) };
  qm.matrix.evolve({ H: { re: H, im: new Float64Array(16) }, psi, t: times }).forEach(({ re, im }, i) => {
    const coherence = Math.hypot(re[0] * re[2] + im[0] * im[2] + re[1] * re[3] + im[1] * im[3], re[0] * im[2] - im[0] * re[2] + re[1] * im[3] - im[1] * re[3]);
    const { re: a, im: b } = overlap(faster * times[i]);
    near(2 * coherence, Math.hypot(a, b), 1e-9);
    near(Math.hypot(a, b), Math.abs(Math.cos(Math.PI * faster * times[i])), 1e-12);
  });
});
test("strontium's fringe is gone at 10.7 m × s and back at twice that", () => {
  const gone = C ** 2 / (2 * 429228004229873 * 9.81);
  near(gone, 10.672, 0.001);
  for (const height of [5, 10, 40]) {
    near(clock({ height }, gone / height).readings.contrast, 0, 1e-9);
    const back = clock({ height }, (2 * gone) / height);
    near(back.readings.contrast, 1, 1e-9);
    near(back.readings.turnsAhead, 1, 1e-9);
  }
  near(clock({ height: 2, tick: "helium" }, 5).readings.turnsAhead, (0.5 * 10) / 23.79, 1e-4);
  // The whole atom's phase, the way an atom interferometer has it: m g Δh T / ħ.
  near(clock({}, 1).frame.whole / ((86.9089 * 1.66053907e-27 * 9.81 * 10) / 6.62607015e-34), 1, 1e-8);
});
test("each level keeps a whole fringe, and together they make the one that is shown", () => {
  for (const upper of [20, 50, 90]) {
    const { frame } = clock({ upper }, 1.6);
    const turn = 2 * Math.PI * frame.lead;
    for (const x of [-0.4, 0, 0.15, 0.7]) {
      const [lower, higher] = [chance({ re: 1, im: 0 }, x), chance({ re: Math.cos(turn), im: Math.sin(turn) }, x)];
      near(lower, Math.cos(Math.PI * x) ** 2, 1e-12);
      near(chance(frame.overlap, x), (1 - upper / 100) * lower + (upper / 100) * higher, 1e-12);
    }
  }
  assert.equal(clock({ upper: 0 }, 1.6).readings.contrast, 1);
  assert.equal(clock({ gravity: 0 }, 4).readings.contrast, 1);
});
test("the words claim a lost fringe only where it is lost", () => {
  const demo = find("reference-frames");
  for (const upper of [1, 20, 49, 50, 51, 99]) {
    const it = clock({ upper }, 1.0672);
    const { story } = demo.tell(it.frame, it.params);
    assert.equal(/to be gone/.test(story), it.readings.contrast < 0.01, `${upper}%: ${story}`);
    assert.equal(/some of the fringe stays/.test(story), upper !== 50);
  }
  // Away from the exact half turn a balanced clock keeps some too, and a photon fades little by little.
  const { turns } = clock().frame;
  for (const [more, times] of [[{}, [0.4, 0.45, 0.49, 0.5, 0.55, 0.6, 1.5].map((lead) => lead / turns)], [{ scheme: "photon", fibre: 40000 }, [0.02, 0.05, 0.07, 0.1, 0.13]]]) {
    const seen = times.map((t) => {
      const it = clock(more, t);
      const gone = /(to be|fringe is) gone/.test(demo.tell(it.frame, it.params).story);
      assert.equal(gone, it.readings.contrast < 0.03, `${JSON.stringify(more)} at ${t}: ${it.readings.contrast}`);
      return gone;
    });
    assert.ok(seen.includes(true) && seen.includes(false));
  }
});
test("many parts at rates of their own fade like a bell curve and stay faded, and one comes back", () => {
  const each = rates(200);
  assert.ok(each[0] === 1 && each.every((r) => r >= 0.5 && r <= 1.5) && new Set(each).size === 200);
  const size = (lead, n) => Math.hypot(...Object.values(overlap(lead, { each: rates(n) })));
  near(size(0.02, 200), Math.exp((-((2 * Math.PI * 0.02) ** 2) * each.reduce((s, r) => s + r * r, 0)) / 8), 3e-3);
  for (let lead = 0.3; lead < 6; lead += 0.01) assert.ok(size(lead, 200) < 1e-3, `at ${lead}`);
  near(size(3, 1), 1, 1e-12);
});
test("a new height shows at the same time held, and another part of the lab starts anew", () => {
  const it = clock({ height: 5 }, 1.5);
  assert.equal(it.set({ height: 7.115 }), "kept");
  assert.equal(it.t, 1.5);
  near(it.readings.contrast, 0, 1e-3);
  assert.equal(it.set({ seen: "clock" }), "look");
  assert.equal(it.set({ part: "jump" }), "fresh");
  assert.ok(it.end === 3 && it.readings.schmidtLab > 0);
});

// Each scheme against its paper, or against the same thing worked out another way.
test("a clock started in flight keeps what Roura has for it, and the falling frame gets it from the tilt of the start", () => {
  // Strontium, 1 cm, started one second before the top: about 3 mrad.
  const { frame } = clock({ scheme: "falling", gap: 0.01, start: 0 }, 2);
  near(2 * Math.PI * frame.total, 2.943e-3, 2e-6);
  near(2 * Math.PI * frame.total, (2 * Math.PI * 429228004229873 * 9.81 * 0.01) / C ** 2, 1e-12);
  near(clock({ scheme: "falling", start: 1 }, 2).frame.total, 0, 1e-15);
  near(clock({ scheme: "falling", start: 1.5 }, 2).frame.total, -clock({ scheme: "falling", start: 0.5 }, 2).frame.total, 1e-15);
  for (const start of [0.2, 0.4, 1.3]) {
    const { frame: f } = clock({ scheme: "falling", start }, 2);
    const [lab, own] = ["lab", "clock"].map((seen) => scene(f, seen));
    const by = enlarged(f);
    // Both hands start from zero, each at its own flash, and end apart by the lead that counts.
    for (const { reads, from } of [...lab.paths, ...own.paths]) near(reads(from), 0, 1e-9);
    near(own.paths[1].reads(1) - own.paths[0].reads(1), by * f.total, 1e-9);
    near(lab.paths[1].reads(1) - lab.paths[0].reads(1), by * f.lead, 1e-9);
  }
});
test("the twins lose what Loriani and others have, and nothing if both travel", () => {
  const all = clock({ scheme: "twin" }, 1.3); // 1200 steps and 325 ms, nearly a full loss
  assert.ok(all.readings.contrast < 0.13, `${all.readings.contrast}`);
  near(clock({ scheme: "twin", kick: 580, leg: 0.35 }, 1.4).readings.contrast, 0.9, 0.02);
  near(clock({ scheme: "twin", route: "both" }, 1.3).readings.contrast, 1, 1e-12);
  // Proper time along the way in small steps, as a difference from the lab's time.
  const { speed, ahead, end } = all.frame;
  let behind = 0;
  for (let i = 0; i < 1000; i++) {
    const x = -((speed / C) ** 2);
    behind += (x / (1 + Math.sqrt(1 + x))) * (end / 1000);
  }
  near(behind / ahead, 1, 1e-9);
});
test("three places a kilometre apart show the bend of gravity as Covey and others have it", () => {
  const { frame } = clock({ scheme: "three" }, 28.2);
  near(frame.turns, 0.018, 5e-4);
  near(frame.contrast, 0, 5e-3);
  // Clocks at rest round a mass, from Schwarzschild's metric.
  const [R, g] = [6.371e6, 9.81];
  const slow = [0, 1000, 2000].map((h) => {
    const x = (-2 * g * R * R) / C ** 2 / (R + h);
    return x / (1 + Math.sqrt(1 + x));
  });
  const beats = [slow[1] - slow[0], slow[2] - slow[1]].map((v) => 518295836590863 * v);
  near(beats[0] / frame.beat, 1, 1e-6);
  near((beats[0] - beats[1]) / frame.turns, 1, 1e-6);
  // The chance from the state itself: three amplitudes of 1/3 with the clock in its upper level, taken together with those in the lower.
  for (const t of [0, 0.0031, 17.3, 28.2]) {
    const [a, b] = [frame.beat * t, (2 * frame.beat - frame.turns) * t].map((v) => 2 * Math.PI * v);
    const together = ((1 + Math.cos(a) + Math.cos(b)) ** 2 + (Math.sin(a) + Math.sin(b)) ** 2) / 9; // |⟨W|W with phases⟩|²
    near(ofThree(frame.beat * t, -frame.turns * t), (1 + together) / 2, 1e-9);
  }
});
test("a photon's two halves overlap as two pulses do, and do not meet again", () => {
  const { frame } = clock({ scheme: "photon" }, 0.05);
  const [late, w] = [frame.ahead, frame.width / 2]; // of a pulse that no longer overlaps by 1/e when it is 2w late
  let [sum, norm] = [0, 0];
  for (let t = -12; t < 12; t += 0.01) {
    const pulse = (s) => Math.exp(-(s * s) / 2);
    sum += pulse(t) * pulse(t - late / w);
    norm += pulse(t) ** 2;
  }
  near(frame.contrast, sum / norm, 1e-9);
  near(frame.ahead, (9.81 * 1000 * 0.05) / C ** 2, 1e-24);
  const { curve } = clock({ scheme: "photon", fibre: 40000, rise: 10000 }, 0).frame;
  assert.ok(curve.every((v, i) => !i || v <= curve[i - 1]) && curve.at(-1) < 1e-6);
});
test("a squeezed ion loses what the sum over its trap's levels gives, and gets it back", () => {
  near(clock({ scheme: "ion" }, 1).readings.contrast, 0.935, 0.01); // 0.93 in the paper, to second order
  for (const [squeeze, t] of [[0.5, 90], [1, 40], [1.4, 200]]) {
    const { frame } = clock({ scheme: "ion", squeeze }, t);
    // A squeezed ground state holds 2n quanta with a known chance, and each quantum turns the upper level's phase by the clouds' angle.
    let [p, re, im] = [1 / Math.cosh(squeeze), 0, 0];
    for (let n = 0; n < 2000; n++) {
      re += p * Math.cos(2 * n * 2 * Math.PI * frame.lead);
      im += p * Math.sin(2 * n * 2 * Math.PI * frame.lead);
      p *= ((2 * n + 1) / (2 * n + 2)) * Math.tanh(squeeze) ** 2;
    }
    near(frame.contrast, Math.hypot(re, im), 1e-9);
  }
  const { turns } = clock({ scheme: "ion" }).frame;
  near(clock({ scheme: "ion" }, 0.5 / turns).readings.contrast, 1, 1e-9);
  near(clock({ scheme: "ion", squeeze: 0 }, 150).readings.contrast, 1, 1e-12);
});
test("the clock's part draws and speaks without a hole, whatever is set", () => {
  const demo = find("reference-frames");
  const all = [{}, { height: 0.1 }, { height: 100, tick: "thorium" }, { tick: "helium" }, { tick: "caesium" }, { clocks: 2 }, { clocks: 1000 }, { upper: 0 }, { upper: 15 }, { upper: 100 }, { gravity: 0 }, { gravity: 25, height: 100, tick: "thorium" }];
  const others = [
    ...[{}, { start: 0 }, { start: 1 }, { start: 2, gap: 1, tick: "thorium" }, { gap: 0.01, tick: "caesium" }].map((p) => ({ scheme: "falling", ...p })),
    ...[{}, { route: "both" }, { kick: 10, leg: 0.05 }, { kick: 3000, leg: 1 }].map((p) => ({ scheme: "twin", ...p })),
    ...[{}, { apart: 0.1 }, { apart: 10 }].map((p) => ({ scheme: "three", ...p })),
    ...[{}, { rise: 10, fibre: 1000, pulse: 20 }, { rise: 10000, fibre: 40000, pulse: 2 }].map((p) => ({ scheme: "photon", ...p })),
    ...[{}, { squeeze: 0 }, { squeeze: 3, trap: 50 }].map((p) => ({ scheme: "ion", ...p })),
  ];
  assert.deepEqual([...new Set(["held", ...others.map((p) => p.scheme)])], Object.keys(SCHEMES));
  for (const more of [...all, ...others]) for (const seen of ["held", "falling"].includes(more.scheme ?? "held") ? ["lab", "clock"] : ["lab"]) for (const share of [0, 0.13, 0.5, 1]) {
    const it = clock({ ...more, seen });
    it.seek(share * it.end);
    const told = demo.tell(it.frame, it.params);
    for (const words of [told.story, told.key, ...told.figure, ...told.rows.flat()]) assert.ok(words === null || !/NaN|undefined|Infinity|null/.test(words), words);
    assert.deepEqual(structuredClone(it.frame), it.frame);
    if (share !== 0.13) continue;
    for (const [width, height] of [[1200, 560], [440, 260], [390, 500], [200, 125]]) for (const picture of ["stage", "chart"]) {
      const svg = still(demo, { params: it.params, time: it.t, width, height, picture });
      assert.ok(svg.length > 700 && !/NaN|undefined|Infinity/.test(svg.replace(/base64,[^"]*/g, "")), `${picture} at ${width} × ${height}`);
      for (const [, x, y] of svg.matchAll(/<text x="([-\d.]+)" y="([-\d.]+)"/g)) assert.ok(+x >= -1 && +x <= width + 1 && +y >= 0 && +y <= height + 6, `words at ${x}, ${y}`);
    }
  }
});
