// The Noether lab: every law is worked out from the Lagrangian on the sheet, what it calls kept is kept by the motion, and what it calls broken changes at the rate that its term gives.

import assert from "node:assert/strict";
import noether from "../../../demos/noether.js";
import { defaults, settle } from "../../../demos/kit/define.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { Run } from "../../../demos/kit/run.js";
import { LAWS, WIDTH, floorAt, holds, lawIn, lawOf } from "../../../demos/parts/noether.js";
import { breaking, mending } from "../../../demos/parts/noether-ball.js";
import { compare } from "../../../demos/parts/noether-floor.js";
import * as orbit from "../../../demos/parts/orbit.js";
import * as two from "../../../demos/parts/two-bodies.js";
import { asText } from "../../../demos/parts/noether-sheet.js";
import { TERMS, WRITTEN, changeOf, same } from "../../../demos/parts/phase-law.js";

const of = (given) => settle(noether, given, defaults(noether));
const law = (floor, which, terms, moving = false) => lawOf(floor, which, ["motion", "floor", ...terms], moving);

// What stands on the sheet, against the derivatives taken by hand in docs/symmetry.md
assert.equal(asText(law("bowl", "move", []).charge), "mr²φ̇");
assert.equal(asText(law("bowl", "move", ["pattern"]).rate), "sr² sin 2φ");
assert.equal(asText(law("bowl", "move", ["tilt"]).rate), "Fr sin φ");
assert.equal(asText(law("bowl", "wait", ["pulse"]).rate), "−½kaωr² sin ωt");
assert.equal(asText(law("valley", "move", ["pattern"], true).rate), "Aq sin q(x − ut)");
assert.equal(asText(law("valley", "move", ["tilt"]).rate), "−F");
assert.equal(asText(law("valley", "wait", ["pattern"], true).rate), "Aqu sin q(x − ut)");

// Which law each change of the floor breaks
const broken = { squash: ["move"], bumps: ["move"], tilt: ["move"], pulse: ["wait", "both"], spin: ["move", "wait"], travel: ["move", "wait"], "spin tilt": ["move", "wait", "both"] };
const cases = [
  [{ symmetry: "turn" }, []], [{ symmetry: "turn", squash: 0.3 }, broken.squash], [{ symmetry: "turn", pulse: 0.3 }, broken.pulse], [{ symmetry: "turn", tilt: 0.2 }, broken.tilt],
  [{ symmetry: "turn", squash: 0.3, spin: 0.4 }, broken.spin], [{ symmetry: "turn", squash: 0.3, spin: 0.4, tilt: 0.1 }, broken["spin tilt"]],
  [{ symmetry: "shift" }, []], [{ symmetry: "shift", bumps: 0.2 }, broken.bumps], [{ symmetry: "shift", bumps: 0.2, travel: 0.5 }, broken.travel], [{ symmetry: "shift", tilt: 0.1 }, broken.tilt],
];
for (const [given, lost] of cases) {
  const run = new Run(noether, given, { seed: 1 });
  const start = run.frame.quantity;
  for (const which of LAWS) assert.equal(holds(run.params, which), !lost.includes(which), `${JSON.stringify(given)} ${which}`);
  const most = Object.fromEntries(LAWS.map((which) => [which, 0]));
  const sums = Object.fromEntries(LAWS.map((which) => [which, 0]));
  let was = run.frame;
  const [h, steps] = [1 / 120, 1800];
  for (let i = 1; i <= steps; i++) {
    run.advance(h);
    const now = run.frame;
    assert.equal(now.thrown.length, 0);
    for (const which of LAWS) {
      const gone = now.quantity[which] - start[which];
      most[which] = Math.max(most[which], Math.abs(gone));
      sums[which] += (h * (was.rate[which] + now.rate[which])) / 2;
      assert.ok(Math.abs(gone - sums[which]) < 2e-4, `${JSON.stringify(given)} ${which}: the term gives the change`);
    }
    was = now;
  }
  for (const which of LAWS) lost.includes(which) ? assert.ok(most[which] > 0.1) : assert.ok(most[which] < 1e-8, `${which} moved by ${most[which]}`);
}

// The buttons break and mend the law that shows, also in the middle of a run
for (const symmetry of ["turn", "shift", "wait", "both"]) {
  const run = new Run(noether, { symmetry }, { seed: 1 });
  run.seek(3);
  run.set(breaking(run.params));
  assert.equal(run.frame.seen.laws[lawIn(symmetry)].kept.is, false);
  assert.equal(run.t, 3);
  run.advance(4);
  run.set(mending(run.params));
  assert.equal(run.frame.seen.laws[lawIn(symmetry)].kept.is, true);
  run.advance(1);
  const q = run.frame.quantity[lawIn(symmetry)];
  run.advance(10);
  assert.ok(Math.abs(run.frame.quantity[lawIn(symmetry)] - q) < 1e-8);
}
// Turning and shifting are kept even while the floor changes in another way
{
  const run = new Run(noether, {}, { seed: 1 });
  run.seek(2);
  const l = run.frame.quantity.move;
  run.set({ pulse: 0.5 });
  run.advance(0.4);
  assert.ok(Math.abs(run.frame.quantity.move - l) < 1e-10);
}

// A copy of the floor that is moved by hand looks the same exactly if the law holds, or by chance at one step
{
  const frame = (given) => { const run = new Run(noether, given, { seed: 1 }); run.seek(3); return run.frame; };
  assert.ok(compare(frame({}), "turn", 0.7).same);
  assert.ok(!compare(frame({ squash: 0.3 }), "turn", 0.7).same);
  const half = compare(frame({ squash: 0.3 }), "turn", Math.PI);
  assert.ok(half.same && !half.kept);
  assert.ok(compare(frame({ symmetry: "both" }), "both", 0.6).same);
  assert.ok(!compare(frame({ symmetry: "both" }), "turn", 0.6).same);
  assert.ok(compare(frame({ symmetry: "shift", bumps: 0.3 }), "shift", 2).same);
  // For a small step the height under the ball changes by the rate of the law times the step
  const it = frame({ squash: 0.3 });
  assert.ok(Math.abs(compare(it, "turn", 1e-5).here / 1e-5 + -it.rate.move) < 1e-4);
  assert.ok(Math.abs(floorAt(frame({}))(2, 1) - 2) < 1e-12);
}

// Every moment of a break and of a mend can be drawn, in all sizes
for (const symmetry of ["turn", "shift", "wait", "both"]) for (const [w, h] of [[1000, 700], [390, 640], [440, 260]]) {
  const run = new Run(noether, { symmetry }, { seed: 1 });
  run.seek(3);
  for (const change of [breaking, mending]) {
    run.set(change(run.params));
    for (let i = 0; i < 9; i++) {
      run.advance(0.35);
      const c = new Recorder();
      noether.pictures.stage.still(c, { frame: run.frame, params: run.params, t: run.t, w, h, theme: themes.dark, keep: i % 3 ? {} : { drag: { by: 0.4 } }, still: true, room: 0, head: 0, hands: true });
      assert.ok(!/NaN|undefined|Infinity/.test(c.svg(w, h)), `${symmetry} ${w}`);
    }
  }
}
assert.equal(new Run(noether, {}).frame.history.length % WIDTH, 0);
assert.deepEqual(of({ symmetry: "both" }).squash > 0, true);


// The phase: the words on the sheet mean what the algebra gives. (Turns place by place are in symmetry.test.mjs.)
const minus = (poly) => poly.map(([[re, im], p]) => [[-re, -im], p]);
for (const which of ["all", "each"]) for (const field of [false, true]) for (const id of TERMS) {
  if (which === "each" && id === "pairs") continue;
  const { parts, sum } = changeOf(which, id, field);
  const its = WRITTEN[which][id];
  if (!its) {
    assert.equal(parts.length, 0, `${which} ${id} does not change`);
    continue;
  }
  assert.ok(same(parts[0], its.means(field)), `${which} ${id}`);
  if (parts.length > 1) assert.ok(same(parts[1], minus(its.means(field))) && !sum.length, "the field takes what the motion gives");
  else assert.ok(sum.length);
}

// Two bodies and a planet: what each term is said to give is how fast the quantity goes, and what the sheet calls kept stays
const last = (v) => [v].flat().at(-1);
const breaks = { pair: ["together", two.breaks, { hook: 0.8, lean: 0.12, swell: 0.35 }], orbit: ["orbit", orbit.breaks, { extra: 0.03, lopsided: 0.04, fades: 0.35 }] };
for (const [chapter, [setting, by, amounts]] of Object.entries(breaks)) for (const [way, names] of Object.entries(by)) for (const name of [null, ...Object.keys(amounts)]) {
  const run = new Run(noether, { chapter, [setting]: way, ...(name ? { [name]: amounts[name] } : {}) }, { seed: 1 });
  const start = last(run.frame.quantity[way]);
  let [was, sum, most, off] = [run.frame, 0, 0, 0];
  for (let i = 0; i < 480; i++) {
    run.advance(1 / 120);
    const now = run.frame;
    sum += ((now.t - was.t) * (last(was.rate[way]) + last(now.rate[way]))) / 2;
    const gone = last(now.quantity[way]) - start;
    [most, off, was] = [Math.max(most, Math.abs(gone)), Math.max(off, Math.abs(gone - sum)), now];
  }
  const kept = !names.includes(name);
  assert.equal(was.seen.kept[way].is, kept, `${chapter} ${way} ${name}`);
  assert.ok(off < 3e-4, `${chapter} ${way} ${name}: off by ${off}`);
  assert.ok(kept ? most < 1e-7 : most > 0.01, `${chapter} ${way} ${name} moved by ${most}`);
}
// Break it and Mend it do what they say in every step, and every moment of it can be drawn
const { buttons } = noether;
for (const given of [...["shift", "turn", "push", "wait"].map((together) => ({ chapter: "pair", together })), ...["turn", "wait", "hidden"].map((way) => ({ chapter: "orbit", orbit: way })), { chapter: "phase" }]) for (const [w, h] of [[1000, 700], [390, 640], [440, 260]]) {
  const run = new Run(noether, given, { seed: 1 });
  run.seek(1);
  for (const label of ["Break it", "Mend it"]) {
    const button = buttons.find((it) => it.label === label);
    assert.ok(button.when(run.params), `${label} ${JSON.stringify(given)}`);
    run.set(button.set(run.params));
    for (let i = 0; i < 4; i++) {
      const c = new Recorder();
      noether.pictures.stage.still(c, { frame: run.frame, params: run.params, t: run.t, w, h, theme: themes.dark, keep: {}, still: true, room: 0, head: 0, hands: true });
      assert.ok(!/NaN|undefined|Infinity/.test(c.svg(w, h).replace(/data:[^"]*/g, "")), `${JSON.stringify(given)} ${w}`);
      run.advance(0.35);
    }
  }
}
// A screen with more frames a second shows the same motion
for (const chapter of ["ball", "pair", "orbit", "phase"]) {
  const [slow, ...others] = [30, 60, 120, 144].map((rate) => {
    const run = new Run(noether, { chapter }, { seed: 1 });
    for (let i = 0; i < 3 * rate; i++) run.advance(1.1 / rate);
    return JSON.stringify(run.frame, (key, v) => (ArrayBuffer.isView(v) ? [...v] : v));
  });
  assert.equal(JSON.parse(slow).t.toFixed(3), "3.300");
  for (const it of others) assert.ok(it === slow, `${chapter} goes by the time and not by the screen`);
}

console.log("noether: the laws follow from the Lagrangian, and the ball, the two bodies, the planet and the electron obey them");
