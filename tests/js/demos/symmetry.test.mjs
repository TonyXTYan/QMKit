// The Symmetry lab: a copy whose phases, kinds or colours are turned goes on alike exactly if a field goes along, and the families of particles and the map of the Standard Model add up.

import assert from "node:assert/strict";
import lab from "../../../demos/symmetry.js";
import { mount } from "../../../demos/index.js";
import { Recorder, themes } from "../../../demos/kit/draw.js";
import { Run } from "../../../demos/kit/run.js";
import { generation, minds, sums } from "../../../demos/parts/everything.js";
import { FAMILIES, foretold, madeOf, massOf, members, okubo } from "../../../demos/parts/families.js";
import { Hat, RUNNERS, energyAt, speedOf } from "../../../demos/parts/hat.js";
import { particle } from "../../../demos/parts/standard-model.js";
import { $, parse, run as pass, settle as watch } from "../page.mjs";

const near = (a, b, by) => assert.ok(Math.abs(a - b) < by, `${a} is not ${b}`);

// A copy goes on alike exactly if a field makes up for the turns
const cases = [
  [{ chapter: "view" }, false], [{ chapter: "view", gravity: "on" }, true, 1e-3], [{ chapter: "view", moves: "faster", gravity: "on" }, true, 1e-3],
  [{ chapter: "local" }, false], [{ chapter: "local", photon: "on" }, true, 1e-9], [{ chapter: "local", photon: "on", swirl: 1.1 }, true, 1e-9],
  [{ chapter: "weak" }, false], [{ chapter: "weak", carriers: "on" }, true, 1e-9], [{ chapter: "weak", carriers: "on", masses: 1 }, false], [{ chapter: "weak", carriers: "on", masses: 1, higgs: "on" }, true, 1e-9],
  [{ chapter: "colour" }, false], [{ chapter: "colour", carriers: "on" }, true, 1e-9],
];
for (const [given, kept, by] of cases) {
  const run = new Run(lab, given, { seed: 1 });
  let most = 0;
  for (let i = 0; i < 60; i++) {
    run.advance(0.1);
    if (i % 7 === 3 && kept && given.chapter !== "view") run.act("twist", 0.5, 0.1 * i - 3, 0.4); // a finger on the copy, while it runs
    most = Math.max(most, run.frame.apart);
  }
  assert.equal(run.frame.seen.kept.is, kept, JSON.stringify(given));
  assert.ok(kept ? most < by : most > 0.1, `${JSON.stringify(given)} came apart by ${most}`);
  if (run.frame.number) near(run.frame.copy, 1, 1e-9);
}

// The Higgs field: hot it has no size and all run alike, and cooled down it sits on the brim nearly everywhere
{
  const run = new Run(lab, { chapter: "hidden", heat: 230 }, { seed: 3 });
  run.advance(2);
  assert.ok(run.frame.masses.every((m) => m === 0));
  assert.equal(new Set(run.frame.at).size, 1);
  run.set({ heat: 0 });
  run.advance(14);
  const { re, im, agree, masses, at } = run.frame;
  const brim = re.filter((v, q) => Math.abs(Math.hypot(v, im[q]) - 1) < 0.15).length / re.length;
  assert.ok(brim > 0.85, `${brim} of it on the brim`);
  assert.ok(agree < 0.95);
  near(masses[4], particle("W").mass, 1e-6);
  assert.ok(at.every((x) => x <= at[0]));
  run.set({ tip: 1, heat: 230 });
  run.advance(3);
  run.set({ heat: 0 });
  run.advance(12);
  assert.ok(run.frame.agree > 0.98 && !run.frame.seen.kept.is, "a tipped hat picks for all");
}
assert.equal(RUNNERS.length, 7);
assert.equal(speedOf(0, 5), 1);
assert.equal(speedOf(80, 5), null);

// The families: as many as the representations have, with the right charges, each at a place of its own but for those that share their quarks
for (const [family, counts] of Object.entries({ eight: [2, 8, 20], ten: [4, 10, 20], mesons: [4, 9, 16], vectors: [4, 9, 16] })) {
  assert.deepEqual([2, 3, 4].map((kinds) => members(family, kinds).length), counts, family);
  for (const it of FAMILIES[family].all) {
    const signs = it.name.match(/[⁺⁻⁰]+$/)?.[0];
    if (signs) near(it.charge, [...signs].reduce((sum, ch) => sum + (ch === "⁺" ? 1 : ch === "⁻" ? -1 : 0), 0), 1e-9);
    assert.ok(madeOf(family, it.parts.map(([q]) => q)).includes(it), it.name);
  }
}
assert.equal(madeOf("eight", ["u", "u", "u"]).length, 0);
assert.deepEqual(madeOf("eight", ["s", "u", "d"]).map((it) => it.name), ["Σ⁰", "Λ"]);
near(foretold(), 1684, 2);
near(foretold(0), 1232, 1e-9);
near(massOf("ten", madeOf("ten", ["s", "s", "s"])[0]), 1672.5, 0.1);
near(okubo()[0] / okubo()[1], 1, 0.01);

// The map: a bare mass minds the weak turns and the phase, one from the Higgs field minds nothing, and quarks and leptons need each other
for (const n of [1, 2, 3]) {
  assert.equal(generation(n).length, 4);
  for (const id of generation(n)) {
    const { Q, T3, YL, YR } = particle(id);
    near(Q, T3 + YL / 2, 1e-12);
    if (YR === null) continue;
    near(Q, YR / 2, 1e-12);
    assert.equal(minds("colour", id, false), 0);
    for (const turn of ["weak", "phase"]) {
      assert.ok(Math.abs(minds(turn, id, false)) > 0.5);
      near(minds(turn, id, true), 0, 1e-12);
    }
  }
  const { quarks, leptons } = sums(n);
  quarks.forEach((v, k) => near(v + leptons[k], 0, 1e-12));
  assert.deepEqual(quarks.map((v) => Math.round(v)), [1, -6]);
}

// Every step, through its buttons, can be drawn in all sizes, and one can go from each to the next
for (const [w, h] of [[1000, 700], [390, 640], [440, 260]]) {
  const run = new Run(lab, {}, { seed: 1 });
  for (const chapter of ["view", "local", "weak", "colour", "hidden", "eightfold", "model"]) {
    run.set({ chapter });
    for (let i = 0; i < 5; i++) {
      run.advance(0.4);
      assert.equal(run.frame.chapter, chapter);
      const c = new Recorder();
      lab.pictures.stage.still(c, { frame: run.frame, params: run.params, t: run.t, w, h, theme: themes[i % 2 ? "light" : "dark"], keep: {}, still: true, room: 0, head: 0, hands: true });
      assert.ok(!/NaN|undefined|Infinity/.test(c.svg(w, h).replace(/data:[^"]*/g, "")), `${chapter} ${w}`);
      const button = lab.buttons.find((it) => it.main && it.when(run.params));
      assert.ok(button, `${chapter} has a button`);
      run.set(button.set(run.params));
    }
  }
}
for (const family of Object.keys(FAMILIES)) for (const kinds of ["2", "3", "4"]) for (const year of [1940, 1963, 2026]) {
  const run = new Run(lab, { chapter: "eightfold", family, kinds, year }, { seed: 1 });
  const c = new Recorder();
  lab.pictures.stage.still(c, { frame: run.frame, params: run.params, t: 0, w: 900, h: 600, theme: themes.dark, keep: {}, still: true, room: 0, head: 0 });
  assert.ok(!/NaN|undefined|Infinity/.test(c.svg(900, 600)), `${family} ${kinds}`);
  assert.ok(lab.tell(run.frame, run.params).story);
}
// On a page: a press on a particle picks it, one on a quark swaps it, and so do the settings beside the picture. A drag turns the solid.
{
  parse('<!DOCTYPE html><div id="a"></div>');
  for (const play of [true, false]) for (const params of [{ chapter: "eightfold", kinds: "3" }, { chapter: "eightfold" }]) {
    const view = mount($("a"), "symmetry", { seed: 1, play, params });
    watch([$("a")]);
    await pass(3);
    await view.settled();
    const { canvas } = view.main;
    const press = async (x, y, ...on) => {
      const at = ([clientX, clientY]) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0 });
      canvas.fire("pointerdown", at([x, y]));
      for (const to of on) canvas.fire("pointermove", at(to));
      canvas.fire("pointerup", at(on.at(-1) ?? [x, y]));
      await view.settled();
      await pass(1);
    };
    const [w, h] = [canvas.clientWidth, canvas.clientHeight];
    const found = new Set();
    for (let y = 6; y < h; y += 14) for (let x = 6; x < w; x += 14) {
      await press(x, y);
      const { found: now, picks } = view.shown.frame;
      assert.deepEqual(picks, [view.params.first, view.params.second, view.params.third], "what shows goes by the settings");
      now.forEach((name) => found.add(name));
    }
    assert.ok(found.size >= (params.kinds ? 9 : 14), `a press found ${[...found].join(" ")}`);
    view.set({ family: "ten", first: "s", second: "s", third: "s" });
    await view.settled();
    await pass(1);
    assert.deepEqual(view.shown.frame.found, ["Ω⁻"]);
    view.set({ kinds: "2" });
    await view.settled();
    await pass(1);
    assert.equal(view.shown.frame.count, 4);
    view.destroy();
  }
}
// The size of the Higgs field is where the field comes to rest, also in a tipped hat and in the heat
for (const [heat, tip] of [[160, 1], [230, 0.5], [0, 1], [80, 0.3]]) {
  const hat = new Hat({ chapter: "hidden", heat, tip, energy: 200 }, { random: () => 0.5 });
  for (let i = 0; i < 800; i++) hat.advance(0.025);
  const { re, im, size, masses } = hat.frame();
  near(Math.hypot(re[0], im[0]), size, 1e-3);
  near(masses[4], particle("W").mass * size, 1e-9);
  const drawn = Array.from({ length: 3001 }, (_, i) => i / 2000).reduce((a, b) => (energyAt(b, 0, heat, tip) < energyAt(a, 0, heat, tip) ? b : a));
  near(drawn, size, 1e-3); // and so is the lowest point of the hat in the picture
}

// A screen with more frames a second shows the same motion
for (const chapter of ["view", "local", "weak", "colour", "hidden"]) {
  const [slow, ...others] = [30, 60, 120, 144].map((rate) => {
    const run = new Run(lab, { chapter }, { seed: 1 });
    for (let i = 0; i < 3 * rate; i++) run.advance(1.1 / rate);
    return JSON.stringify(run.frame, (key, v) => (ArrayBuffer.isView(v) ? [...v] : v));
  });
  assert.equal(JSON.parse(slow).t.toFixed(3), "3.300");
  for (const it of others) assert.ok(it === slow, `${chapter} goes by the time and not by the screen`);
}

console.log("symmetry: a field makes up for turns of every kind, the families are complete, and the map adds up");
