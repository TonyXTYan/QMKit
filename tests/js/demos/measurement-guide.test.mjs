// The measurement lab's words beside it and its guided walkthroughs, gone through on the page as a visitor does, without a browser.
//
//     node tests/js/demos/measurement-guide.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync, readdirSync } from "node:fs";
import { parse, run, settle } from "../page.mjs";
import demo from "../../../demos/quantum-measurement.js";
import { ABOUT, walkthroughs } from "../../../demos/parts/meter-guide.js";
import { crowds, fitting } from "../../../demos/parts/meter-run.js";
import { page } from "../../../tools/pages.mjs";

const { place } = await import("../../../demos/page.js");
const { abs } = Math;
let view;
const $ = (selector) => document.querySelector(selector);
const open = async () => {
  view?.destroy();
  parse(page(demo));
  view = place(demo, $(".demo"));
  settle([$(".stage")]);
  await calm();
};
const calm = async () => {
  let there = false; // on a busy computer the answer to a press can take longer than a few frames
  view.settled().then(() => (there = true));
  await run(3);
  await run(2000, () => there);
  await run(200, () => still());
};
let last = null;
const still = () => {
  const same = last === view.shown;
  last = view.shown;
  return same;
};
const press = async (words, box = ".qm-now") => {
  const b = $(box).querySelectorAll("button").find((e) => e.textContent === words);
  assert.ok(b && !b.hidden && !b.disabled, `the button ${words}`);
  b.click();
  await calm();
};
const pick = async (selector, value) => {
  $(selector).value = value;
  $(selector).fire("change");
  await calm();
};
/** The class names that a style has rules for. */
const styled = (css) => new Set([...css.replace(/\/\*[^]*?\*\//g, "").matchAll(/([^{}]+)\{/g)].flatMap(([, selector]) => [...selector.matchAll(/\.([a-z][\w-]*)/gi)].map(([, name]) => name)));
const said = () => $(".qm-now").children.filter((e) => !e.hidden && e.tag !== "div").map((e) => e.textContent);
const all = walkthroughs({});

test("every thing to try has a sentence on what it is there to show, and the page says it with what goes on", async (t) => {
  assert.deepEqual(Object.keys(ABOUT).sort(), Object.keys(demo.presets).sort());
  await open();
  // As on a slow computer: the first example is what shows already, so no new frame comes, and its sentence has to be there all the same
  const real = performance.now;
  let late = 0;
  performance.now = () => real.call(performance) + (late += 200);
  t.after(() => (performance.now = real));
  for (const name of Object.keys(demo.presets)) {
    $("select.presets").value = name;
    $("select.presets").fire("change");
    assert.equal(said()[0], ABOUT[name], "at once, before the new picture is there");
    await calm();
    assert.equal(said()[0], ABOUT[name]);
    assert.equal(said()[1], view.caption, name);
    assert.doesNotMatch(said().join(" "), /undefined|NaN|J₀/, name);
  }
});

for (const [name, steps] of Object.entries(all)) {
  test(`"${name}" can be followed to its end, and each step finds what it points at and gets what it asks for`, async () => {
    await open();
    const before = view.params;
    await pick("select.qm-walks", name);
    const heard = [];
    for (const [i, step] of steps.entries()) {
      assert.equal(said()[0], `${name} ${i + 1} of ${steps.length}`);
      assert.equal(said()[1], step.title);
      const ring = view.main.box.querySelector(".qm-ring");
      const marked = $(".demo").querySelectorAll(".qm-at");
      assert.equal(marked.length + (ring.hidden ? 0 : 1), 1, `${step.title}: one thing is pointed at`);
      if (marked.length) assert.ok(marked[0].showing, `${step.title}: and it shows`);
      else assert.ok(step.at === "send" || view.main.keep.places[step.at], step.at);
      if (step.ask) {
        assert.equal(said().at(-1), step.ask, "nothing is done before it is asked for");
        await press("Do it for me"); // the one way on, and it stays here to show what came of it
        assert.equal(said()[1], step.title);
        assert.equal(said().at(-1), "Done. Go on to the next step.", step.title);
      }
      assert.doesNotMatch(said().join(" "), /undefined|NaN|Infinity/, step.title);
      heard.push([said().join(" | "), JSON.stringify(view.shown.frame.record.map((r) => r.reading))]);
      if (process.env.SHOW) console.log(said().join("\n  "));
      if (i < steps.length - 1) await press("Next");
    }
    // Back again, each step is as it was left, with the same atoms and the same readings
    for (let i = steps.length - 1; i > 0; i--) {
      await press("Back");
      assert.deepEqual([said().join(" | "), JSON.stringify(view.shown.frame.record.map((r) => r.reading))], heard[i - 1], steps[i - 1].title);
    }
    for (let i = 1; i < steps.length; i++) {
      await press("Next");
      if (steps[i].ask && said().at(-1) === steps[i].ask) await press("Do it for me");
    }
    assert.equal(said()[1], steps.at(-1).title);
    await press("Finish");
    assert.deepEqual(view.params, before, "the settings from before are back");
    assert.equal($(".demo").querySelectorAll(".qm-at").length, 0);
  });
}

test("Back shows a step as a hand left it, with its settings and its readings", async () => {
  await open();
  const readings = () => view.shown.frame.record.map(({ reading }) => reading);
  const send = async (n) => {
    for (let i = 0; i < n; i++) await press("Send a pulse", ".demo");
  };
  const set = async (params) => {
    view.set(params);
    await calm();
  };
  await pick("select.qm-walks", "How strong should a pulse be?");
  await press("Next");
  await set({ phase: 0.0045 });
  await set({ phase: 0.004 });
  await press("Next");
  await send(2);
  await set({ phase: 0.02, panel: "widths" });
  await send(3);
  await set({ phase: 0.03 });
  const [five, ends] = [readings(), view.shown.frame.record.at(-1).spread];
  await press("Next"); // fresh atoms
  assert.equal(readings().length, 0);
  await press("Back");
  assert.deepEqual(readings(), five, "two pulses of one strength and three of another");
  assert.equal(view.shown.frame.record.at(-1).spread, ends);
  assert.equal(view.params.phase, 0.03);
  assert.equal(view.params.panel, "widths");
  await press("Back");
  assert.equal(view.params.phase, 0.004, "the strength that was chosen, not the one that is asked for");
  assert.equal(readings().length, 0);
  // Started again by hand, only what came after that counts
  await press("Next");
  await send(4);
  await press("Start again", ".demo");
  await send(1);
  const one = readings();
  await press("Next");
  await press("Back");
  assert.deepEqual(readings(), one);
});

test("on a phone the setting that a step points at stands among its words, and goes back to its place", async () => {
  await open();
  const wide = globalThis.matchMedia;
  const order = () => $(".controls").querySelectorAll("[data-param]").map((e) => e.dataset.param).join();
  const before = order();
  globalThis.matchMedia = (query) => ({ matches: query.includes("max-width: 999.98px") });
  try {
    assert.equal($(".qm-now").querySelector(".qm-half").hidden, true, "without a walkthrough the whole picture shows");
    for (const [name, steps] of Object.entries(all)) {
      await pick("select.qm-walks", name);
      for (const [i, step] of steps.entries()) {
        const card = $(".qm-now").querySelectorAll(".qm-at");
        const isSetting = !["send", "map", "chart", "before", "entangled", "measured"].includes(step.at);
        assert.equal(card.length, isSetting ? 1 : 0, step.title);
        assert.equal(view.main.keep.half, step.balls ? "balls" : "plots");
        if (!isSetting && step.at !== "send") assert.ok(view.main.keep.places[step.at], `${step.title}: what it points at is in the half that shows`);
        if (step.ask) await press("Do it for me");
        if (i < steps.length - 1) await press("Next");
      }
      await press("See the balls".replace("balls", steps.at(-1).balls ? "plots" : "balls"));
      assert.equal(view.main.keep.half, steps.at(-1).balls ? "plots" : "balls");
      await press("Leave");
      assert.equal(order(), before, "every setting is where it was");
      assert.ok(!view.main.keep.half);
    }
  } finally {
    globalThis.matchMedia = wide;
  }
});

test("a reading that fits several splits says at which of them there are atoms", () => {
  const P = new Float64Array(21);
  P[4] = 0.6; // m = 6
  P[5] = 0.1;
  P[15] = 0.3; // m = −5
  const all_ = fitting({ curve: { solve: () => [-9, -5.4, 0.5, 5.8] }, last: { reading: 1 }, chances: [P, P] });
  assert.deepEqual(all_.map(({ held }) => held), [false, true, false, true]);
  const two = crowds(P);
  assert.equal(two.length, 2);
  assert.ok(abs(two[0].share - 0.7) < 1e-9 && abs(two[0].mean - 4.1 / 0.7) < 1e-9 && abs(two[1].mean + 5) < 1e-9);
});

test("no style of the pages is meant for a part of the walkthroughs by its name, and their list has a row of its own", async () => {
  // On 1 January 2027 the pages had a new .step, a small square button, and the line that names a step was squeezed into 26 points.
  await open();
  await pick("select.qm-walks", Object.keys(all)[0]);
  const folder = new URL("../../../", import.meta.url);
  const sheets = ["demos/style.css", ...readdirSync(new URL("tools/pages/", folder)).filter((it) => it.endsWith(".css")).map((it) => `tools/pages/${it}`)];
  const taken = styled(sheets.map((it) => readFileSync(new URL(it, folder), "utf8")).join("\n"));
  assert.ok(taken.has("step") && taken.has("try"));
  const names = [$(".qm-now"), $("select.qm-walks"), ...$(".qm-now").querySelectorAll("")].flatMap((e) => e.className.split(" ").filter(Boolean));
  assert.ok(names.includes("qm-step"));
  assert.deepEqual(names.filter((name) => taken.has(name)), []);
  assert.equal($("select.qm-walks").closest(".try"), null, "beside the other list both names would be cut off");
});
