// What leaves a lab and comes back to it: demos/kit/share.js.

import assert from "node:assert/strict";
import test from "node:test";
import { $, parse, settle } from "./page.mjs";
import { demos, find } from "../../demos/all.js";
import { asLink } from "../../demos/kit/advanced.js";
import { mount } from "../../demos/kit/mount.js";
import { panel } from "../../demos/kit/panel.js";
globalThis.localStorage = { kept: {}, getItem(k) { return this.kept[k] ?? null; }, setItem(k, v) { this.kept[k] = v; } };
import { asFile, fromFile, sharing } from "../../demos/kit/share.js";
import { keepUnits } from "../../demos/kit/units.js";

const opened = async (name = "double-slit", options = {}) => {
  parse('<body><div id="s"></div><div id="controls"></div></body>');
  const view = mount($("s"), find(name), { seed: 7, time: 0.5, worker: false, params: { grid: "coarse" }, ...options });
  settle([$("s")]);
  await view.settled();
  return view;
};

test("a lab opened from a file shows what it showed when the file was saved", async () => {
  const view = await opened("double-slit", { system: "si", scale: "helium", params: { grid: "coarse", separation: 7.25, open: "upper" } });
  const [text, link, readings] = [asFile(view), asLink(view), JSON.stringify(view.readings)];
  view.set({ separation: 4, open: "both", width: 2 });
  view.units = { system: "natural" };
  view.reset({ seed: 99 });
  await view.settled();
  assert.notEqual(asLink(view), link);
  assert.deepEqual(fromFile(view, text), []);
  await view.settled();
  assert.equal(asLink(view), link);
  assert.equal(JSON.stringify(view.readings), readings);
  assert.deepEqual([view.playing, view.t], [false, 0.5]);
  view.destroy();
});

test("the time of a setup counts in the run that it describes, and not in the one before", async () => {
  // Bragg pulses take a while to work out, so the lab still knows only the length of the old run when it is told the time of the new one.
  const view = await opened("bragg", { time: 0, params: { duration: 50 } });
  await view.seek(20);
  const text = asFile(view), end = view.end;
  view.set({ duration: 1 });
  await view.settled();
  assert.ok(view.end < 20 && end > 20);
  view.probe(1);
  await view.settled();
  fromFile(view, text);
  await view.settled();
  assert.deepEqual([view.params.duration, view.t, view.end, view.playing, view.probing], [50, 20, end, false, null]);
  view.destroy();
});

test("a setup without a time starts nothing for somebody who asked for less motion", async () => {
  const view = await opened();
  view.play();
  const text = asFile(view);
  view.pause();
  const was = globalThis.matchMedia;
  globalThis.matchMedia = () => ({ matches: true, addEventListener() {} });
  fromFile(view, text);
  assert.equal(view.playing, false);
  view.play();
  fromFile(view, text);
  await view.settled();
  assert.deepEqual([view.playing, view.t], [false, view.demo.still], "nor does what played before go on with it, and it shows the moment that its link does");
  globalThis.matchMedia = was;
  fromFile(view, text);
  assert.equal(view.playing, true);
  view.destroy();
});

test("which picture shows is the page's own and is in no setup", async () => {
  const view = await opened("double-slit", { picture: "chart" });
  assert.match(asLink(view), /picture=chart/);
  assert.doesNotMatch(asFile(view), /picture/);
  assert.deepEqual(fromFile(view, asFile(view)), []);
  view.destroy();
});

test("a file that is no setup of this lab changes nothing", async () => {
  const view = await opened();
  const link = asLink(view), good = JSON.parse(asFile(view));
  for (const [text, says] of [
    ["", /not a setup/], ["{", /not a setup/], ["[1]", /not a setup/], ["null", /not a setup/], [JSON.stringify({ ...good, format: "x" }), /not a setup/], ["x".repeat(2e5), /not a setup/],
    [JSON.stringify({ ...good, version: 2 }), /newer version/], [JSON.stringify({ ...good, lab: "tunnelling" }), /another lab, tunnelling in QMKit/],
  ]) assert.throws(() => fromFile(view, text), (e) => /^This /.test(e.message) && says.test(e.message));
  assert.equal(asLink(view), link);
  const odd = { ...good, settings: { ...good.settings, separation: 1e9, wave: "<b>", nosuch: 1 }, yaw: "x" };
  assert.equal(fromFile(view, JSON.stringify(odd)).length, 3, "what the lab does not have is left out, and told");
  await view.settled();
  assert.deepEqual([view.params.separation, view.params.wave], [10, 1.25]);
  view.destroy();
});

test("the four buttons save a setup, open it and take the opening back", async () => {
  const view = await opened();
  const box = sharing(view, $("controls"), { more: false });
  assert.deepEqual([...box.querySelectorAll(".ways button")].map((b) => b.textContent), ["Copy the link", "Save the picture", "Save the setup", "Open a setup"]);
  const kept = [];
  globalThis.labSave = async (name, blob) => (kept.push([name, await blob.text()]), true);
  const press = async (n) => { box.querySelectorAll(".ways button")[n].click(); await new Promise((done) => setTimeout(done, 20)); };
  await press(2);
  delete globalThis.labSave;
  assert.match(kept[0][0], /^qmkit-double-slit-\d{4}-\d\d-\d\d-\d{4}\.json$/);
  assert.equal(kept[0][1], asFile(view));
  assert.equal(box.querySelector(".news").textContent, "Saved.");
  view.set({ separation: 9 });
  const input = box.querySelector("input");
  input.files = [new Blob([kept[0][1]])];
  input.fire("change");
  await new Promise((done) => setTimeout(done, 20));
  assert.equal(view.params.separation, 6);
  assert.match(box.querySelector(".news").textContent, /^Opened\./);
  box.querySelector(".news").querySelector("button").onclick();
  assert.equal(view.params.separation, 9);
  input.files = [new Blob([JSON.stringify({ ...JSON.parse(kept[0][1]), lab: "$\\x$ <b>5 nm" })])];
  input.fire("change");
  await new Promise((done) => setTimeout(done, 20));
  assert.equal(box.querySelector(".news").textContent, "This setup is for another lab, $\\x$ <b>5 nm in QMKit.", "what a file says is letters, and no formula");
  view.destroy();
});

test("the units of a setup are shown, and are no choice for the other labs", async () => {
  const KEY = "physics-kits-units";
  localStorage.kept[KEY] = JSON.stringify({ system: "atomic", scales: {} });
  const view = await opened("double-slit", { system: "atomic" });
  keepUnits(view);
  const text = JSON.stringify({ ...JSON.parse(asFile(view)), units: "si" });
  fromFile(view, text);
  assert.equal(view.units.system, "si");
  assert.equal(JSON.parse(localStorage.kept[KEY]).system, "atomic");
  view.units = { ...view.units.asked, system: "natural" };
  assert.equal(JSON.parse(localStorage.kept[KEY]).system, "natural", "what the reader picks afterwards is kept");
  view.destroy();
  delete localStorage.kept[KEY];
});

test("every lab has the area in its panel, and opens each of its presets from a file", { timeout: 120000 }, () => {
  for (const demo of demos) {
    parse('<body><div id="s"></div><div id="controls"></div></body>');
    const view = mount($("s"), demo, { seed: 3, time: 0, worker: false });
    panel(view, $("controls"));
    assert.equal($("controls").querySelectorAll(".share .ways button").length, 4, demo.name);
    const linked = () => asLink(view).replace(/&?seed=[^&]*/, ""); // it has none before its first frame
    const start = linked();
    for (const params of [{}, ...Object.values(demo.presets ?? {})]) {
      view.set({ ...view.params, ...params });
      const [text, link] = [asFile(view), linked()];
      fromFile(view, asFile(view).replace(/"settings": \{[^}]*\}/, '"settings": {}'));
      assert.equal(linked(), start, `${demo.name}: no settings are those it starts with`);
      assert.deepEqual(fromFile(view, text), [], demo.name);
      assert.equal(linked(), link, demo.name);
    }
    view.destroy();
  }
});
