// What leaves a lab and comes back to it: demos/kit/share.js.

import assert from "node:assert/strict";
import test from "node:test";
import { $, parse, settle } from "./page.mjs";
import { find } from "../../demos/all.js";
import { asLink } from "../../demos/kit/advanced.js";
import { mount } from "../../demos/kit/mount.js";
import { asFile, fromFile, sharing } from "../../demos/kit/share.js";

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
  view.destroy();
});
