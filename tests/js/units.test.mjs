// The units that a lab's numbers are shown in: the sizes against the constants themselves, the words on sliders and figures, the switch in the panel, and what a link, a frame and the next visit
// keep of it. The run and its settings must never notice.

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { $, parse, settle } from "./page.mjs";
import { asFrame, asLink, asPage, asSlide } from "../../demos/kit/advanced.js";
import { defaults, define, range } from "../../demos/kit/define.js";
import { read } from "../../demos/kit/given.js";
import { mount } from "../../demos/kit/mount.js";
import { panel } from "../../demos/kit/panel.js";
import { place } from "../../demos/page.js";
import { Units, chosenUnits, keepUnits, suited, written } from "../../demos/kit/units.js";
import { demos, find } from "../../demos/all.js";

globalThis.localStorage = { kept: {}, getItem(k) { return this.kept[k] ?? null; }, setItem(k, v) { this.kept[k] = v; } };
const measured = demos.filter(({ units }) => units);
const near = (a, b, within = 1e-6) => assert.ok(Math.abs(a / b - 1) < within, `${a} is not ${b}`);
const HBAR = 1.054571817e-34, EV = 1.602176634e-19, KB = 1.380649e-23, U = 1.66053906892e-27, BOHR = 5.29177210544e-11, HARTREE = 4.3597447222e-18;

test("what a 1 of a lab stands for follows from the mass and the length", () => {
  const masses = { electron: [9.1093837139e-31, 1e-9], "electron-10": [9.1093837139e-31, 1e-8], helium: [4.002602 * U, 1e-6], rubidium: [86.90918 * U, 1e-6] };
  for (const { units: { scales } } of measured) {
    for (const { id, in: { usual, si, atomic } } of scales) {
      const [m, length] = masses[id];
      const energy = HBAR ** 2 / (m * length ** 2), time = (m * length ** 2) / HBAR;
      near(si.length.by, length);
      near(si.energy.by, energy);
      near(si.time.by, time);
      near(usual.energy.by, energy / (usual.energy.unit === "K" ? KB : EV));
      near(atomic.length.by, length / BOHR);
      near(atomic.energy.by, energy / HARTREE);
      near(atomic.time.by, (time * HARTREE) / HBAR);
    }
  }
});

test("a number keeps one unit along its slider, tells one step from the next, and has a real minus sign", () => {
  const metre = { by: 1e-9, unit: "m", prefixes: true };
  assert.equal(written(6.25, suited(metre, 10), 0.25), "6.25 nm");
  assert.equal(written(0, suited(metre, 10), 0.25), "0.00 nm");
  assert.equal(written(-3, suited(metre, 10), 1), "−3 nm");
  assert.equal(written(4.614, suited(metre, 4.614)), "4.61 nm");
  assert.equal(written(1000, suited(metre, 1000)), "1.00 µm");
  assert.equal(written(999.999, suited(metre, 1000)), "1.00 µm");
  assert.equal(written(0, suited(metre, 0)), "0 m");
  assert.equal(written(2, suited({ by: 1.6e-31, unit: "J", prefixes: true }, 10), 0.5), "0.32 × 10⁻³⁰ J", "nobody knows the prefixes that far down");
  assert.equal(written(6, suited({ by: 18897.26, unit: "$a_0$" }, 10), 0.25), "113,384 $a_0$");
  for (const [by, step, most] of [[0.0762, 0.1, 9], [18.897, 0.25, 10], [121.18, 0.05, 3], [2.5e-14, 0.1, 9]]) {
    const unit = suited({ by, unit: "x" }, most), seen = new Set();
    let n = 0;
    for (; n * step <= most; n++) seen.add(written(n * step, unit, step));
    assert.equal(seen.size, n, `steps of ${step} by ${by}`);
  }
});

test("every lab with units says each value in each of them, and its own words stay as they are", () => {
  assert.ok(measured.length >= 3);
  for (const demo of measured) {
    const params = defaults(demo);
    const natural = new Units(demo);
    assert.ok(natural.own);
    for (const { id: scale } of demo.units.scales) {
      for (const system of natural.systems) {
        const units = new Units(demo, { system, scale });
        const prefix = {};
        for (const [name, p] of Object.entries(demo.params)) {
          for (const v of p.kind === "range" ? [p.min, p.value, p.max] : [p.value]) {
            const text = units.text(p, v, params);
            if (units.own || !p.of || !/\d/.test(p.text(v, params))) assert.equal(text, p.text(v, params));
            else {
              const [, unit] = /^−?[\d,.]+ (.+)$/.exec(text) ?? assert.fail(`${demo.name}, ${name}: ${text}`);
              assert.equal(unit, (prefix[p.of] ??= unit), `${demo.name}: one unit for every ${p.of}`);
            }
          }
        }
      }
    }
  }
  const { params } = find("tunnelling");
  const text = (name, system, scale, v = params[name].value) => new Units(find("tunnelling"), { system, scale }).text(params[name], v, {});
  assert.deepEqual([text("energy", "usual"), text("energy", "si"), text("energy", "atomic"), text("energy")], ["0.3429 eV", "54.9 zJ", "0.01260 $E_\\mathrm{h}$", "4.5"]);
  assert.deepEqual([text("energy", "usual", "helium"), text("energy", "usual", "rubidium"), text("height", "usual", "rubidium")], ["0.545 µK $\\times\\,k_\\mathrm{B}$", "25.12 nK $\\times\\,k_\\mathrm{B}$", "33.5 nK $\\times\\,k_\\mathrm{B}$"]); // docs/units.md has 33.49
  assert.deepEqual([text("edge", "si", "helium", 0), text("angle", "si")], ["none", "0°"]);
});

test("a lab that shows lengths and times alone has no button that would do nothing", () => {
  assert.deepEqual(new Units(find("tunnelling")).systems, ["natural", "usual", "si", "atomic"]);
  assert.deepEqual(new Units(find("double-slit")).systems, ["natural", "si", "atomic"]);
  assert.equal(new Units(find("double-slit"), { system: "usual" }).system, "si", "somebody who chose nm and eV elsewhere sees nm here too");
});

const panelled = async (options = {}, name = "double-slit") => {
  parse('<body><div id="s"></div><div id="controls"></div></body>');
  const view = mount($("s"), find(name), { seed: 1, time: 0.5, worker: false, params: { grid: "coarse" }, ...options });
  panel(view, $("controls"), { more: false });
  settle([$("s")]);
  await view.settled();
  const row = [...$("controls").querySelectorAll("fieldset")].find((it) => it.querySelector("legend").textContent === "Units");
  const inputs = [...row.querySelectorAll("input")], words = [...row.querySelectorAll("span")].map((it) => it.textContent);
  return {
    view, inputs, words, row, pick: $("controls").querySelector(".pick"),
    slide: (name) => [...$("controls").querySelectorAll("input")].find((it) => it.dataset.param === name),
    figures: () => $("controls").querySelector(".numbers").textContent, stay: () => $("controls").querySelector(".stay"),
  };
};

test("the switch changes the words on sliders and figures at once, also while nothing plays, and the run not at all", async () => {
  const { view, inputs, words, row, pick, slide, figures, stay } = await panelled();
  assert.deepEqual([words, inputs.map((it) => it.checked)], [["Natural", "SI", "Atomic"], [true, false, false]]);
  assert.equal(slide("separation").attributes["aria-valuetext"], "6.00");
  assert.match(figures(), /Fringe spacing, λD\/d4\.6/);
  assert.match(stay().textContent, /units of time/);
  assert.equal(row.querySelector("small").hidden, false);
  assert.equal(pick.hidden, true);
  const [before, params] = [JSON.stringify(view.readings), view.params];
  let frames = 0;
  const off = view.on("frame", () => frames++);
  inputs[1].fire("input");
  assert.equal(slide("separation").attributes["aria-valuetext"], "6.00 nm");
  assert.match(figures(), /Fringe spacing, λD\/d4\.63 nm/);
  assert.match(stay().textContent, /fs/);
  assert.equal(row.querySelector("small").hidden, true);
  assert.equal(pick.hidden, false);
  const list = pick.querySelector("select");
  list.value = "helium";
  list.fire("change");
  assert.equal(slide("separation").attributes["aria-valuetext"], "6.00 µm");
  assert.match(stay().textContent, /µs/);
  const shown = stay().querySelectorAll("input")[1].value;
  assert.equal(Number(shown), Number(Number(shown).toPrecision(3)), "a time that runs keeps three digits in any unit");
  assert.deepEqual([frames, JSON.stringify(view.readings), view.params], [0, before, params]);
  off();
  view.destroy();
});

test("a time to stay at is typed in the unit that it is shown in", async () => {
  const { view, stay } = await panelled({ system: "si", scale: "helium" });
  const field = stay().querySelectorAll("input")[1];
  field.value = "315.13";
  field.fire("change");
  await view.settled();
  near(view.probing, 5, 1e-3); // a unit of time is 63.03 µs for helium with 1 µm
  view.units = {};
  near(Number(field.value), 5, 1e-3);
  view.destroy();
});

test("a link, a frame and a line of code carry the units, and a frame without them shows the lab's own", async () => {
  const { view } = await panelled({ system: "si", scale: "rubidium" });
  assert.match(asLink(view), /(^|&)units=si&scale=rubidium(&|$)/);
  assert.match(asFrame(view), /units=si&scale=rubidium/);
  assert.match(asPage(view), /system: "si", scale: "rubidium"/);
  const { options, wrong } = read(view.demo, `?${asLink(view)}`);
  assert.deepEqual([options.system, options.scale, wrong], ["si", "rubidium", []]);
  view.units = { system: "atomic" };
  for (const text of [asLink(view), asFrame(view)]) assert.match(text, /units=atomic&scale=electron/, "the first scale is named too");
  view.units = {};
  assert.match(asLink(view), /units=natural$/, "or whoever opens it would see their own choice");
  for (const text of [asFrame(view), asPage(view), asSlide(view)]) assert.doesNotMatch(text, /units|scale|system/);
  view.destroy();
  assert.equal(read(find("double-slit"), "?units=usual").options.system, "usual");
  assert.match(read(find("double-slit"), "?units=stones").wrong[0], /units can be natural or usual or si or atomic, not "stones"/);
  assert.match(read(find("bell"), "?units=si").wrong[0], /cannot be chosen in this lab/);
  assert.equal(read(find("density-matrix"), "?system=pair").options.params.system, "pair", "a lab's own setting of a name like that stays its own");
});

test("a choice holds for every lab, in other tabs too, and nothing strange in the store stops a page", async () => {
  const KEY = "physics-kits-units", [any, tube] = [find("double-slit"), find("aharonov-bohm")];
  delete localStorage.kept[KEY];
  assert.deepEqual(chosenUnits(any), { system: undefined, scale: undefined });
  const { view } = await panelled();
  keepUnits(view);
  view.units = { system: "si", scale: "helium" };
  assert.deepEqual(chosenUnits(any), { system: "si", scale: "helium" });
  assert.deepEqual(chosenUnits(tube), { system: "si", scale: undefined }, "scales are for the labs that have them");
  const elsewhere = (kept) => {
    localStorage.kept[KEY] = JSON.stringify(kept);
    dispatchEvent({ type: "storage", key: KEY });
  };
  elsewhere({ system: "usual", scales: { any: "rubidium", electrons: "electron-10" } });
  assert.deepEqual([view.units.system, view.units.scale.id], ["si", "rubidium"]);
  assert.equal(chosenUnits(any).system, "usual", "what this lab shows as SI is still the choice that was made");
  elsewhere({ system: "si", scales: { any: "rubidium", electrons: "electron-10" } });
  const pick = $("controls").querySelector(".pick").querySelector("select");
  pick.value = "helium";
  pick.fire("change");
  assert.deepEqual(chosenUnits(any), { system: "si", scale: "helium" }, "a choice that changed nothing here is followed too, and not undone by the next one");
  assert.equal(chosenUnits(tube).scale, "electron-10", "and that of other labs is left alone");
  view.destroy();
  const { view: other, inputs } = await panelled(chosenUnits(tube), "aharonov-bohm");
  keepUnits(other);
  assert.equal(other.units.scale.id, "electron-10");
  inputs[2].fire("input");
  assert.deepEqual([chosenUnits(any), chosenUnits(tube)], [{ system: "atomic", scale: "helium" }, { system: "atomic", scale: "electron-10" }]);
  other.destroy();
  for (const strange of ["{", "null", "[]", '{"system":7,"scales":3}', '{"system":"stones","scales":{"any":"moon"}}']) {
    localStorage.kept[KEY] = strange;
    const units = new Units(find("tunnelling"), chosenUnits(find("tunnelling")));
    assert.deepEqual([units.system, units.scale.id], ["natural", "electron"], strange);
  }
  delete localStorage.kept[KEY];
});

test("a shared link shows the units and the particle that it was made with, whatever the reader has chosen, and leaves their choice alone", async () => {
  const kept = JSON.stringify({ system: "usual", scales: { any: "helium" } });
  const opened = async (search, touch = false) => {
    localStorage.kept["physics-kits-units"] = kept;
    parse('<body><div id="s"></div></body>');
    Object.assign(location, { pathname: "/demo/tunnelling/", search });
    const view = place(find("tunnelling"), $("s"));
    const { system, scale } = view.units;
    if (touch) view.units = { ...view.units.asked, system: "atomic" };
    view.destroy();
    return [system, scale.id];
  };
  assert.deepEqual(await opened(""), ["usual", "helium"]);
  const { view } = await panelled({}, "tunnelling");
  const link = (units) => ((view.units = units), `?${asLink(view)}`);
  assert.deepEqual(await opened(link({ system: "si" })), ["si", "electron"]);
  assert.deepEqual(await opened(link({ system: "atomic", scale: "rubidium" })), ["atomic", "rubidium"]);
  assert.equal((await opened(link({})))[0], "natural");
  assert.deepEqual(await opened("?units=si"), ["si", "electron"], "written by hand, it means the lab's first scale");
  assert.deepEqual(await opened("?scale=rubidium"), ["usual", "rubidium"], "a particle alone goes with the reader's own units");
  assert.deepEqual(await opened("?height=8"), ["usual", "helium"], "one from before there was a choice says nothing about units");
  assert.equal(localStorage.kept["physics-kits-units"], kept);
  await opened("?units=si&scale=rubidium", true);
  assert.deepEqual(chosenUnits(find("tunnelling")), { system: "atomic", scale: "helium" }, "the particle came with the link, and nobody chose it here");
  view.destroy();
  delete localStorage.kept["physics-kits-units"];
  location.search = "";
});

test("an address with units alone leaves the settings of the tab, and its units go once others are chosen, and not before", () => {
  const KEY = "physics-kits-units";
  localStorage.kept[KEY] = JSON.stringify({ system: "usual", scales: {} });
  sessionStorage.setItem("qmkit-tunnelling", JSON.stringify({ height: 9 }));
  parse('<body><div id="s"></div></body>');
  Object.assign(location, { pathname: "/demo/tunnelling/", search: "?units=si" });
  const view = place(find("tunnelling"), $("s"));
  assert.deepEqual([view.params.height, view.units.system], [9, "si"]);
  dispatchEvent({ type: "pageshow", persisted: true });
  assert.equal(view.units.system, "si", "coming back to the page is no choice");
  assert.equal(location.search, "?units=si");
  view.units = { ...view.units.asked, system: "atomic" };
  assert.ok(!location.search, "or a reload would bring the old ones back");
  localStorage.kept[KEY] = JSON.stringify({ system: "natural", scales: {} });
  dispatchEvent({ type: "pageshow", persisted: true });
  assert.equal(view.units.system, "natural", "what was chosen on another page meanwhile is followed");
  view.destroy();
  delete localStorage.kept[KEY];
  delete sessionStorage.kept["qmkit-tunnelling"];
  location.search = "";
});

test("a lab's own setting called system is a setup, also when it stands alone in the address", () => {
  sessionStorage.setItem("qmkit-perturbation", JSON.stringify({ system: "two", order: 2 }));
  parse('<body><div id="s"></div></body>');
  Object.assign(location, { pathname: "/demo/perturbation/", search: "?system=oscillator" });
  const view = place(find("perturbation"), $("s"));
  assert.deepEqual([view.params.system, view.params.order], ["oscillator", defaults(find("perturbation")).order]);
  view.destroy();
  delete sessionStorage.kept["qmkit-perturbation"];
  location.search = "";
});

test("what the switch hides is out of sight, though the page gives a <small> and a row a display of their own", () => {
  const css = readFileSync(new URL("../../demos/style.css", import.meta.url), "utf8");
  for (const it of ["small[hidden]", ".controls .pick[hidden]"]) assert.match(css, new RegExp(`${it.replace(/[.[\]]/g, "\\$&")}[^{}]*{ display: none; }`));
});

test("a lab with a quantity that its units do not have is refused when it is written", () => {
  const lab = (more, units = find("tunnelling").units) => () => define({ name: "x", title: "X", params: { a: range("A", [0, 1, 0.1], 0, more) }, clock: {}, simulate() {}, pictures: { stage: {} }, units });
  assert.doesNotThrow(lab({ of: "length" }));
  assert.throws(lab({ of: "colour" }), /a is a colour, which "electron" does not have in the units "usual"/);
  assert.throws(lab({ of: "length" }, null), /a is a length, so the lab needs `units`/);
});
