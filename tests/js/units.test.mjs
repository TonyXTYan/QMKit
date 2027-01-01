// The units that a lab's numbers are shown in: the sizes against the constants themselves, the words on sliders and figures, the switch in the panel, and what a link, a frame and the next visit
// keep of it. The run and its settings must never notice.

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { $, parse, settle } from "./page.mjs";
import { asFrame, asLink, asPage, asSlide } from "../../demos/kit/advanced.js";
import { controls } from "../../demos/kit/controls.js";
import { times } from "../../demos/kit/conventions.js";
import { defaults, define, range } from "../../demos/kit/define.js";
import { read } from "../../demos/kit/given.js";
import { mount } from "../../demos/kit/mount.js";
import { panel } from "../../demos/kit/panel.js";
import { Run } from "../../demos/kit/run.js";
import { place } from "../../demos/page.js";
import { still } from "../../demos/kit/still.js";
import { Units, chosenUnits, keepUnits, suited, written } from "../../demos/kit/units.js";
import { demos, find } from "../../demos/all.js";

globalThis.localStorage = { kept: {}, getItem(k) { return this.kept[k] ?? null; }, setItem(k, v) { this.kept[k] = v; } };
const measured = demos.filter(({ units }) => units);
const near = (a, b, within = 1e-6) => assert.ok(Math.abs(a / b - 1) < within, `${a} is not ${b}`);
const HBAR = 1.054571817e-34, EV = 1.602176634e-19, KB = 1.380649e-23, U = 1.66053906892e-27, BOHR = 5.29177210544e-11, HARTREE = 4.3597447222e-18;

const ELECTRON = 9.1093837139e-31, H = 2 * Math.PI * HBAR, G = 9.80665;
const scalesOf = (id) => measured.find(({ units }) => units.id === id).units.scales;

test("what a 1 of a lab stands for follows from the mass and the length", () => {
  const masses = { any: { electron: [ELECTRON, 1e-9], helium: [4.002602 * U, 1e-6], rubidium: [86.90918 * U, 1e-6] }, electrons: { electron: [ELECTRON, 1e-9], "electron-10": [ELECTRON, 1e-8] },
    box: { electron: [ELECTRON, 1e-8], rubidium: [86.90918 * U, 1e-5] } };
  for (const [lab, known] of Object.entries(masses)) {
    assert.deepEqual(scalesOf(lab).map(({ id }) => id), Object.keys(known));
    for (const { id, in: { usual, si, atomic } } of scalesOf(lab)) {
      const [m, length] = known[id];
      const energy = HBAR ** 2 / (m * length ** 2), time = (m * length ** 2) / HBAR;
      const [warm, near_] = usual.energy.unit === "K" ? [KB, 1e-6] : [EV, 1e-9];
      near(si.length.by, length);
      near(si.energy.by, energy);
      near(si.time.by, time);
      near(si.force.by, energy / length);
      near(si.velocity.by, length / time);
      near(usual.energy.by, energy / warm);
      near(usual.force.by, (energy / warm / length) * near_);
      assert.equal(usual.force.unit, near_ === 1e-6 ? "K/µm" : "eV/nm");
      near(atomic.length.by, length / BOHR);
      near(atomic.energy.by, energy / HARTREE);
      near(atomic.time.by, (time * HARTREE) / HBAR);
      near(atomic.force.by, (energy / length / HARTREE) * BOHR);
      near(atomic.velocity.by, (length / time / BOHR) * (HBAR / HARTREE));
      if (lab !== "box") continue;
      near(si.revival.by, H / ((Math.PI * HBAR) ** 2 / (2 * m * length ** 2)), 1e-6); // h over the lowest energy
      near(si.push.by, (Math.PI * HBAR) / (m * length));
    }
  }
});

test("a lattice, a trap, hops, light in a box and particles have the sizes that their own formulas give", () => {
  for (const { id, in: { usual, si } } of scalesOf("lattice")) {
    const [m, d] = { strontium: [87.905612 * U, 266e-9], caesium: [132.905452 * U, 426e-9] }[id];
    const recoil = H ** 2 / (8 * m * d ** 2);
    near(si.length.by, d);
    near(si.energy.by, recoil);
    near(si.time.by, HBAR / recoil);
    near(si.force.by, recoil / d);
    near(usual.energy.by, recoil / H);
    near(usual.force.by, recoil / d / (m * G));
  }
  // The lab's notes say that gravity gives strontium 575 Hz from well to well.
  const [{ in: { usual: hanging } }] = scalesOf("lattice");
  near((575 / hanging.energy.by) * hanging.force.by, 1, 2e-3);
  for (const lab of ["trap", "cloud"]) {
    for (const { id, in: { usual, si } } of scalesOf(lab)) {
      const [m, f] = { rubidium: [86.90918 * U, 100], calcium: [39.962591 * U, 1e6], helium: [4.002602 * U, 500] }[id];
      near(si.length.by, Math.sqrt(HBAR / (m * 2 * Math.PI * f)));
      near(si.turn.by, 1 / f);
      near(si.energy.by, H * f);
      near(si.force.by, (H * f) / si.length.by);
      near(usual.energy.by, (H * f) / KB);
    }
  }
  for (const { id, in: { usual, si } } of scalesOf("hopping")) {
    const [J, unit] = { atoms: [H * 100, H], qubits: [H * 1e7, H], electrons: [EV, EV] }[id];
    near(si.energy.by, J);
    near(usual.energy.by, J / unit);
    near(si.time.by, HBAR / J);
    near(si.rate.by, J / HBAR);
    near(si.speed.by, J / HBAR);
  }
  for (const { id, in: { usual, si } } of scalesOf("coupling")) {
    const f = { rydberg: 25e3, optical: 1e7, circuit: 1e8 }[id];
    near(usual.rate.by, f);
    near(si.loss.by, 2 * Math.PI * f);
    near(si.time.by, 1 / (2 * Math.PI * f));
  }
  const C = 299792458, [{ in: { natural, si } }] = scalesOf("nuclear");
  near(natural.length.by, 1 / 0.1973269804); // ħc is 0.197 GeV fm
  near(natural.time.by, (1e-24 * C * 1e15) / 0.1973269804);
  assert.deepEqual([natural.mass.by, natural.momentum.by, natural.energy.by], [1, 1, 1]);
  near(si.mass.by, (1e6 * EV) / C ** 2);
  near(si.momentum.by, (1e6 * EV) / C);
  near(si.energy.by, 1e6 * EV);
  near(si.density.by, (1e6 * EV) / 1e-30);
  near(natural.density.by, 1e-3 * 0.1973269804 ** 2);
});

test("a slider that shows something else than its value does so in every unit, and a figure and a time in the lab's own have its words", () => {
  const cat = find("cat"), { alpha } = cat.params, si = new Units(cat, { system: "si" });
  assert.equal(si.text(alpha, 1, { state: "cat" }), `${(2 * Math.SQRT2 * 1.0785).toFixed(1)} µm`);
  assert.equal(si.text(alpha, 1, { state: "coherent" }), `${(Math.SQRT2 * 1.0785).toFixed(2)} µm`);
  assert.equal(new Units(cat).say(1.25, "turn", "1.25 turns"), "1.25 turns");
  assert.deepEqual([cat.scrub.text(1.25, {}, si.say), cat.scrub.text(1.25, {}, new Units(cat).say)], ["12.5 ms", "1.25 turns"]);
  assert.deepEqual(si.systems, ["natural", "si"], "it shows lengths and times alone");
  const field = new Units(find("quantum-field"));
  assert.deepEqual([field.system, field.systems.map((id) => field.name(id))], ["usual", ["Natural", "$\\text{MeV}$, $\\text{fm}$", "SI"]]);
});

test("every figure that a lab has with a unit of its own changes with the units, but for what is a share or a count", () => {
  const modes = { "quantum-field": ["race", "poke", "modes", "vacuum"].map((show) => ({ show })), "jaynes-cummings": [{}, { light: "fock" }], cat: [{}, { state: "fock" }] };
  for (const [demo, params] of measured.flatMap((it) => (modes[it.name] ?? [{}]).map((params) => [it, params]))) {
    const run = new Run(demo, params, { seed: 1 });
    run.seek(typeof demo.still === "function" ? demo.still(run.params) : demo.still);
    for (const { id: scale } of demo.units.scales) {
      for (const system of new Units(demo).systems) {
        const units = new Units(demo, { system, scale });
        const { figure = [], key = "", rows = [] } = demo.tell(run.frame, run.params, units.say);
        const told = [figure.join(" "), key, ...rows.filter(([, text]) => text).map((row) => row.join(" ")), demo.scrub?.text(run.t, run.params, units.say) ?? ""];
        for (const text of told) {
          assert.doesNotMatch(text, /undefined|NaN|null|\[object/, `${demo.name}, ${system}`);
          if (!units.own) assert.doesNotMatch(text, /\d(?:\$?[\s\\,]*\$?)(x₀|d\$|J\$|J\/|E_R|\\hbar\s*\\omega|\/ g\$)/, `${demo.name} in ${system}: ${text}`);
          if (system === "natural") assert.doesNotMatch(text, /\d fm\b|\dMeV\/c/, `${demo.name}: ${text}`);
        }
      }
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
  assert.ok(measured.length >= 14);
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
            const its = p.text(p.as ? v * times(p) : v, params); // some count in another convention than the one that they are shown in: conventions.test.mjs
            if (units.own || !p.of || !/\d/.test(its)) assert.equal(text, its);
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
  panel(view, $("controls"));
  const part = $("controls").querySelector("details.advanced");
  part.open = true;
  part.fire("toggle");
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

test("a picture with numbers of its own says in which units they are, and the panel too, as long as others are picked", async () => {
  for (const [name, system, words, buttons = true] of [["hofstadter", "si", "Picture in natural units"], ["hofstadter", "si", "Picture in natural units", false], ["quantum-field", "natural", "Picture in MeV, fm"], ["tunnelling", "si", null]]) {
    const { view, row } = await panelled({ buttons, params: {} }, name);
    const tag = () => $("s").querySelector(".qmkit-units"), note = () => row.querySelector("small");
    if (words) assert.ok(tag().hidden);
    view.units = { system };
    if (words) assert.deepEqual([tag().hidden, tag().textContent, note().hidden, /stay in the lab's own units/.test(note().textContent)], [false, words, false, true]);
    else assert.deepEqual([tag(), note().hidden], [null, true]);
    view.units = {};
    assert.ok(!note().hidden && (!words || tag().hidden));
    view.destroy();
  }
});
test("whoever has picked no units reads how large the lab's own would be", () => {
  assert.equal(new Units(find("tunnelling")).worth, "If a length of 1 is 1 nm, for an electron, a time of 1 is 8.64 fs and an energy of 1 is 76.2 meV.");
  for (const demo of demos.filter((it) => it.units)) for (const { id } of demo.units.scales) {
    const { worth } = new Units(demo, { scale: id });
    assert.match(worth, /^$|^If [^]+ of 1 is [\d.,]+ .+\.$/, demo.name);
    assert.doesNotMatch(worth, /NaN|undefined|,,|, \./);
  }
});
test("every picture that writes a number in the lab's own units says that it does", () => {
  const mine = demos.filter((it) => it.units && !it.heavy && /\d(?:\.\d+)? (?:fm|ħ\/J)</.test(still(it, { seed: 1, width: 900, height: 520 })));
  assert.ok(mine.length > 1);
  for (const demo of mine) assert.ok(demo.pictures.stage.numbers, demo.name);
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

test("a setting that can be typed is typed in the unit that shows, and is held to the same range", async () => {
  parse('<main id="a"></main><aside id="b"></aside>');
  const typed = (more) => range("Typed", [0, 10, 0.1], 5, { of: "length", exact: true, unit: "a.u.", ...more });
  const demo = { ...find("tunnelling"), params: { ...find("tunnelling").params, typed: typed(), half: typed({ is: (v) => 2 * v }), bare: typed({ unit: undefined }) } };
  const view = mount($("a"), demo, { worker: false });
  controls(view, $("b"));
  const at = (name) => $("b").querySelectorAll("input").find((it) => it.dataset.exact === name);
  const field = at("typed"), unit = () => field.parentElement.querySelector("span").textContent;
  assert.deepEqual([field.value, unit(), at("bare").parentElement.querySelector("span").textContent], ["5", "a.u.", ""]);
  for (const system of view.units.systems) {
    view.units = { system };
    const it = view.units.of("length", 5), by = it?.by ?? 1;
    near(Number(field.value), 5 * by, 1e-4);
    assert.ok(!field.parentElement.hidden && (view.units.own ? unit() === "a.u." : unit() !== "a.u." && unit().length > 0), `${system}: ${unit()}`);
    for (const [given, comes] of [[3.7, 3.7], [1e3, 10], [-4, 0]]) {
      field.value = String(given * by);
      field.fire("change");
      assert.ok(Math.abs(view.params.typed - comes) < 1e-6, `${given} in ${system}: ${view.params.typed}`);
      assert.ok(Math.abs(Number(field.value) - comes * by) <= 1e-4 * comes * by, "and it reads what came of it");
    }
    field.value = "";
    field.fire("change");
    assert.equal(view.params.typed, 0, "nothing typed changes nothing");
    view.set({ typed: 5 });
  }
  // A slider that stands for something else than it says is only told in other units.
  const half = at("half"), told = () => [!half.parentElement.hidden, !half.closest(".slide").querySelector("output").hidden];
  view.units = { system: "natural" };
  assert.deepEqual(told(), [true, false]);
  view.units = { system: "si" };
  assert.deepEqual(told(), [false, true]);
  view.destroy();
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
