// The conventions that a lab's numbers are in: the factors against the library's own, what a lab says its width is against the wave that it starts, the words on sliders and figures, the list in
// the panel, and what a link, a frame, a file and the next visit keep of it. The run and its settings must never notice.
//
//     node --test tests/js/conventions.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, all, parse, run, settle } from "./page.mjs";
import { asFrame, asLink, asPage } from "../../demos/kit/advanced.js";
import { CONVENTIONS, KEY, asText, chosenConventions, conventionsOf, first, fromText, labelled, times, valid } from "../../demos/kit/conventions.js";
import { defaults, define, range } from "../../demos/kit/define.js";
import { read } from "../../demos/kit/given.js";
import { mount } from "../../demos/kit/mount.js";
import { panel } from "../../demos/kit/panel.js";
import { asFile, fromFile } from "../../demos/kit/share.js";
import { keepUnits, chosenUnits } from "../../demos/kit/units.js";
import { place } from "../../demos/page.js";
import { demos, find } from "../../demos/all.js";
import * as qm from "../../js/qmkit.js";
import { Tilted } from "../../demos/bloch-oscillations.js";
import { NX, start as lattice } from "../../demos/hofstadter.js";

globalThis.localStorage = { kept: {}, getItem(k) { return this.kept[k] ?? null; }, setItem(k, v) { this.kept[k] = v; } };
const having = demos.filter((demo) => conventionsOf(demo).length);
const near = (a, b, within = 1e-9) => assert.ok(Math.abs(a / b - 1) < within, `${a} is not ${b}`);
const open = (demo, options = {}) => { parse('<body><div id="lab"></div><div id="beside"></div></body>'); return mount($("lab"), demo, { play: false, worker: false, ...options }); };

test("each factor is the library's own", () => {
  const names = { rabi: { full: "full", half: "half" }, width: { sigma: "sigma", fwhm: "fwhm", waist: "waist", amplitude: "amplitude" } };
  const { signature, ...known } = CONVENTIONS; // the library has no spacetime: it is for SRKit's labs, which take this file
  assert.deepEqual([signature.convert, ...Object.values(signature.options).map(({ by }) => by)], [undefined, 1, -1]);
  for (const [name, { convert, options }] of Object.entries(known)) {
    assert.deepEqual(Object.keys(options), Object.keys(names[name]));
    for (const [id, { by }] of Object.entries(options)) near(by, qm.conventions.convert(1, convert, names[name][first(name)], id));
  }
});

test("a Rabi frequency in either convention gives the chance that the list promises", () => {
  for (const t of [0.1, 0.7, 1.9]) {
    const p = qm.qubit.rabi({ omega: 1.3, delta: 0, t });
    near(p, Math.sin((1.3 * t) / 2) ** 2);
    near(p, Math.sin(1.3 * CONVENTIONS.rabi.options.half.by * t) ** 2);
  }
});

test("a width of 1σ is one standard deviation of where the particle is found, also where a lab counts another way", () => {
  const spread = (chance) => {
    const [n, m] = [chance.reduce((s, p) => s + p, 0), chance.reduce((s, p, i) => s + p * i, 0)];
    return Math.sqrt(chance.reduce((s, p, i) => s + p * (i - m / n) ** 2, 0) / n);
  };
  const { params } = find("hofstadter");
  const { re, im } = lattice({ packet: "bulk", lattice: "plain", width: 2 }, [1, 4], {});
  const columns = Array.from({ length: NX }, (_, x) => re.reduce((sum, v, i) => (i % NX === x ? sum + v * v + im[i] * im[i] : sum), 0));
  near(spread(columns), 2 * times(params.width, {}), 1e-3);
  near(times(params.width, {}), Math.SQRT1_2);
  for (const width of [2, 4]) { // on a lattice the ripples of the wells lie on it, which leave a wide packet's width as it is
    const { psi, grid: { x } } = new Tilted({ depth: 2.5, force: 0.06, width });
    near(spread(Array.from(psi.re, (v, i) => v * v + psi.im[i] ** 2)) * (x[1] - x[0]), width, 0.01);
  }
  const grid = qm.packets.freeGaussian({ sigma0: 1.7, x0: 0, k0: 1 }).psi(Float64Array.from({ length: 2001 }, (_, i) => (i - 1000) / 50));
  near(spread(Array.from(grid.re, (v, i) => v * v + grid.im[i] ** 2)) / 50, 1.7, 1e-6);
});

test("a slider and a figure read in what was picked, with its name behind the label, and the settings and the run stay as they are", () => {
  assert.ok(having.length > 8, having.map(({ name }) => name).join());
  for (const demo of having) {
    const view = open(demo);
    const before = JSON.stringify(view.params);
    const every = (as) => {
      view.units = { ...view.units.asked, as };
      return Object.entries(demo.params).filter(([, p]) => p.as).map(([name, p]) => [view.units.text(p, view.params[name], view.params), labelled("Width", p, view.units.as)]);
    };
    const usual = every({});
    for (const name of conventionsOf(demo)) for (const [id, { by, short }] of Object.entries(CONVENTIONS[name].options)) {
      if (id === first(name)) continue;
      every({ [name]: id }).forEach(([text, label], i) => {
        assert.notEqual(text, usual[i][0], `${demo.name}: ${name} ${id}`);
        assert.ok(label.endsWith(short));
        const [a, b] = [text, usual[i][0]].map((it) => parseFloat(it.replace(/^\$/, "")));
        assert.ok(Math.abs(a / b / by - 1) < 0.12, `${demo.name}: ${text} for ${usual[i][0]}`); // as finely as they are written
      });
    }
    assert.equal(JSON.stringify(view.params), before);
    view.destroy();
  }
});

test("the figures of a lab go along", async () => {
  const rows = async (name, as) => {
    const view = open(find(name), { as, time: 0 });
    settle([$("lab")]);
    await run(50, () => view.shown);
    const { rows: its } = view.demo.tell(view.shown.frame, view.shown.params, view.units.say);
    view.destroy();
    return its;
  };
  const value = (its, start) => parseFloat(its.find(([label]) => label.startsWith(start))[1]);
  near(value(await rows("interferometer", { rabi: "half" }), "Peak Rabi") * 2, value(await rows("interferometer", {}), "Peak Rabi"), 0.02);
  // A number that is copied, or stands in a picture of the page, says itself which one it is in.
  for (const [lab, name, picked] of [["interferometer", "rabi", "half"], ["bowling", "width", "fwhm"]]) {
    const { options } = CONVENTIONS[name], such = (its) => its.map(([label]) => label).filter((label) => /Rabi|Width when/.test(label));
    for (const id of [first(name), picked]) {
      const labels = such(await rows(lab, { [name]: id }));
      assert.ok(labels.length && labels.every((label) => label.endsWith(options[id].short)), labels.join());
    }
  }
  near(value(await rows("bowling", { width: "waist" }), "Width when"), 2 * value(await rows("bowling", {}), "Width when"), 0.04);
});

test("the panel has a list for each convention, and what is picked holds for every lab", () => {
  localStorage.kept = {};
  const view = open(find("golf"));
  keepUnits(view);
  panel(view, $("beside"));
  const pick = all().find((e) => e.dataset?.convention === "width");
  assert.equal(pick.value, "sigma");
  const label = () => all().find((e) => e.dataset?.param === "width").attributes["aria-label"];
  assert.match(label(), /σ/);
  pick.value = "fwhm";
  pick.fire("change");
  assert.match(label(), /FWHM/);
  assert.deepEqual(chosenConventions(), { width: "fwhm" });
  assert.deepEqual(chosenUnits(find("scars")).as, { width: "fwhm" });
  view.destroy();
  const other = open(find("bloch"));
  keepUnits(other);
  other.units = { ...other.units.asked, as: { rabi: "half" } };
  assert.deepEqual(chosenConventions(), { rabi: "half", width: "fwhm" }, "one that this lab has nothing of stays");
  other.destroy();
  localStorage.kept = { [KEY]: "{ not JSON" };
  assert.deepEqual(chosenConventions(), {});
});

test("a link, a frame, a call and a file say which one, and somebody else's pick changes none of them", () => {
  const demo = find("carpet"), view = open(demo, { as: { width: "fwhm" } });
  assert.match(asLink(view), /conventions=width-fwhm/);
  assert.deepEqual(read(demo, asLink(view)).options.as, { width: "fwhm" });
  assert.match(asFrame(view), /conventions=width-fwhm/);
  assert.match(asPage(view), /as: \{"width":"fwhm"\}/);
  const file = asFile(view);
  view.units = { ...view.units.asked, as: {} };
  assert.match(asLink(view), /conventions=width-sigma/, "or whoever opens it would see it in their own");
  assert.doesNotMatch(asFrame(view), /conventions/);
  assert.deepEqual(fromFile(view, file), []);
  assert.deepEqual(view.units.as, { width: "fwhm" });
  view.destroy();
  assert.deepEqual(read(demo, "conventions=width-nonsense").options.as, {});
  assert.match(read(demo, "conventions=rabi-half").wrong[0], /can be of width/);
  assert.match(read(find("double-slit"), "conventions=width-fwhm").wrong[0], /cannot be chosen/);
  assert.deepEqual(fromText(asText({ rabi: "half" }, find("bloch"))), { rabi: "half" });
  assert.deepEqual(valid({ width: "sigma", constructor: "x", rabi: "toString" }), {});
});

test("a lab cannot name a convention that there is not, nor have such a number typed", () => {
  const { name, title, clock, simulate, pictures } = find("golf");
  const with_ = (more) => () => define({ name, title, clock, simulate, pictures, params: { w: range("w", [0, 1, 0.1], 0.5, more) } });
  assert.throws(with_({ as: "colour" }), /no convention called "colour"/);
  assert.throws(with_({ as: "width", exact: true }), /typed/);
  assert.deepEqual(with_({ as: "width" })().tell({}, {}), {}, "and one that tells nothing goes on telling nothing");
});
