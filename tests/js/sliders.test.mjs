// Every control of every demo, moved as a hand would. Each belongs to a setting that there is, and each setting has one. At both ends of a
// slider and for every choice the simulation goes on from there, with a number wherever there was one, and says something sound. And each
// makes a difference to what comes out, so none is a slider that does nothing. A setting that counts only beside another, as the wait between two
// pulses does, is tried where it counts.
//
//     node tests/js/sliders.test.mjs            all of them
//     node tests/js/sliders.test.mjs golf cat   some
//     node tests/js/sliders.test.mjs --list     their names, the slow ones first, for tools/check_all.sh settings

import { test } from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { $, parse, run as pass, settle as watch } from "./page.mjs";
import { demos } from "../../demos/all.js";
import { mount } from "../../demos/index.js";
import { advanced } from "../../demos/kit/advanced.js";
import { controls } from "../../demos/kit/controls.js";
import { chosen, defaults, holds, settle } from "../../demos/kit/define.js";
import { draw } from "../../demos/kit/pictures.js";
import { Run } from "../../demos/kit/run.js";
import { stillTime } from "../../demos/kit/still.js";
import { themeOf } from "../../demos/kit/style.js";

const asked = process.argv.slice(2);
const SLOW = ["bragg", "quantum-fluid", "bowling", "superposed-bragg", "sandbox", "interferometer", "sculptor", "cat"];
if (asked[0] === "--list") {
  console.log([...SLOW, ...demos.map(({ name }) => name).filter((name) => !SLOW.includes(name))].join("\n"));
  process.exit();
}
const all = asked.length ? demos.filter(({ name }) => asked.includes(name)) : demos;
const SKIP = ["backend"]; // backends.test.mjs has that

/** Something with settings as a view has them, for a form, but whose run is worked out at once and without a page. */
class Bench {
  #heard = new Set();
  constructor(demo, params = {}) {
    Object.assign(this, { demo, run: new Run(demo, params, { seed: 1 }), probing: null, progress: 1 });
  }
  get params() { return this.run.params; }
  get t() { return this.run.t; }
  get end() { return this.run.end; }
  get shown() { return { frame: this.run.frame, params: this.run.params }; }
  get real() { return this.run.real; }
  set(params) {
    this.run.set(params);
    for (const f of this.#heard) f();
  }
  on(_, f) { this.#heard.add(f); }
}
const form = (view) => {
  parse('<!DOCTYPE html><div id="a"></div>');
  controls(view, $("a"));
  controls(view, $("a"), { advanced: true });
  return $("a").querySelectorAll("[data-param]");
};

/** The places in plain data where a wave, a map or another list of numbers has one that is none. */
function holes(it, path = "", out = new Set()) {
  if (ArrayBuffer.isView(it)) it.some?.((v) => !Number.isFinite(v)) && out.add(path);
  else if (Array.isArray(it)) for (const v of it) holes(v, path, out);
  else if (it && typeof it === "object") for (const k of Object.keys(it)) holes(it[k], `${path}.${k}`, out);
  return out;
}
const WRONG = /NaN|undefined|Infinity|\[object/;
const drawn = (demo, run, width) => Object.keys(demo.pictures).map((picture) => draw(demo, run, { picture, width, height: 0.625 * width, theme: themeOf("dark") }));
/** What a run shows and says, and what is wrong with it. */
function sound(demo, run, about) {
  const { frame, params, readings } = run;
  assert.deepEqual([...holes(frame)], [], `${about}: not a number`);
  const told = demo.tell(frame, params);
  for (const text of [told.story ?? "", told.key ?? "", ...(told.figure ?? []), ...(told.rows ?? []).flat().filter((t) => t !== null)]) {
    assert.equal(typeof text, "string", `${about}: it says ${text}`);
    assert.doesNotMatch(text, WRONG, about);
  }
  for (const [k, v] of Object.entries(readings)) assert.ok(v === null || Number.isFinite(v) || Array.isArray(v), `${about}: ${k} is ${v}`);
  for (const svg of drawn(demo, run, 200)) assert.doesNotMatch(svg.replace(/base64,[^"]*/g, ""), WRONG, `${about}: a picture`);
}

const applies = (p, params) => !p.off?.(params) && (!p.when || p.when(params));
const ends = (p, params) => (p.kind === "range" ? p.limits?.(params) ?? [p.min, p.max] : p.kind === "choice" ? p.options.map(([v]) => v).filter((v) => v !== "finest") : p.kind === "letters" ? ["auto", ...p.options.map(([v]) => v.repeat(4))] : ["none", ...p.options.map(([v]) => v)]);
/** Where a demo has settings for a quick look, they do here, and so do a small box of fluid, whose grid is a small one, and a short, weak pulse. */
const QUICK = { "quantum-fluid": { box: 30, healing: 0.8 }, "superposed-bragg": { duration: 10, rabi: 1 }, bragg: { duration: 3 } };
const quickly = (demo, name) => Object.fromEntries(Object.entries({ ...demo.clock.quick, ...QUICK[demo.name] }).filter(([k]) => k !== name));
/** What a hand has to do first for some settings to count: those of a game count once it is played. */
const PLAYED = {
  "quantum-measurement": (run) => { // whether a change counts from the next pulse shows once a hand has made one on the way
    run.set({ sending: "train" });
    run.seek(run.end / 2);
    run.set({ squeeze: 0.3, amplitude: 3.3, photons: 2 });
    run.seek(0.98 * run.end);
  },
  bowling: (run) => {
    run.act("newGame");
    run.act("bowl");
    while (run.frame.phase === "roll") run.advance(0.1);
  },
  eigenstates: (run) => [2, 5].forEach((n) => run.act("pick", n)),
  "gate-noughts": (run) => {
    // A tie at once, so that it is the other side's turn to start.
    run.act("begin");
    run.act("tie");
    run.advance(1.3);
    run.act("agree");
    run.act("begin");
    for (let turn = 0; turn < 7; turn++) {
      for (const [gate, a, b] of [["h", 4], ["cnot", 0, 1], ["cnot", 0, 1], ["x", 3], ["measure", 4], ["measure", 8]]) run.act("play", { gate, a, b });
      run.advance(0.7);
    }
  },
  noughts: (run) => {
    run.act("begin");
    for (let turn = 0; turn < 5; turn++) {
      for (let a = 0; a < 9; a++) for (let b = a + 1; b < 9; b++) run.act("mark", a, b);
      run.act("settle", 0);
      run.advance(0.7);
    }
  },
  periodic: (run) => {
    run.act("drop", "2p", [0.5, 0.5]);
    run.advance(3);
  },
  "quantum-fluid": (run) => {
    for (const at of [[-0.4, 0], [0.4, 0]]) {
      run.act("hold", at);
      run.advance(0.04);
    }
  },
  starlight: (run) => {
    run.act("begin");
    run.act("pick", run.frame.options.findIndex(({ fits }) => !fits));
  },
};
/** Settings of what a press on the picture does, with the others that they need for it. They are tried with a press, at the end. */
const HANDS = {
  eigenstates: { tool: {}, strength: { tool: "hill" }, size: { tool: "hill" } },
  "fourier-flight": { tool: {}, brush: {}, phase: { tool: "phase" } },
  interferometer: { tool: {} },
  sandbox: { tool: {}, brush: { tool: "wall" }, strength: { tool: "wall" }, width: { tool: "throw" }, join: { tool: "throw" } },
};
const BUTTONS = ["eigenstates, sound"]; // on the picture, and nowhere among the controls
const POINTED = ["gate-noughts, preview", "gate-noughts, names"]; // under a pointer only, and too small to write here: the test of that lab looks there
/** Settings with which the one called `name` counts: the usual ones if they do, or with one or two others changed. */
function* places(demo, name) {
  const p = demo.params[name];
  const others = Object.entries(demo.params).filter(([k]) => k !== name && !SKIP.includes(k)).flatMap(([k, o]) => ends(o, defaults(demo)).map((v) => ({ [k]: v })));
  const quick = quickly(demo, name);
  const tries = [{}, ...Object.values(demo.presets), ...others];
  for (const one of tries) if (applies(p, settle(demo, { ...one, ...quick }))) yield { ...one, ...quick };
  for (const one of others) for (const two of others) if (applies(p, settle(demo, { ...one, ...two, ...quick }))) yield { ...one, ...two, ...quick };
}

/** Everything that there is to see: the frame, the words and, if asked, the pictures. */
const shown = (demo, run) => {
  const { params: _, ...frame } = run.frame;
  return {
    data: JSON.stringify([frame, run.pace, demo.tell(run.frame, run.params)], (k, v) => (ArrayBuffer.isView(v) ? Array.from(v) : v)),
    pictures: () => drawn(demo, run, 320).join("\n"),
  };
};
/** Whether two runs that differ in one setting come to look different, somewhere where it counts. */
function matters(demo, name, p, short) {
  const play = PLAYED[demo.name];
  let tried = 0;
  for (const place of places(demo, name)) {
    const params = settle(demo, place);
    const [a, ...rest] = ends(p, params);
    const b = p.kind === "range" ? rest.at(-1) : rest.find((v) => v !== a);
    const runs = [a, b].map((v) => new Run(demo, { ...place, [name]: v }, { seed: 1 }));
    const times = new Set([short, stillTime(demo, params) || short, ...(demo.heavy ? [] : [Math.min(runs[0].end, 400)])]);
    for (const t of times) {
      const [x, y] = runs.map((run) => {
        run.seek(Math.min(t, run.end));
        play?.(run);
        return shown(demo, run);
      });
      if (x.data !== y.data || x.pictures() !== y.pictures()) return true;
    }
    if (++tried > 6) return false;
  }
  return false;
}

for (const demo of all) {
  const mine = Object.entries(demo.params).filter(([name]) => !SKIP.includes(name));
  const byHand = Object.keys(HANDS[demo.name] ?? {});
  const whole = new Run(demo, {}, { seed: 1 }).end;
  const short = demo.heavy ? 0.04 : Math.min(400, Number.isFinite(whole) ? whole / 5 : demo.clock.unit === "pairs" ? 400 : 2);
  test(`${demo.name}: every control has its setting, and every setting its control`, () => {
    const names = new Set(form(new Bench(demo)).map((e) => e.dataset.param));
    if (demo.compact) {
      assert.ok(!names.has(demo.modes), "its views are buttons on the picture, which the last test presses");
      names.add(demo.modes);
    }
    assert.deepEqual([...names].sort(), Object.keys(demo.params).sort());
  });
  test(`${demo.name}: every control does something, and nothing breaks at its ends`, () => {
    for (const [name, p] of mine) {
      const about = `${demo.name}, ${name}`;
      if (BUTTONS.includes(about) || POINTED.includes(about)) continue;
      const where = places(demo, name).next().value;
      assert.ok(where, `${about}: with no settings does it count`);

      const view = new Bench(demo, where);
      if (demo.compact && name === demo.modes) {
        assert.ok(matters(demo, name, p, short), about);
        continue;
      }
      const inputs = form(view).filter((e) => e.dataset.param === name);
      view.run.advance(short / 8);
      if (p.kind === "letters") { // a row for each thing, whose letters change that one alone, and a button that leaves all to the lab
        const start = view.params[name];
        for (const input of inputs) {
          input.fire("input");
          const [i, places] = [Number(input.name.split("-").at(-1)), p.places(view.params, view.run.frame)];
          assert.equal(view.params[name][i], input.value, about);
          assert.deepEqual(places.map(([, , letter]) => letter), [...view.params[name]], `${about}: what is set is what counts`);
          sound(demo, view.run, `${about}=${view.params[name]}`);
        }
        $("a").querySelectorAll("fieldset.each button")[0].fire("click");
        assert.equal(view.params[name], start, about);
        assert.ok(matters(demo, name, p, short), about);
        continue;
      }
      const came = [];
      for (const value of ends(p, view.params)) {
        if (p.kind === "several") {
          for (const input of inputs) {
            input.checked = value === input.value;
            input.fire("input");
          }
          assert.deepEqual(chosen(view.params[name]), value === "none" ? [] : [value], about);
        } else if (inputs[0].type === "range") {
          inputs[0].value = String(p.log ? (value === ends(p, view.params)[0] ? 0 : 1000) : value);
          inputs[0].fire("input");
        } else if (inputs[0].tag === "select") {
          inputs[0].value = String(p.options.findIndex(([v]) => v === value));
          inputs[0].fire("change");
        } else inputs.find((e) => e.value === String(value)).fire("input");
        if (p.kind !== "several") assert.equal(view.params[name], value, about);
        view.run.advance(short / 8);
        sound(demo, view.run, `${about}=${value}`);
        if (Math.abs(view.t - Math.min(short / 8, view.end)) < 1e-9) came.push(shown(demo, view.run).data); // it started again
        assert.equal(typeof (typeof p.label === "function" ? p.label(view.params) : p.label), "string");
        assert.equal(typeof p.text(view.params[name], view.params), "string");
      }
      if (new Set(came).size < 2 && !byHand.includes(name)) assert.ok(matters(demo, name, p, short), `${about}: it makes no difference`);
    }
  });
}

for (const demo of all.filter(({ name }) => HANDS[name])) {
  test(`${demo.name}: a press on the picture goes by the settings for it`, async () => {
    for (const [name, more] of Object.entries(HANDS[demo.name])) {
      const came = new Set();
      const values = ends(demo.params[name], settle(demo, more));
      for (const value of values) {
        parse('<!DOCTYPE html><div id="a"></div>');
        const view = mount($("a"), demo.name, { seed: 1, play: false, params: { ...quickly(demo), ...more, [name]: value } });
        watch([$("a")]);
        await pass(3);
        await view.settled();
        const at = (clientX, clientY) => ({ clientX, clientY, pointerId: 1, pointerType: "mouse", button: 0 });
        const { canvas } = view.main;
        canvas.fire("pointerdown", at(120, 90));
        for (const [x, y] of [[130, 80], [150, 95], [150, 120], [125, 110]]) canvas.fire("pointermove", at(x, y));
        canvas.fire("pointerup", at(125, 110));
        await view.settled();
        assert.equal(view.params[name], value);
        came.add(JSON.stringify(view.shown.frame, (k, v) => (ArrayBuffer.isView(v) ? Array.from(v) : v)));
        view.destroy();
      }
      assert.equal(came.size, values.length, `${demo.name}, ${name}: each does something of its own`);
    }
  });
}

for (const demo of all.filter(({ compact }) => compact)) {
  test(`${demo.name}: a short panel has lists, shows only what counts, and leaves its views to the picture`, async () => {
    parse('<!DOCTYPE html><div id="a"></div><div id="b"></div>');
    const view = mount($("a"), demo.name, { seed: 1, play: false, buttons: true });
    watch([$("a")]);
    await pass(3);
    const panel = controls(view, $("b"));
    const names = (it) => it.querySelectorAll("[data-param]").map((e) => e.dataset.param);
    assert.ok(panel.querySelector("select.presets") && !panel.querySelector(".stay"));
    const more = advanced(view, $("b"));
    more.open = true;
    more.fire("toggle");
    assert.equal(Boolean(more.querySelector(".stay")), holds(demo), "staying at a time is among the advanced ones, where a time means something");
    assert.ok(!names(panel).includes(demo.modes));
    for (const [value, words] of demo.params[demo.modes].options) {
      $("a").querySelectorAll("button").find((b) => b.textContent === words).fire("click");
      await view.settled();
      assert.equal(view.params[demo.modes], value);
      const open = panel.children.filter((row) => ["label", "fieldset"].includes(row.tag) && !row.hidden).length;
      assert.ok(open <= (["sandbox", "mirror"].includes(value) ? 5 : 4), `${value} has ${open} settings in sight`);
    }
    view.destroy();
    // What is hidden has to be so on the page too, where a rule for the layout of a row could show it again.
    const style = readFileSync(new URL("../../demos/style.css", import.meta.url), "utf8");
    for (const row of [".controls .pick", ".slide", ".choice"]) assert.ok(style.includes(`${row}[hidden]`), `${row} can hide`);
  });
}
