// Every control of every demo, moved as a hand would. Each belongs to a setting that there is, and each setting has one. At both ends of a
// slider and for every choice the simulation goes on from there, with a number wherever there was one, and says something sound. And each
// makes a difference to what comes out, so none is a slider that does nothing. A setting that counts only beside another, as the wait between two
// pulses does, is tried where it counts.
//
//     node tests/js/sliders.test.mjs            all of them
//     node tests/js/sliders.test.mjs golf cat   some

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse } from "./page.mjs";
import { demos } from "../../demos/all.js";
import { controls } from "../../demos/kit/controls.js";
import { chosen, defaults, settle } from "../../demos/kit/define.js";
import { draw } from "../../demos/kit/pictures.js";
import { Run } from "../../demos/kit/run.js";
import { stillTime } from "../../demos/kit/still.js";
import { themeOf } from "../../demos/kit/style.js";

const asked = process.argv.slice(2);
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
const drawn = (demo, run) => Object.keys(demo.pictures).map((picture) => draw(demo, run, { picture, width: 480, height: 300, theme: themeOf("dark") }));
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
  for (const svg of drawn(demo, run)) assert.doesNotMatch(svg.replace(/base64,[^"]*/g, ""), WRONG, `${about}: a picture`);
}

const applies = (p, params) => !p.off?.(params) && (!p.when || p.when(params));
const ends = (p, params) => (p.kind === "range" ? p.limits?.(params) ?? [p.min, p.max] : p.kind === "choice" ? p.options.map(([v]) => v).filter((v) => v !== "finest") : ["none", ...p.options.map(([v]) => v)]);
/** Where a demo has settings for a quick look, they do here. */
const quickly = (demo, name) => Object.fromEntries(Object.entries(demo.clock.quick ?? {}).filter(([k]) => k !== name));
/** Settings with which the one called `name` counts: the usual ones if they do, or with one or two others changed. */
function* places(demo, name) {
  const p = demo.params[name];
  const others = Object.entries(demo.params).filter(([k]) => k !== name && !SKIP.includes(k)).flatMap(([k, o]) => ends(o, defaults(demo)).map((v) => ({ [k]: v })));
  const quick = quickly(demo, name);
  const tries = [{}, ...Object.values(demo.presets), ...others];
  for (const one of tries) if (applies(p, settle(demo, { ...one, ...quick }))) yield { ...one, ...quick };
  for (const one of others) for (const two of others) if (applies(p, settle(demo, { ...one, ...two, ...quick }))) yield { ...one, ...two, ...quick };
}

/** Everything that can be seen at a time: the frame, the words and, if asked, the pictures. */
const seen = (demo, params, t) => {
  const run = new Run(demo, params, { seed: 1 });
  run.seek(Math.min(t, run.end));
  const { params: _, ...frame } = run.frame;
  return {
    data: JSON.stringify([frame, run.pace, demo.tell(run.frame, run.params)], (k, v) => (ArrayBuffer.isView(v) ? Array.from(v) : v)),
    pictures: () => drawn(demo, run).join("\n"),
  };
};
const differ = (demo, a, b, times) => times.some((t) => {
  const [x, y] = [seen(demo, a, t), seen(demo, b, t)];
  return x.data !== y.data || x.pictures() !== y.pictures();
});

for (const demo of all) {
  const mine = Object.entries(demo.params).filter(([name]) => !SKIP.includes(name));
  const short = demo.heavy ? 0.04 : Math.min(400, Number.isFinite(new Run(demo, {}, { seed: 1 }).end) ? new Run(demo, {}, { seed: 1 }).end / 5 : demo.clock.unit === "pairs" ? 400 : 2);
  test(`${demo.name}: every control has its setting, and every setting its control`, () => {
    const names = new Set(form(new Bench(demo)).map((e) => e.dataset.param));
    assert.deepEqual([...names].sort(), Object.keys(demo.params).sort());
  });
  test(`${demo.name}: every control does something, and nothing breaks at its ends`, () => {
    for (const [name, p] of mine) {
      const about = `${demo.name}, ${name}`;
      let where = null;
      let works = false;
      let tried = 0;
      for (const place of places(demo, name)) {
        where ??= place;
        const params = settle(demo, place);
        const [a, ...rest] = ends(p, params);
        const b = p.kind === "range" ? rest.at(-1) : rest.find((v) => v !== a);
        const t = stillTime(demo, params) || short;
        works = a === b || differ(demo, { ...place, [name]: a }, { ...place, [name]: b }, [short, t]);
        if (works || ++tried > 6) break;
      }
      assert.ok(where, `${about}: with no settings does it count`);
      assert.ok(works, `${about}: it makes no difference`);

      const view = new Bench(demo, where);
      const inputs = form(view).filter((e) => e.dataset.param === name);
      view.run.advance(short / 8);
      for (const value of ends(p, view.params)) {
        if (p.kind === "several") {
          for (const input of inputs) {
            input.checked = value === input.value;
            input.fire("input");
          }
          assert.deepEqual(chosen(view.params[name]), value === "none" ? [] : [value], about);
        } else if (inputs[0].type === "range") {
          inputs[0].value = String(p.log ? (value === p.min ? 0 : 1000) : value);
          inputs[0].fire("input");
        } else if (inputs[0].tag === "select") {
          inputs[0].value = String(p.options.findIndex(([v]) => v === value));
          inputs[0].fire("change");
        } else inputs.find((e) => e.value === String(value)).fire("input");
        if (p.kind !== "several") assert.equal(view.params[name], value, about);
        view.run.advance(short / 8);
        sound(demo, view.run, `${about}=${value}`);
        assert.equal(typeof (typeof p.label === "function" ? p.label(view.params) : p.label), "string");
        assert.equal(typeof p.text(view.params[name], view.params), "string");
      }
    }
  });
}
