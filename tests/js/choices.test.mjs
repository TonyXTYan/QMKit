// Every choice, every end of a slider and every preset of thirteen demos: what is drawn and said has no hole in it, and a seed gives the same
// run however its time is cut up. kit.test.mjs asks less than this, and of every demo.
//
//     node tests/js/choices.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { find } from "../../demos/all.js";
import { defaults } from "../../demos/kit/define.js";
import { Run } from "../../demos/kit/run.js";
import { still, stillTime } from "../../demos/kit/still.js";

const NAMES = ["path-integral", "hong-ou-mandel", "reference-frames", "bloch-oscillations", "zeno",
  "hanbury-brown-twiss", "condensate", "stern-gerlach", "squeezing", "teleportation"];
const COMPUTERS = ["grover", "shor", "ion-gate"]; // looked at several times on the way, since they are a story and not a picture

/** The demo's own settings, then each preset, each choice and both ends of each slider. */
function looksOf(demo) {
  const looks = [{}, ...Object.values(demo.presets)];
  for (const [key, p] of Object.entries(demo.params)) {
    if (key === "backend") continue; // backends.test.mjs has that
    if (p.kind === "choice") looks.push(...p.options.map(([value]) => ({ [key]: value })));
    else looks.push({ [key]: p.min }, { [key]: p.max });
  }
  return looks;
}
/** The frames of a run that goes to `end` at once, and of one that takes 37 steps there. */
function twice(demo, end) {
  const [once, bits] = [new Run(demo, {}, { seed: 5 }), new Run(demo, {}, { seed: 5 })];
  const to = Math.min(end, once.end);
  once.seek(to);
  for (let i = 1; i <= 37; i++) bits.seek((to * i) / 37);
  return [once, bits];
}
function whole(demo, run, about) {
  const told = demo.tell(run.frame, run.params);
  const said = [told.story, told.key, ...told.figure, ...told.rows.flat()].filter((v) => v !== null && v !== undefined);
  for (const words of said) assert.ok(typeof words === "string" && !/NaN|undefined|Infinity|null/.test(words), `${about}: ${words}`);
  assert.deepEqual(structuredClone(run.frame), run.frame, "a frame is plain data, so it can come from a worker");
}
function drawn(demo, options = {}) {
  for (const theme of ["dark", "light"]) {
    for (const [width, height] of [[1200, 560], [440, 260], [390, 500]]) {
      for (const picture of Object.keys(demo.pictures)) {
        const svg = still(demo, { ...options, theme, width, height, picture });
        assert.ok(svg.length > 700 && !/NaN|undefined|Infinity/.test(svg.replace(/base64,[^"]*/g, "")), `${picture} at ${width} × ${height}`);
        if (svg.includes("rotate")) continue; // its words stand where the turn puts them
        for (const [, x, y] of svg.matchAll(/<text x="([-\d.]+)" y="([-\d.]+)"/g)) assert.ok(+x >= -1 && +x <= width + 1 && +y >= 0 && +y <= height + 6, `words at ${x}, ${y}`);
      }
    }
  }
}

for (const name of NAMES) {
  const demo = find(name);
  /** A time by which there is something to see, and no more work than that. */
  const soon = (params) => Math.min(stillTime(demo, params), demo.heavy ? 0.6 : 400);
  test(`${name}: the same seed gives the same run, however its time is cut up`, () => {
    const [once, bits] = twice(demo, demo.heavy ? 1.1 : Math.min(stillTime(demo, defaults(demo)), 3000));
    assert.deepEqual(once.frame, bits.frame);
    assert.notEqual(JSON.stringify(once.readings), "{}");
  });
  test(`${name}: every choice and preset draws, says something and leaves no hole`, () => {
    for (const params of looksOf(demo)) {
      const run = new Run(demo, params, { seed: 2 });
      run.seek(soon(run.params));
      whole(demo, run, JSON.stringify(params));
      for (const v of Object.values(run.readings)) assert.ok(v === null || v === undefined || Number.isFinite(v) || Array.isArray(v), JSON.stringify(run.readings));
    }
    drawn(demo, { time: soon(defaults(demo)) });
  });
}

for (const name of COMPUTERS) {
  const demo = find(name);
  test(`${name}: the same seed gives the same run, however its time is cut up`, () => {
    const round = (v) => JSON.stringify(v, (_, x) => (typeof x === "number" ? +x.toFixed(9) + 0 : x));
    const [once, bits] = twice(demo, name === "shor" ? 7.4 : 20.3);
    assert.equal(round(once.frame), round(bits.frame));
  });
  test(`${name}: every choice and preset draws, says something and leaves no hole`, () => {
    const looks = looksOf(demo);
    for (const params of looks) {
      const run = new Run(demo, params, { seed: 2 });
      for (const share of [0, 0.3, 0.5, 0.75, 0.83, 1, 3.95]) {
        run.seek(share * (name === "shor" ? 1 : stillTime(demo, run.params)));
        whole(demo, run, JSON.stringify(params));
      }
    }
    for (const params of looks.slice(0, 4)) drawn(demo, { params });
  });
}
