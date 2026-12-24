// One long stirred run of the demo "A quantum fluid under control", for the tables in docs/quantum-fluid.md: who feeds the motion at large scales,
// averaged over the last 80 ms, in nK a second for each atom.
//
//     node tests/reference/stirring.mjs 74 1       the side of the box in µm, 74 or 150, and a seed. Under a minute, or some minutes for 150

import { find } from "../../demos/all.js";
import { settle } from "../../demos/kit/define.js";
import { randomFrom } from "../../demos/kit/run.js";
import { Stirred } from "../../demos/quantum-fluid.js";

const [box = 74, seed = 1] = process.argv.slice(2).map(Number);
const wide = box > 100;
const [from, to] = wide ? [120, 200] : [100, 180];
const demo = find("quantum-fluid");
const run = new Stirred(settle(demo, { ...demo.presets["Stirred for ever"], box, paddles: wide ? 8 : 4 }), { random: randomFrom(seed) });
run.advance(from);
const rate = (run.kelvin / run.unit.time) * 1000;
const start = run.fluid.flux(run.scales).map((it) => it.held);
const all = [];
while (run.t < to) {
  run.advance(20 * run.step);
  all.push(run.fluid.flux(run.scales));
}
const row = (name, values) => console.log(name.padEnd(10) + values.map((v) => v.toFixed(2).padStart(8)).join(""));
row("µm", run.scales.map((K) => ((2 * Math.PI) / K) * run.unit.length));
for (const name of ["up", "beams", "pressure", "loop"]) row(name, run.scales.map((_, i) => (rate * all.reduce((s, it) => s + it[i][name], 0)) / all.length));
row("growth", all.at(-1).map((it, i) => ((it.held - start[i]) * run.kelvin * 1000) / (run.t - from)));
