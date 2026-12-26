// What js_side.mjs does for cosmos.py.
import { massiveEnd, reaches, sizeOf, weakness } from "../../../demos/parts/universe-dark.js";
import { EQUAL, age, grown, kind, rate, swinging } from "../../../demos/parts/clumping.js";
import { add, judge, universe } from "../../../demos/parts/universe.js";

const real = (all) => [all, all.map(() => 0)];
const { log10 } = Math;

export default ({ wasm }) => ({
  extra: ({ n, logs }) => (wasm ? null : real([log10(sizeOf(n)), ...logs.map((l) => -log10(weakness("extra", l, n))), reaches("extra", 1, n)])),
  line: ({ logs }) => (wasm ? null : real([...logs.map((l) => -log10(weakness("einstein", l))), weakness("scalar", logs[0]) / weakness("einstein", logs[0]), massiveEnd() * 1e15])),
  grades: ({ n, sixths }) => {
    if (wasm) return null;
    return real(sixths.map((y) => {
      const { universe: u, id } = add(universe("ours"), { weak: String(n), Y: `${y}/6` });
      return ["no", "hardly", "could"].indexOf(judge(u).fields.find((f) => f.id === id).dark.grade);
    }));
  },
  ages: ({ a }) => (wasm ? null : real([rate(kind(true), a), age(kind(true), a)].map(log10))),
  ripples: ({ end }) => {
    if (wasm) return null;
    const { dark, gas } = grown(kind(true), { from: EQUAL, to: end, dark: [2.5, 1.5] });
    return real([...dark, ...gas]);
  },
  sound: ({ k }) => {
    if (wasm) return null;
    const { ripple, growth } = swinging(k);
    return real([growth / ripple]);
  },
});
