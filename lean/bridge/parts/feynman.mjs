// What js_side.mjs does for feynman.py: the Standard Model lab.
import { pathToFileURL } from "node:url";

const at = (name) => import(new URL(`../demos/parts/${name}.js`, pathToFileURL(process.argv[2])).href);
export default async ({ wasm }) => {
  if (wasm) return Object.fromEntries(["mixing", "strengths", "amplitudes", "square", "points", "loops", "rates"].map((name) => [name, () => null]));
  const [lab, sm, rates] = [await at("feynman"), await at("standard-model"), await at("rates")];
  const real = (list) => [Array.from(list), Array.from(list, () => 0)];
  const strengths = (gs) => ({ ...sm.strengths("weak"), gs }); // no widths and no running charge
  return {
    mixing: () => [0, 1].map((i) => Object.values(sm.CKM).map((v) => v[i])),
    strengths: () => { const k = sm.strengths("weak"); return real([k.v / 100, k.g, k.gz, k.cos, k.s2, k.e]); },
    amplitudes: ({ ins, outs, momenta, gs }) => { // ℳ for every choice of helicities, all diagrams together
      const { terms } = lab.amplitudes(lab.reactionOf(ins, outs), momenta, strengths(gs));
      const sum = (t, from) => t.reduce((s, v, i) => (i % 2 === from ? s + v : s), 0);
      return [terms.map((t) => sum(t, 0)), terms.map((t) => sum(t, 1))];
    },
    square: ({ ins, outs, momenta, gs, only }) => real([lab.total(lab.squared(lab.reactionOf(ins, outs), momenta, strengths(gs), { only }))]),
    points: ({ n }) => { const { x, w } = lab.gauss(n); const order = Array.from(x, (_, i) => i).sort((a, b) => x[a] - x[b]); return real([...order.map((i) => x[i]), ...order.map((i) => w[i])]); },
    loops: ({ q2, m, tau }) => real([...q2.map((q) => rates.loop(q, m)), ...tau.flatMap((t) => [rates.half(t)[0], rates.one(t)[0]])]),
    rates: ({ into, gs }) => {
      const width = (ins, outs) => lab.total(lab.width(lab.reactionOf(ins, outs), strengths(gs)));
      return real([rates.toFermions("l"), ...into.map(([ins, outs]) => width(ins, outs))]);
    },
  };
};
