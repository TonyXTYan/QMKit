// What js_side.mjs does for gauge.py.
import { anomalies, beta, crossing, representation, run } from "../../../js/gauge.js";

const real = (all) => [all.map(Number), all.map(() => 0)];
const standard = ({ gen, higgs, extra = 0, mass = 0 }) => ({
  group: { colour: "SU(3)", weak: "SU(2)", Y: "U(1)" },
  fermions: {
    q: { colour: "3", weak: "2", Y: "1/6", copies: gen }, u: { colour: "3bar", Y: "-2/3", copies: gen }, d: { colour: "3bar", Y: "1/3", copies: gen },
    l: { weak: "2", Y: "-1/2", copies: gen }, e: { Y: 1, copies: gen }, o: { colour: "8", copies: extra, mass: Math.exp(mass) },
  },
  scalars: { H: { weak: "2", Y: "1/2", copies: higgs } },
});
const NAMES = ["colour", "weak", "Y"];
const start = (set) => run(standard(set), { at: 1, alpha: Object.fromEntries(NAMES.map((k, i) => [k, 1 / set.a[i]])) });
const list = (b) => [b.simple.colour, b.simple.weak, b.abelian.Y.Y];
const at = (r, l) => { const v = r.inverse(Math.exp(l)); return NAMES.map((k) => v[k]); };

export default () => ({
  representation: ({ group, labels }) => { const r = representation(group, labels); return real([r.dim, r.index, r.cubic]); },
  moments: ({ fields, x, y }) => { // tr X and tr X³ again, from the sums of the conditions alone
    const { conditions } = anomalies({ group: { a: "SU(3)", b: "SU(2)", c: "SU(3)", y: "U(1)", z: "U(1)" }, fermions: Object.fromEntries(fields.map((f, i) => [`f${i}`, { a: f.a, b: [f.b - 1], c: f.c, y: f.q[0], z: f.q[1], copies: f.copies }])) });
    const entries = { a: [x[0], x[1], -x[0] - x[1]], b: [x[2], -x[2]], c: [x[3], x[4], -x[3] - x[4]] };
    const power = (k, n) => entries[k].reduce((s, v) => s + v ** n, 0);
    const u = { y: y[0], z: y[1] };
    let [one, three] = [0, 0];
    for (const { kind, factors, sum } of conditions) {
      const v = Number(sum);
      if (kind === "cubic") three += v * power(factors[0], 3);
      if (kind === "mixed") three += 3 * v * 2 * power(factors[0], 2) * u[factors[1]];
      if (kind === "charges") three += [0, 1, 3, 6][new Set(factors).size] * v * factors.reduce((s, k) => s * u[k], 1);
      if (kind === "gravity") one += v * u[factors[0]];
    }
    return real([one, three]);
  },
  running: (set) => { const r = start(set); return real([...list(beta(r.theory, { above: 0 })), ...list(beta(r.theory)), ...at(r, -3), ...at(r, set.l)]); },
  poles: (set) => { const { poles } = start(set); return real(NAMES.map((k) => poles.find((p) => p.factor === k).log10 * Math.LN10)); },
  leaking: ({ q, h, c }) => {
    const fermions = Object.fromEntries(q.flatMap(([y, z], i) => [[`l${i}`, { Y: y, Z: z }], [`r${i}`, { Y: -y, Z: -z }]]));
    const r = run({ group: { Y: "U(1)", Z: "U(1)" }, fermions }, { at: 1, alpha: { Y: 1 / h[0], Z: 1 / h[1] } }, { mixing: { "Y,Z": c } });
    const v = r.inverse(Math.exp(2.5));
    return real([r.poles[0].log10 * Math.LN10, v.Y, v["Y,Z"], v.Z]);
  },
  meeting: (set) => {
    const it = set.none ? null : crossing(start(set), "Y", "weak", { scales: { Y: "3/5" }, low: 1e-300, high: 1e300 });
    return real(it ? [it.log10 * Math.LN10, it.inverse] : [0, set.a[1]]);
  },
});
