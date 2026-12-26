// What js_side.mjs does for fermi.py.
import { above, bosons, fermions, means } from "../../../demos/parts/fillings.js";
import { climb, mixes, spinsMix, withBosons } from "../../../demos/parts/mixture.js";

const real = (all) => [all, all.map(() => 0)];
export default ({ qm, wasm }) => ({
  integral: ({ u }) => real([2, 3, 4].flatMap((s) => [...qm.fermi.integral(s, u)])),
  fermi: ({ set, t, flight, E, x, y, area }) => {
    const gas = qm.fermi.trap(set), [a, b] = gas.edge(flight);
    return real([gas.chemical(t) / gas.EF, gas.energy(t) / gas.EF, a / b, ...E.map((e) => gas.occupation(e, t)), ...[...gas.column(x, y, { t, flight })].map((v) => v * area)]);
  },
  fillings: ({ luck, q }) => {
    if (wasm) return null;
    const quanta = above(luck, q), mean = means(luck.length, q, 24);
    return real([...bosons(quanta), ...fermions(quanta), ...mean.bosons.subarray(0, 8), ...mean.fermions.subarray(0, 8)]);
  },
  mixture: ({ b, c, q }) => (wasm ? null : real([climb(q, mixes(b, c)), mixes(b, c), spinsMix(c)])),
  // The state that the lab picks costs as much as the one that Lean's formulas give.
  place: ({ b, c, f, s }) => {
    if (wasm) return null;
    const [k, n] = withBosons(f, s, b, c);
    return real([(3 / 5) * k ** 5 + (b * n * n) / 2 + c * k ** 3 * n - f * k ** 3 - s * n]);
  },
});
