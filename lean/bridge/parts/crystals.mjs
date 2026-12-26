// What js_side.mjs does for crystals.py.
import { bellOf, bothPass } from "../../../demos/parts/spdc.js";
import { cut, double, fallBy, index, matchPeriod, matching, schmidt, turn } from "../../../js/crystals.js";

const real = (all) => [all, all.map(() => 0)];

export default () => ({
  oneAxis: ({ l, angle, side }) => {
    const it = cut({ crystal: "bbo", type: "I", angle });
    const w = turn(l);
    return real([index("bbo", "o", l), index("bbo", "e", l), it.wave("e", w)(...side), it.k("e", w), it.wave("o", w)(...side), fallBy(it.fall("e", w), ...side)]);
  },
  three: ({ l, side }) => {
    const it = cut({ crystal: "ktp", type: "0" });
    const w = turn(l);
    return real([it.wave("z", w)(...side), it.wave("y", w)(...side), it.k("z", w), it.k("y", w), fallBy(it.fall("z", w), ...side), fallBy(it.fall("y", w), ...side)]);
  },
  slices: ({ x }) => real([...x.map((v) => matching(v)), ...x.map((v) => matching(v, "gauss"))]),
  pure: ({ n, f }) => {
    const { purity, weights } = schmidt({ n, f });
    return real([purity, weights.reduce((s, v) => s + v * v, 0)]);
  },
  polarisers: ({ a, b, V }) => real([...a.map((v, i) => bothPass(v, b[i], V[i])), ...V.map(bellOf)]),
  doubling: ({ g }) => {
    const pump = 0.775;
    const it = cut({ crystal: "mgln", type: "0", period: matchPeriod({ crystal: "mgln", type: "0" }, { pump }) });
    const of = (intensity) => double(it, { fundamental: 2 * pump, length: 1e4, intensity });
    const unit = 1 / of(1); // so weak that the share goes as the intensity
    return real(g.map((v) => of(unit * v * v)));
  },
});
