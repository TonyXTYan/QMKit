// What js_side.mjs does for rooms.py.
import { readFileSync } from "node:fs";
import * as atoms from "../../../demos/parts/atoms.js";
import * as billiard from "../../../demos/parts/billiard.js";
import * as gravity from "../../../demos/parts/gravity.js";
import * as helium from "../../../demos/parts/helium.js";
import * as shapes from "../../../demos/parts/shapes.js";

/** A module with some of what it keeps to itself given out as well, and with changes made to its text. */
function open(path, names, change = (text) => text) {
  const url = new URL(path, import.meta.url);
  const text = change(readFileSync(url, "utf8")).replace(/from "(\.[^"]+)"/g, (_, other) => `from "${new URL(other, url)}"`);
  return import(`data:text/javascript;base64,${Buffer.from(`${text}\nexport { ${names} };`).toString("base64")}`);
}
const own = await open("../../../js/qmkit.js", "Ring, factorise");
const { near } = await open("../../../demos/parts/billiard.js", "near");
const { hold } = await open("../../../demos/parts/shapes.js", "MOST", (text) => text.replace("const MOST = 300", "const MOST = 23")); // a coarser grid, for the time that it takes
const ladder = await open("../../../demos/parts/ladder.js", "place", (text) => text.replace(/#(column|matrices|pulses)/g, "_$1"));

/** The lab's ladder with made up pulses: `U[f][i]` are lists over the velocities. */
class Made extends ladder.Ladder {
  constructor(set, U, pair) {
    super(set);
    this._column = (kind, s) => new Map(U.map((row, f) => [f + ladder.RUNGS.low - pair, row[s + pair - ladder.RUNGS.low]]).map(([u, z]) => [u, { re: z[0], im: z[1] }]));
  }
}
const cloudOf = (c) => ({ re: c.map((z) => Float64Array.from(z[0])), im: c.map((z) => Float64Array.from(z[1])) });
const real = (all) => [Array.from(all), Array.from(all, () => 0)];
const complex = (all) => [all.map(([x]) => x), all.map(([, y]) => y)];

const calls = {
  ring: ({ d, t, b }) => { const it = new own.Ring(Float64Array.from(d), t); return real([+it.ok, ...it.pivot, ...it.solve(b)]); },
  ringBad: ({ d, t }) => real([+!new own.Ring(Float64Array.from(d), t).ok]),
  cholesky: ({ b, shift, ...piece }) => { const all = own.factorise(piece, shift)(Float64Array.from(b.flat())); return real(b[0].flatMap((_, c) => b.map((_, p) => all[4 * p + c]))); },
  mix: ({ set }) => { const it = new ladder.Ladder(set); return real([it.half * it.dq, it.sigma, it.rate, ...it.weight, ...it.mix.flatMap((row) => Array.from(row))]); },
  hit: ({ set, U, pair, t, phase, cloud, turns }) => {
    const it = new Made(set, U, pair), c = cloudOf(cloud), out = it.hit(c, { kind: "mirror", pair, t }, phase), f = it.fringe(c, { kind: "mirror", pair, t });
    return complex([...out.re.flatMap((re, i) => Array.from(re, (x, j) => [x, out.im[i][j]])), ...it.shares(out).map((v) => [v, 0]), ...turns.flatMap((v) => f(v).map((x) => [x, 0]))]);
  },
  look: ({ set, cloud, t, scale, all }) => {
    const it = new ladder.Ladder(set), out = new Float64Array(3 * it.points * (all ? it.fine : 1));
    it.look(cloudOf(cloud), t, out, 0, scale, { all });
    return complex(Array.from({ length: out.length / 3 }, (_, l) => [out[3 * l + 1], out[3 * l + 2]]));
  },
  ways: ({ set, rungs, other, times, at, t }) => {
    const it = new ladder.Ladder(set), pulses = times.map((v) => ({ t: v }));
    return real([it.recoil, it.k, ...t.map((s) => it.where({ rungs }, pulses, at, s)), it.fall({ rungs }, { rungs: other }, pulses)]);
  },
  halves: ({ a, d, c }) => complex(ladder.halves(a, d, c).flatMap(([y, u, v]) => [[y, 0], u, v])),
  atom: ({ z, l, n, cloud }) => {
    const V = atoms.field(z, cloud, true), E = atoms.level(V, { n, l }, z), again = atoms.level(V, { n, l }, z, E * 1.01);
    return real([...V, E, again, ...atoms.wave(V, { l }, E)]);
  },
  settle: ({ z, config, exchange, cloud }) => {
    const it = atoms.settleField(z, config, { exchange, cloud: Float64Array.from(cloud) });
    return real([...Object.keys(config).map((key) => it.energies[key]), ...it.cloud]);
  },
  depth: ({ layers, at }) => real(at.flatMap(([x, y]) => [shapes.depth(layers[0].points, x, y), shapes.within(layers, x, y)])),
  thin: ({ points, apart }) => complex(shapes.thin(points, apart)),
  hold: ({ points }) => { const { grid: g } = hold([{ how: "add", points }], null, 2); return real([g.nx, g.ny, g.x[0], g.x[g.nx - 1], g.y[0], g.y[g.ny - 1]]); },
  weyl: ({ E, area, edge }) => real(E.map((e) => shapes.weyl(e, { area, edge }))),
  squeeze: ({ nx, ny, dx, dA, region, states, energies, by }) => {
    const box = { grid: { nx, ny, dx, dy: 1, dA, size: nx * ny, x: Array.from({ length: nx }, (_, i) => i * dx), y: [] }, region, all: { states, energies }, energies, walls: [], area: 1 };
    const first = shapes.squeeze(box, by), again = shapes.squeeze(box, by, shapes.squeeze(box, 1.1 * by));
    return real([...first.energies, ...again.energies]);
  },
  turned: ({ A }) => { const { values, vectors } = shapes.turned(A); return real([...values, ...vectors.flatMap((u) => Array.from(u))]); },
  gauss: ({ n }) => real(billiard.gauss(n).flat()),
  near: ({ of, k, half, reach, wall }) => real(near(() => wall, reach, of, k, half).map((it) => it.k).sort((a, b) => a - b)),
  witness: ({ phases, phase, keep, a, b, side }) => {
    const rho = gravity.pairOf(phases, keep), clean = gravity.pairOf([1, -1, -1, 1].map((s) => (s * phase) / 4), keep), own_ = gravity.apart(phases), amp = gravity.amplitude(phase, a, b);
    const w = gravity.witness(gravity.WITNESS.map((name) => gravity.mean(clean, name)), side), names = [..."IXYZ"].flatMap((p) => [..."IXYZ"].map((q) => p + q));
    return real([...names.map((name) => gravity.mean(rho, name)), w, w, gravity.both(phase, keep, a, b), amp[0] ** 2 + amp[1] ** 2, ...phases.map((v, k) => v - own_[k]), gravity.bell(rho)]);
  },
  most: ({ rate, lost }) => { const it = gravity.most(rate, lost); return real([it.time, it.value]); },
  formulas: ({ gas, angle, laser }) => { const { k, recoil, rate } = helium.lattice("he4", { angle, laser }); return real([gravity.hits(gas), k, recoil, rate, ...Object.values(helium.spins).flat()]); },
};
// The labs' own code is not in the WebAssembly build.
export default ({ wasm }) => (wasm ? Object.fromEntries(Object.keys(calls).map((name) => [name, () => null])) : calls);
