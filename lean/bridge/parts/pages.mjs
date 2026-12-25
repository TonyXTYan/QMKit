// What js_side.mjs does for pages.py: what the labs work out themselves, which only the site's JavaScript has.
import { Rest, energyOf } from "../../../demos/calm-condensate.js";
import { jitter } from "../../../demos/catch.js";
import { concurrence, pullAll, pullAlone, room, trace, unread, weigh } from "../../../demos/density-matrix.js";
import { momentsOf } from "../../../demos/feedback-cooling.js";
import { binomial, bins, walk } from "../../../demos/galton.js";
import { Turned } from "../../../demos/grover.js";
import { fermions } from "../../../demos/hanbury-brown-twiss.js";
import { chances as clicks } from "../../../demos/hong-ou-mandel.js";
import { averaged, chsh } from "../../../demos/interferometer.js";
import { AtomAndLight, revival } from "../../../demos/jaynes-cummings.js";
import { added, after, bitsOf, leaked, meanOf, taken, varianceOf, worth } from "../../../demos/number-states.js";
import { carry } from "../../../demos/reference-frames.js";
import { inStep } from "../../../demos/scars.js";
import { Sculpture } from "../../../demos/sculptor.js";
import { bestTwist, measuring, results } from "../../../demos/squeezing.js";
import { chances as beams } from "../../../demos/stern-gerlach.js";
import { fringes, imprint } from "../../../demos/superposed-bragg.js";
import { arrives } from "../../../demos/teleportation.js";
import { atomicUnits } from "../../../demos/parts/sim.js";
import { patchy, staying } from "../../../demos/zeno.js";

const units = atomicUnits();
const real = (all) => [all.map(Number), all.map(() => 0)];
const given = (list) => { let i = 0; return () => list[i++]; }; // numbers in place of random ones

const labs = ({ qm, c }) => ({
  patchy: ({ looks, miss, i, x }) => { const it = patchy(staying({ kind: "driven" }), looks, miss); return real([it.end, it.at(i, x)]); },
  magnets: (params) => { const it = beams(params); return real([...it.beams, it.through]); },
  galton: ({ rough, ...set }) => {
    const last = walk({ ...set, rough: (row) => rough[row] }).at(-1), p = [...last.p], rest = [...bins(last), ...binomial(set.rows)];
    return [[...p, ...last.a.map(([x]) => x), ...rest], [...p.map(() => 0), ...last.a.map(([, y]) => y), ...rest.map(() => 0)]];
  },
  photons: ({ p: list, stay, ...comb }) => {
    const p = Float64Array.from(list);
    return real([...added(p), ...taken(p), ...after(p, comb, true), ...after(p, comb, false), ...leaked(p, stay), worth(p, comb), meanOf(p), varianceOf(p), bitsOf(p)]);
  },
  fermions: ({ side, modes, draws }) => real(fermions({ list: modes.map(([i, j]) => [i, j, 1]), unit: (2 * Math.PI) / side, side }, given(draws)).flat()),
  results: ({ n, a, psi }) => real([...results(c(psi), n, a)]),
  measuring: ({ n, u, share }) => { let first = true; return real([...measuring(n, () => (first ? ((first = false), share) : 0.25)).state(u).re]); }, // a cosine of 0 for all noise
  fringes: ({ a, b, weights, ul, lu, near }) => {
    const [one, two] = [a, b].map((list) => list.map(([re, im]) => Object.fromEntries(["ll", "ul", "uu", "lu"].map((name, i) => [name, [re[i], im[i]]]))));
    return real([fringes(one, two, weights), imprint({ ul: ul.flat(), lu: lu.flat() }, near)]);
  },
  energies: ({ psi, g, blur, push }) => { const rest = new Rest({ push, blur }), it = energyOf(c(psi), rest.grid, g); return real([it.kinetic, it.meeting, it.trap, rest.kick]); },
  breath: (set) => real([new Rest(set).breath]),
  grover: ({ items, marked, phi, steps }) => {
    const it = new Turned(qm.grover.search({ items, marked }), phi), [re, im] = [[], []];
    for (let k = 0; k < steps; k++) {
      const now = it.amplitudes(k);
      re.push(now.marked.re, now.rest.re, it.success(k));
      im.push(now.marked.im, now.rest.im, 0);
    }
    return [re, im];
  },
  swings: ({ t, at, ...set }) => {
    const it = new AtomAndLight({ ...set, quanta: 0, warmth: 0, squeeze: 0, phase: 0, leak: 0, decay: 0, span: 1, detail: 9 }), { re, im } = it.at(t), { n, size } = it, light = [], across = [];
    for (let i = 0; i < n; i++) light.push(re[i * (size + 1)] + re[(n + i) * (size + 1)]);
    for (let i = 0; i < n; i++) for (let j = 0; j < n; j++) across.push(Math.hypot(re[(n + i) * size + j], im[(n + i) * size + j]));
    return real([...at.map((i) => it.curve[i]), revival({ ...set, phase: 0 }), ...light, ...across]);
  },
  twist: ({ n }) => real([bestTwist(n)]),
  lines: ({ delays }) => real(["square", "decay"].flatMap((line) => delays.map((d) => clicks({ kind: "bosons", line, purity: 100, angle: 0, reflectivity: 50 }, d)[0]))),
  moments: ({ n, rho }) => { const it = momentsOf({ n, ...c(rho) }); return real([it.x, it.p, it.xx, it.pp, it.xp, it.pure, it.like]); },
  frames: ({ v, s, quality, slip, depth, size }) => real([...carry(v, s), ...carry(v, 1), arrives(quality, slip), jitter(depth, size)]),
  inStep: ({ orbits, counts }) => real(orbits.flatMap((orbit) => ["even", "odd"].flatMap((kind) => counts.map((n) => inStep(orbit, [kind, kind], n))))),
  cloud: ({ mix, t }) => { return real(new Sculpture({ ...mix, detail: 4 }).mean(t * units.time)); },
  pulled: ({ n, i, j, z, p, rho: list }) => {
    const rho = { n, ...c(list) }, { at, r } = room(rho, i, j), one = pullAlone(rho, i, j, z.flat()), two = weigh(rho, i, p), three = unread(rho, (a, b) => a >> 1 === b >> 1);
    return [[...one.re, at[0], r, ...two.re, ...three.re], [...one.im, at[1], 0, ...two.im, ...three.im]];
  },
  pulledAll: ({ n, i, j, z, rho }) => { const { re, im } = pullAll({ n, ...c(rho) }, i, j, z.flat(), { rounds: 20000 }); return [[...re], [...im]]; },
  entangled: ({ n, rho }) => { const it = { n, ...c(rho) }; return real([concurrence(it), trace(it)]); },
  loop: ({ A, B, d, noise, at, E, fringe }) => {
    const both = averaged((f) => [A + B * Math.cos(f + d), A + B * Math.cos(2 * f + d)], noise), found = at.map(both);
    return real([...found.map(([v]) => v), ...found.map(([, v]) => v), chsh(...E), chsh(...fringe)]);
  },
});
export default ({ qm, wasm, c }) => Object.fromEntries(Object.entries(labs({ qm, c })).map(([name, run]) => [name, (args) => (wasm ? null : run(args))]));
