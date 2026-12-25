// What js_side.mjs does for chances.py: the labs' own chances, which only the site's JavaScript has.
import { Phases, prior } from "../../../demos/parts/bets.js";
import { branch, pile, stretch, weigh, within } from "../../../demos/parts/branches.js";
import { Decay, average, oscillatorJumps, purity, qubitJumps, trace } from "../../../demos/parts/decay.js";
import { Search, boards, odds, outcomes, place, score as points } from "../../../demos/parts/noughts-rules.js";
import { freshRack, score, topple } from "../../../demos/parts/pins.js";
import { BellRun, CatState, DoubleSlit, Qubit, Tunnelling, fringePhase, measure, rabiCurve, rabiFading, ramseyCurve, ramseyFading, returned, sampleRow, sequence } from "../../../demos/parts/sim.js";
import { SlitWave } from "../../../demos/parts/slit-paths.js";
import { Table, count, normal, soft, toSegment } from "../../../demos/parts/table.js";

const real = (all) => [all.map(Number), all.map(() => 0)];
const given = (list) => { let i = 0; return () => list[i++]; }; // numbers in place of random ones

export default ({ wasm, c }) => ({
  bets: ({ set, reach, n, dots, at, sure, phase }) => {
    if (wasm) return null;
    const agent = new Phases(new SlitWave({ open: "both", ...set }), reach, n);
    agent.wave.size = 1;
    for (const y of dots) agent.see(y);
    return real([...agent.on, ...agent.told, ...agent.chances(agent.bets(prior({ sure, phase })), agent.parts(Float64Array.from(at)).map((v) => Array.from(v))), agent.most]);
  },
  branches: ({ sums, n, reach, tally, y, N, born, even }) => {
    if (wasm) return null;
    const w = weigh(sums, n), one = branch(w, tally), piles = [pile(N, born), pile(N, even)];
    return real([...y.map((v) => stretch(v, reach, n)), ...w, one.born, one.even, one.hits, one.log10, ...piles.flatMap((p) => [p.from, ...p.chances]), ...piles.map((p) => within(p, N, born, 0.1))]);
  },
  pile: ({ N, p }) => (wasm ? null : real([...pile(N, p).chances])),
  fall: ({ n, kind, rates: [a, b, d, e, f], t, rho }) => {
    if (wasm) return null;
    const jumps = kind === "oscillator" ? oscillatorJumps({ one: a, warmth: b, two: d, three: e, phase: f }) : qubitJumps(n - 1, { phase: a, relax: b, warmth: d, turns: e });
    const decay = new Decay(n, jumps), wide = decay.below + decay.above + 1, all = [];
    for (let k = 0; k < n; k++) {
      const M = decay.bands(k);
      for (let i = 0; i < n - k; i++) for (let j = 0; j < n - k; j++) all.push(j - i + decay.below >= 0 && j - i + decay.below < wide ? M[i * wide + j - i + decay.below] : 0);
    }
    const later = decay.after({ n, ...c(rho) }, t);
    all.push(trace(later), purity(later), average(later, (i) => i));
    return [[...all, ...later.re], [...all.map(() => 0), ...later.im]];
  },
  noughts: ({ moves, chance, late }) => {
    if (wasm) return null;
    const all = [];
    for (const { marks, a, b } of moves) {
      const next = place({ marks, loop: null }, a, b), two = next.loop ? outcomes(next) : [];
      all.push(...(next.loop ?? [-1]), ...two.flatMap((it) => it.marks.flat()), ...boards(next.marks).flat(), ...odds(next.marks).flatMap(({ first, bits }) => [first, bits]));
      for (const it of two) { const { points: [x, o], over } = points(it.marks); all.push(x - o, over); }
    }
    if (late) all.push(new Search({ chance }).value({ marks: late, loop: null }));
    return real(all);
  },
  fades: ({ v, dt, mode, rabi, detuning, wait, window, t1, tphi, t, alpha, loss, chances, energies, y, spacing, curves: [one, two, moved] }) => {
    if (wasm) return null;
    const qubit = new Qubit(), p = { rabi, detuning, wait, window, t1, tphi }, plan = sequence(mode, p), at = plan.along(t), cat = new CatState({ alpha, loss, points: 2 }).halves();
    qubit.v = v;
    qubit.fade(dt, { t1, tphi });
    const [still, faded] = mode === "rabi" ? [rabiCurve(p, window), rabiFading(p).at(-1)[1]] : [ramseyCurve(p, detuning), ramseyFading(p, detuning)];
    return real([...qubit.v, still, faded, plan.total, at.left, at.on, cat.interference, cat.energy, returned({ probabilities: chances, energies }, dt),
      fringePhase(one, two, y, spacing), fringePhase(moved, one, y, spacing)]);
  },
  solenoid: ({ flux, rows }) => {
    if (wasm) return null;
    const [free, turned] = [0, flux].map((f) => new DoubleSlit({ flux: f }).start);
    const pairs = rows.map((q) => { const s = free.re[q] ** 2 + free.im[q] ** 2; return [(turned.re[q] * free.re[q] + turned.im[q] * free.im[q]) / s, (turned.im[q] * free.re[q] - turned.re[q] * free.im[q]) / s]; });
    return [pairs.map((z) => z[0]), pairs.map((z) => z[1])];
  },
  clicks: ({ w, u, v, y, wrong, missed, visibility, angles, draws, shots, p, x, dx, edges }) => {
    if (wasm) return null;
    const bell = new BellRun({ angles, visibility, wrong, missed }), { before, inside, beyond } = Tunnelling.prototype.shares.call({ columns: () => p, grid: { x, nx: x.length, dx }, edges });
    return real([sampleRow(w, w.reduce((s, q) => s + q, 0), y, 0.5, given([u, v])), ...bell.chances.flat(), ...bell.expected, measure(visibility, shots, given(draws)), before, inside, beyond]);
  },
  pins: ({ balls, until, at, heading, speed }) => {
    if (wasm) return null;
    const { path } = topple({ standing: [0], first: 0, at, heading, speed }, { trace: true, every: 1 });
    return real([...score(balls).frames.map((f) => f.total), ...Array.from({ length: until + 1 }, (_, k) => freshRack(balls.slice(0, k))), ...path[1].flat()]);
  },
  table: ({ q, a, b, u, v, d, wide, time, n, length, psi, lost, x, y, radius, hit, V }) => {
    if (wasm) return null;
    const table = new Table({ n: [n, n], length: [length, length], edge: 0, dt: 0.01 });
    table.psi = c(psi);
    table.lost = lost;
    table.V.set(V);
    const { kinetic, potential } = table.energy(), { chance } = table.lookAt(x, y, radius, () => hit);
    const all = [toSegment(...q, a, b), toSegment(...q, a, a), soft(d, wide), normal(given([u, v])), count(time, 0.01), kinetic, potential, chance, table.lost];
    return [[...all, ...table.psi.re], [...all.map(() => 0), ...table.psi.im]];
  },
});
