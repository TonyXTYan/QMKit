// What js_side.mjs does for beside.py: the three modules beside the library, and the labs on them. None of it is the library's, so the Rust track has nothing to give.
import { freeFlight } from "../../../js/free-flight.js";
import { Pump, berryIndex, hamiltonian, idealIndex, minimumGap } from "../../../js/rice-mele.js";
import { stirap } from "../../../js/stirap.js";
import { FlightRun } from "../../../demos/fourier-flight.js";
import { Courier, evaluate as delivered } from "../../../demos/stirap-courier.js";
import { Conveyor, evaluate as carried } from "../../../demos/topological-conveyor.js";

const real = (all) => [all, all.map(() => 0)];
const joined = (waves, rest = []) => [[...waves.flatMap((p) => Array.from(p.re)), ...rest], [...waves.flatMap((p) => Array.from(p.im)), ...rest.map(() => 0)]];

export default ({ qm, wasm, c }) => ({
  fly: ({ n, length, center, m, hbar, t, psi }) => {
    if (wasm) return null;
    const grid = qm.Grid2D.periodic({ n, length, center }), flight = freeFlight.twoD({ grid, psi: c(psi), m, hbar });
    return joined([freeFlight.toK2d(grid, c(psi)), freeFlight.fromK2d(grid, c(psi)), flight.at(t), flight.at(-t)]);
  },
  detect: ({ n, length, center, m, hbar, t, psi }) => {
    if (wasm) return null;
    const d = freeFlight.twoD({ grid: qm.Grid2D.periodic({ n, length, center }), psi: c(psi), m, hbar }).detector(t);
    return joined([d.wave, d.phi], [...d.densityK, ...d.x, ...d.y, d.dx, d.dy]);
  },
  lab: ({ scene, n, times, at, radius, angle }) => {
    if (wasm) return null;
    const run = new FlightRun({ scene, detail: n, span: 100 });
    const scores = times.map((t) => { run.seek(t); return run.frame().score; });
    run.paint("position", "phase", at, at, radius, angle);
    return [[...scores, ...run.initial.re], [...scores.map(() => 0), ...run.initial.im]];
  },
  pump: ({ p, by, k, theta }) => {
    if (wasm) return null;
    const { d, velocity } = hamiltonian(k, theta, p), pump = new Pump(p), f = pump.advance(by);
    return real([...d, ...velocity, minimumGap(p), idealIndex(p), ...pump.spins.flat(), f.q, f.t, f.excitation, f.subA, f.current]);
  },
  mesh: ({ p, mesh }) => (wasm ? null : real([1, berryIndex(p, mesh)])),
  conveyor: ({ goals, set }) => {
    if (wasm) return null;
    const run = new Conveyor(set);
    for (const t of goals) { run.seek(t); run.frame(); }
    const f = run.frame();
    return real([f.q, f.subA]);
  },
  stirap: ({ P, S, set }) => {
    if (wasm) return null;
    const r = stirap.evolve(set);
    return real([...stirap.darkState({ pump: P, stokes: S }), ...r.points.flatMap(({ re, im }) => [re[0], im[0], re[1], im[1], re[2], im[2]]), ...r.points.map((q) => q.exposure), r.lost, 1 + r.normError]);
  },
  place: ({ t, set }) => {
    if (wasm) return null;
    const run = new Courier({ ...set, steps: undefined, mission: 0 });
    run.result = stirap.evolve(set); // the same run with a sample at every step
    run.seek(t);
    return real([run.frame().now.target]);
  },
  scores: ({ mission, F, m, T, A, q, left, time }) => (wasm ? null : real([delivered({ mission, duration: T, amplitude: A }, { fidelity: F, maximumIntermediate: m }).score,
    carried({ mission, duration: time }, { q, excitation: left }).score])),
});
