// What js_side.mjs does for noise.py.
import { Globe } from "../../../demos/kit/globe.js";
import { seen, thickness } from "../../../demos/parts/ball-image.js";
import { AXES, Single, imageOf, moved, shakeOf } from "../../../demos/parts/qubit-noise.js";

const real = (all) => [all, all.map(() => 0)];

export default ({ wasm }) => ({
  balls: ({ r, a, b, d, w, t }) => (wasm ? null
    : real([...AXES.map((axis) => ({ dephase: a, axis })), { depolarise: b }, { damp: d, warm: w }, { damp: d }].flatMap((noise) => moved(imageOf(noise, t), r)))),
  shakes: ({ a }) => (wasm ? null : real(a.map(shakeOf))),
  // The first step of a run, for qubits that start at places of their own.
  singles: ({ start, luck, dt, ...noise }) => {
    if (wasm) return null;
    const it = new Single(Float32Array.from(luck), noise, [0, 0, 0], 240 * dt, start.length);
    it.rows = [Float32Array.from(start.flat())];
    return real([...it.at(dt)]);
  },
  // On a ball so large that the least thickness of the drawing, 1.3 points, is nothing.
  cloud: ({ yaw, pitch, m, b, x, y, K }) => {
    if (wasm) return null;
    const [globe, u] = [new Globe({ yaw, pitch }, [0, 0], 1e6), [0, 0, 0]];
    const { at, middle } = seen(globe, { m, b });
    const s = x.map((v, i) => middle(at[0] + 1e6 * v, at[1] - 1e6 * y[i], u));
    return real([...s, ...s.map((v) => thickness(v, K)), ...Array.from({ length: 13 }, (_, i) => thickness(0.1 * i, K))]);
  },
});
