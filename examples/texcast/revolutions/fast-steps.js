// The steps of evolve2d.splitStep with its passes in Rust, as WebAssembly with SIMD: rust/qmkit-rows, by js/fluid-rust.js. The same wave to about 1 part in 10¹², in half the time.
// For a square of points with a mask, no field A and no push of the particles on each other, which is what two slits need.

import { Waves } from "../../../js/fluid.js";

export class FastSteps {
  /** `rows` is what rowsFrom() gave. The rest is what splitStep takes, with ħ = m = 1. */
  constructor({ grid, V, dt, mask }, rows) {
    const { nx: n, size } = grid;
    if (grid.ny !== n) throw new RangeError("the passes in Rust need as many points along both axes");
    this.n = n;
    this.rows = rows(n);
    const field = () => ({ re: this.rows.room(size), im: this.rows.room(size) });
    const table = () => ({ c: this.rows.room(size), s: this.rows.room(size) });
    this.psi = field();
    const [half, last, full, wave] = (this.tables = [table(), table(), table(), table()]);
    for (let q = 0; q < size; q++) {
      const [c, s] = [Math.cos(-0.5 * V[q] * dt), Math.sin(-0.5 * V[q] * dt)];
      [half.c[q], half.s[q]] = [c, s];
      [last.c[q], last.s[q]] = [mask[q] * c, mask[q] * s];
      [full.c[q], full.s[q]] = [mask[q] * (c * c - s * s), mask[q] * 2 * c * s];
    }
    const { kx, ky } = new Waves(n, 2 * Math.PI); // whole numbers, in the order in which the passes leave them
    for (let q = 0; q < size; q++) {
      const turn = -0.5 * dt * ((kx[q] * grid.gx.dk) ** 2 + (ky[q] * grid.gy.dk) ** 2);
      [wave.c[q], wave.s[q]] = [Math.cos(turn) / size, Math.sin(turn) / size];
    }
    // The points where the mask takes something, and how much of it
    this.edge = Uint32Array.from({ length: size }, (_, q) => q).filter((q) => mask[q] < 1);
    this.loss = Float64Array.from(this.edge, (q) => 1 - mask[q] ** 2);
  }
  step({ re, im }, steps = 1, absorbed = null) {
    const { n, rows, psi, edge, loss, tables: [half, last, full, wave] } = this;
    if (re !== psi.re) [psi.re, psi.im].forEach((a, i) => a.set(i ? im : re));
    rows.turn(psi, half);
    for (let s = 1; s <= steps; s++) {
      rows.forward(psi, n);
      rows.turn(psi, wave);
      rows.inverse(psi, n);
      if (absorbed) for (let e = 0; e < edge.length; e++) {
        const [a, b] = [psi.re[edge[e]], psi.im[edge[e]]];
        absorbed[edge[e]] += loss[e] * (a * a + b * b);
      }
      rows.turn(psi, s < steps ? full : last);
    }
    return psi;
  }
}
