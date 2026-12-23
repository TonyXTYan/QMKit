// The calculations of the other demos, for the benchmark page: the ones that take most of their time, at the sizes they have there. The 2D
// wave is one kind of work, transforms over a large grid, and what is fastest for it need not be fastest for a differential equation
// or a matrix. Each is one call, or a handful, of the library, so it runs on js/qmkit.js and on the Rust version alike.
//
// No DOM here, so it also runs in Node.

const { PI, cos, sin, exp, sqrt } = Math;
const line = (n, f) => Float64Array.from({ length: n }, (_, i) => f(i));
const both = ({ re, im }) => [re, im];
/** Numbers as the arrays that `apart` compares. */
const flat = (v) => (typeof v === "number" ? [Float64Array.of(v)] : ArrayBuffer.isView(v) ? [v] : v.re !== undefined ? both(v) : v);

/**
 * `{ id, name, demos, open(qm) }`: what it is called, where it is used, and what to do with a library, which gives a function that does
 * the work once and returns what comes out.
 */
export const kernels = [
  {
    id: "transforms", name: "256 short Fourier transforms", demos: "Fourier flight, Close the interferometer",
    open(qm) {
      const grid = qm.Grid.periodic({ n: 256, length: 32 });
      const psi = { re: line(256, (i) => exp(-(((i - 100) / 20) ** 2))), im: line(256, (i) => sin(i / 9) * exp(-(((i - 140) / 30) ** 2))) };
      return () => {
        let last;
        for (let k = 0; k < 256; k++) last = grid.toK(psi);
        return last;
      };
    },
  },
  {
    id: "wave", name: "A 1D wave, six steps", demos: "Bloch oscillations",
    open(qm) {
      const grid = qm.Grid.periodic({ n: 2048, length: 128 });
      const solver = qm.evolve1d.splitStep({ grid, V: line(2048, (i) => 4 * cos(PI * grid.x[i]) ** 2), dt: 0.01 });
      const psi = qm.packets.freeGaussian({ sigma0: 3, x0: 0, k0: 1 }).psi(grid.x, 0);
      return () => solver.step(psi, 6);
    },
  },
  {
    id: "pulse", name: "A Bragg pulse at 24 velocities", demos: "Bragg pulses, Two Bragg pulses in one, Close the interferometer",
    open(qm) {
      const pulse = qm.bragg.pulse({ order: 1, rabi: 0.993, width: 2.51, shape: "gaussian", step: 0.258 });
      return () => line(24, (i) => pulse.transfer(0.05 * (i - 12)));
    },
  },
  {
    id: "cloud", name: "An orbital at 175,616 points", demos: "Orbital sculptor",
    open(qm) {
      const n = 56;
      const at = (f) => line(n ** 3, (q) => (f(q) - (n - 1) / 2) * 0.6);
      const [x, y, z] = [at((q) => Math.floor(q / n / n)), at((q) => Math.floor(q / n) % n), at((q) => q % n)];
      const atom = qm.hydrogen();
      return () => atom.psi([3, 2, 2], x, y, z);
    },
  },
  {
    id: "drum", name: "The 30 lowest states of a round box", demos: "Eigenstate sandbox",
    open(qm) {
      const n = 80;
      const grid = qm.Grid2D.periodic({ n: [n, n], length: [10, 10] });
      const V = new Float64Array(n * n);
      const region = line(n * n, (q) => 4.7 - Math.hypot(grid.x[Math.floor(q / n)] - 0.03, 1.1 * grid.y[q % n] - 0.05));
      return () => qm.solve2d.eigen({ V, grid, region, count: 30 }).energies;
    },
  },
  {
    id: "open", name: "A 40-state open system, 20 steps", demos: "An atom and light trading a quantum",
    open(qm) {
      const n = 20;
      const { matrix, fock, lindblad } = qm;
      const [fall, lose] = fock.modes([2, n]);
      const pass = matrix.multiply(matrix.dagger(fall), lose);
      const start = { n: 2 * n, re: new Float64Array(4 * n * n), im: new Float64Array(4 * n * n) };
      const at = (n + 5) * (2 * n + 1); // the atom excited, and five photons
      start.re[at] = 1;
      const stepper = lindblad.stepper({
        H: matrix.sum([[1, pass], [1, matrix.dagger(pass)]]),
        jumps: [matrix.sum([[sqrt(0.05), lose]]), matrix.sum([[sqrt(0.02), fall]])],
        dt: 0.05,
      });
      return () => stepper.step(start, 20);
    },
  },
  {
    id: "purity", name: "The purity of a 160 × 160 pair", demos: "Reference frames",
    open(qm) {
      const n = 160;
      const grid = qm.Grid2D.periodic({ n: [n, n], length: [20, 20] });
      const f = (part) => line(n * n, (q) => {
        const [x, y] = [grid.x[Math.floor(q / n)], grid.y[q % n]];
        return part(x * y) * exp(-(x * x + y * y + x * y) / 8);
      });
      const psi = grid.normalize({ re: f(cos), im: f(sin) });
      return () => qm.frames.purity(psi);
    },
  },
  {
    id: "gas", name: "A gas seen from the side, 160 × 160", demos: "Bose–Einstein condensation",
    open(qm) {
      const { hbar } = qm.units.SI;
      const trap = qm.condensate.trap({ atoms: 500000, axial: 2 * PI * 80, radial: 2 * PI * 400, a: 7.512e-9, m: 6.6464731e-27, hbar });
      const at = line(160, (i) => (i - 79.5) * 2e-6);
      return () => {
        const { thermal, core } = trap.column(at, at, { t: 0.7, flight: 0.01 });
        return [thermal, core];
      };
    },
  },
];

/** The largest difference between two results, against the largest value there is. */
export function apart(right, other) {
  const [a, b] = [right, other].map(flat);
  let [far, top] = [0, 0];
  a.forEach((want, k) => want.forEach((v, i) => {
    far = Math.max(far, Math.abs(v - b[k][i]));
    top = Math.max(top, Math.abs(v));
  }));
  return far / top;
}
