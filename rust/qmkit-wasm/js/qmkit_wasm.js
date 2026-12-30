// MIT License
//
// Copyright (c) 2026 Tony Yan
//
// Permission is hereby granted, free of charge, to any person obtaining a copy
// of this software and associated documentation files (the "Software"), to deal
// in the Software without restriction, including without limitation the rights
// to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
// copies of the Software, and to permit persons to whom the Software is
// furnished to do so, subject to the following conditions:
//
// The above copyright notice and this permission notice shall be included in all
// copies or substantial portions of the Software.
//
// THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
// IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
// FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
// AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
// LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
// OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
// SOFTWARE.

// QMKit, Rust track's browser half: a loader that wraps the qmkit-wasm module in the same API as js/qmkit.js.
//
//     import { load } from "./qmkit_wasm.js";
//     const qm = load(bytes);          // bytes of qmkit_wasm.wasm; instantiates synchronously, imports nothing
//     qm.wells.infinite({ L: 1 }).energy(2);
//
// Every number is computed in WebAssembly; this file only moves numbers in and out of the module's buffers and
// builds the same objects js/qmkit.js returns. The op codes and buffer layouts are documented in src/lib.rs.

const ABI = 25;
const OP = {
  gridAxes: 1, toK: 2, fromK: 3, norm: 4, normalize: 5, overlap: 6, moments: 7, momentsK: 8, integrate: 9,
  units: 10, coverage: 11, unitConvert: 12, infinite: 20, finite: 21, harmonic: 22, barrier: 30, well: 31, step: 32, piecewise: 33, gaussian: 40, box: 50,
  superpose: 60, eigen: 70, shoot: 71, eigen2D: 72, condensate1D: 73, splitStep: 80, mask: 81, coupled: 82,
  splitStep2D: 90, mask2D: 91, norm2D: 92, overlap2D: 93, marginals2D: 94, moments2D: 95, product2D: 96,
  fluxTube: 97, wigner: 100, cat: 101, hydrogen: 110, qubit: 120, bell: 130, eraser: 140, ghost: 150,
  paths: 160, hom: 170, frames: 180, lattice: 190, zeno: 200,
  grover: 300, shor: 310, ions: 320, hbt: 330, spin: 340, condensate: 350, slabMode: 351, teleport: 360, bragg: 370,
  matrix: 400, density: 410, lindblad: 420, fock: 430, cavity: 440, levels: 450, hubbard: 460, uncertainty: 470, conventions: 480, feedback: 490, filteredMoments: 491, fluid: 500, fermi: 510, perturb: 520, cooling: 530, field: 540,
};

function cplx(c) {
  if (typeof c === "number") return [c, 0];
  if (Array.isArray(c)) return [c[0], c[1]];
  return [c.re, c.im];
}
function complexParts(psi) {
  if (psi && psi.re !== undefined && psi.im !== undefined) return [psi.re, psi.im];
  return [psi, new Float64Array(psi.length)];
}
function positiveInt(obj) {
  for (const [k, v] of Object.entries(obj)) {
    if (!Number.isInteger(v) || v < 1) throw new RangeError(`${k} must be a positive integer, got ${v}`);
  }
}

export function load(bytes) {
  const x = new WebAssembly.Instance(new WebAssembly.Module(bytes), {}).exports;
  if (x.qmkit_abi_version() !== ABI) {
    throw new Error(`qmkit-wasm: the module (ABI ${x.qmkit_abi_version()}) does not match this loader (ABI ${ABI})`);
  }
  const decoder = new TextDecoder();

  // Flattens numbers, typed arrays and nested plain arrays into the input buffer, runs the op, and returns a copy
  // of the output.
  function flatten(parts, out) {
    for (const p of parts) {
      if (typeof p === "number") out.push(p);
      else if (Array.isArray(p)) flatten(p, out);
      else out.push(p);
    }
    return out;
  }
  function call(op, ...parts) {
    const flat = flatten(parts, []);
    let len = 0;
    for (const p of flat) len += typeof p === "number" ? 1 : p.length;
    const ptr = x.qmkit_in(len);
    const buf = new Float64Array(x.memory.buffer, ptr, len);
    let i = 0;
    for (const p of flat) {
      if (typeof p === "number") buf[i++] = p;
      else {
        buf.set(p, i);
        i += p.length;
      }
    }
    const status = x.qmkit_call(op);
    if (status === 2) {
      const msg = decoder.decode(new Uint8Array(x.memory.buffer, x.qmkit_err(), x.qmkit_err_len()));
      throw new RangeError(msg);
    }
    if (status !== 0) throw new Error(`qmkit-wasm: unknown op ${op}`);
    return new Float64Array(x.memory.buffer, x.qmkit_out(), x.qmkit_out_len()).slice();
  }
  const one = (op, ...parts) => call(op, ...parts)[0];
  const halves = (v) => {
    const n = v.length / 2;
    return { re: v.slice(0, n), im: v.slice(n) };
  };
  // Real values give a number, complex ones {re, im}.
  const eachPart = (f, n, sum) => {
    const part = (values) => {
      if (values.length !== n) throw new RangeError(`expected ${n} values, got ${values.length}`);
      return sum(values);
    };
    return f.re !== undefined ? { re: part(f.re), im: part(f.im) } : part(f);
  };
  const single = (v, size = 1) => { // a list for a single number, such as the time, was read as more places
    if (v.length !== size) throw new RangeError("a list was given where a single number is wanted");
    return v;
  };
  const scalarOrArray = (x, v) => (typeof x === "number" ? single(v)[0] : single(v, x.length));
  const complexOut = (x, v) => {
    const h = halves(single(v, 2 * (typeof x === "number" ? 1 : x.length)));
    return typeof x === "number" ? { re: h.re[0], im: h.im[0] } : h;
  };
  const xs = (x) => (typeof x === "number" ? [x] : Array.from(x, Number));

  // --- units ---
  const text = (name, v) => {
    if (typeof v !== "string") throw new RangeError(`${name} must be text, got ${v}`);
    return [v.length, ...Array.from({ length: v.length }, (_, i) => v.charCodeAt(i))];
  };
  function unitSystem(name, [length, time, energy, mass, temperature], ones, ...which) {
    const v = Array.from(call(OP.units, ...which), (n) => (Number.isNaN(n) ? null : n));
    const [hbar, h, c, mE, kB, mU] = v;
    const scale = v[6] === null ? null : Object.freeze(v.slice(6));
    return Object.freeze({ name, hbar, h, c, mE, length, time, energy, mass, kB, mU, temperature, ones: Object.freeze(ones), scale });
  }
  const sizesOf = (base) => {
    if (!base || typeof base !== "object" || base.scale === undefined) throw new RangeError(`base must be a unit system, got ${base}`);
    return base.scale ?? [NaN, NaN, NaN, NaN];
  };
  const unitOf = (unit) => (typeof unit === "string" ? [1, text("a unit", unit)] : [0, sizesOf(unit)]);
  const units = Object.freeze({
    NATURAL: unitSystem("natural", ["1", "1", "1", "1", "1"], ["hbar", "m"], 0),
    SI: unitSystem("SI", ["m", "s", "J", "kg", "K"], [], 1),
    EV_NM_FS: unitSystem("eV-nm-fs", ["nm", "fs", "eV", "eV fs^2/nm^2", "K"], [], 2),
    ATOMIC: unitSystem("atomic", ["a0", "hbar/Eh", "Eh", "m_e", "K"], ["hbar", "m_e", "e", "4 pi eps0"], 3),
    LAB_ATOM: unitSystem("lab-atom", ["um", "ms", "u um^2/ms^2", "u", "nK"], [], 4),
    relativistic: (energy) => unitSystem(`relativistic ${energy}`, [`hbar c/${energy}`, `hbar/${energy}`, energy, `${energy}/c^2`, `${energy}/k_B`],
      ["hbar", "c", "k_B"], 5, text("energy", energy)),
    scaled: ({ m, length, base = units.SI }) => unitSystem("scaled", ["length", "m length^2/hbar", "hbar^2/(m length^2)", "m", "hbar^2/(m length^2 k_B)"],
      ["hbar", "m", "k_B"], 6, m, length, sizesOf(base)),
    recoil: ({ m, k, base = units.SI }) => unitSystem("recoil", ["1/k", "hbar/E_r", "E_r", "2 m", "E_r/k_B"], ["hbar", "k", "E_r", "k_B"], 7, m, k, sizesOf(base)),
    convert(value, quantity, source, target) {
      const power = typeof quantity === "string" ? [1, text("quantity", quantity)] : [0, Array.from(quantity)];
      if (power[0] === 0 && power[1].length !== 4) throw new RangeError("a quantity is a name or the exponents of mass, length, time and temperature");
      return scalarOrArray(value, call(OP.unitConvert, power, unitOf(source), unitOf(target), xs(value)));
    },
  });

  // --- Grid ---
  class Grid {
    constructor(kind, n, p, q) {
      this.kind = kind;
      this.n = n;
      this._hdr = [kind === "periodic" ? 0 : 1, n, p, q];
      const v = call(OP.gridAxes, this._hdr);
      this.dx = v[0];
      this.x = v.slice(2, 2 + n);
      if (kind === "periodic") {
        this.length = p;
        this.dk = v[1];
        this.k = v.slice(2 + n, 2 + 2 * n);
      } else {
        this.xMin = p;
        this.xMax = q;
      }
    }
    static periodic({ n, length, center = 0 }) {
      positiveInt({ n });
      return new Grid("periodic", n, length, center);
    }
    static dirichlet({ n, xMin, xMax }) {
      positiveInt({ n });
      return new Grid("dirichlet", n, xMin, xMax);
    }
    #c(psi) {
      const [re, im] = complexParts(psi);
      if (re.length !== this.n) throw new RangeError(`expected ${this.n} values, got ${re.length}`);
      return [re, im];
    }
    toK(psi) {
      return halves(call(OP.toK, this._hdr, ...this.#c(psi)));
    }
    fromK(phi) {
      return halves(call(OP.fromK, this._hdr, ...this.#c(phi)));
    }
    coverage(a, b) {
      return call(OP.coverage, this._hdr, a, b);
    }
    integrate(f) {
      return eachPart(f, this.n, (part) => one(OP.integrate, this._hdr, part));
    }
    norm(psi) {
      return one(OP.norm, this._hdr, ...this.#c(psi));
    }
    normalize(psi) {
      return halves(call(OP.normalize, this._hdr, ...this.#c(psi)));
    }
    overlap(a, b) {
      const v = call(OP.overlap, this._hdr, ...this.#c(a), ...this.#c(b));
      return { re: v[0], im: v[1] };
    }
    moments(psi) {
      const v = call(OP.moments, this._hdr, ...this.#c(psi));
      return { norm: v[0], mean: v[1], sigma: v[2] };
    }
    momentsK(phi) {
      const v = call(OP.momentsK, this._hdr, ...this.#c(phi));
      return { norm: v[0], mean: v[1], sigma: v[2] };
    }
  }

  // --- Grid2D ---
  function pair(v, name) {
    if (typeof v === "number") return [v, v];
    if (!v || v.length !== 2) throw new RangeError(`${name} must be a number or a pair`);
    return [v[0], v[1]];
  }
  class Grid2D {
    constructor(gx, gy, hdr) {
      Object.assign(this, { kind: "periodic", gx, gy, nx: gx.n, ny: gy.n, dx: gx.dx, dy: gy.dx, x: gx.x, y: gy.x });
      this.size = this.nx * this.ny;
      this.dA = this.dx * this.dy;
      this._hdr = hdr;
    }
    static periodic({ n, length, center = 0 }) {
      const [nx, ny] = pair(n, "n");
      const [lx, ly] = pair(length, "length");
      const [cx, cy] = pair(center, "center");
      const gx = Grid.periodic({ n: nx, length: lx, center: cx });
      const gy = Grid.periodic({ n: ny, length: ly, center: cy });
      return new Grid2D(gx, gy, [nx, lx, cx, ny, ly, cy]);
    }
    #c(psi) {
      const [re, im] = complexParts(psi);
      if (re.length !== this.size) throw new RangeError(`expected ${this.size} values, got ${re.length}`);
      return [re, im];
    }
    product(fx, fy) {
      if ((fx.re ?? fx).length !== this.nx || (fy.re ?? fy).length !== this.ny) {
        throw new RangeError(`product needs ${this.nx} and ${this.ny} values`);
      }
      const v = halves(call(OP.product2D, this._hdr, ...complexParts(fx), ...complexParts(fy)));
      return fx.re !== undefined || fy.re !== undefined ? v : v.re;
    }
    integrate(f) {
      return eachPart(f, this.size, (part) => part.reduce((s, v) => s + v, 0) * this.dA);
    }
    norm(psi) {
      return one(OP.norm2D, this._hdr, ...this.#c(psi));
    }
    normalize(psi) {
      const nrm = this.norm(psi);
      if (nrm === 0) throw new RangeError("cannot normalise a zero wavefunction");
      const [re, im] = this.#c(psi);
      return { re: Float64Array.from(re, (v) => v / nrm), im: Float64Array.from(im, (v) => v / nrm) };
    }
    overlap(a, b) {
      const v = call(OP.overlap2D, this._hdr, ...this.#c(a), ...this.#c(b));
      return { re: v[0], im: v[1] };
    }
    marginals(psi) {
      const v = call(OP.marginals2D, this._hdr, ...this.#c(psi));
      return { x: v.slice(0, this.nx), y: v.slice(this.nx) };
    }
    moments(psi) {
      const [norm, meanX, sigmaX, meanY, sigmaY] = call(OP.moments2D, this._hdr, ...this.#c(psi));
      return { norm, meanX, sigmaX, meanY, sigmaY };
    }
  }

  // --- wells ---
  class InfiniteWell {
    constructor({ L, m = 1, hbar = 1 }) {
      this._p = [L, m, hbar];
      call(OP.infinite, this._p, 7);
      Object.assign(this, { L, m, hbar });
      this.nMin = 1;
    }
    k(n) { return one(OP.infinite, this._p, 0, n); }
    energy(n) { return one(OP.infinite, this._p, 1, n); }
    psi(n, x) { return scalarOrArray(x, call(OP.infinite, this._p, 2, n, xs(x))); }
    meanX(n) { return one(OP.infinite, this._p, 3, n); }
    sigmaX(n) { return one(OP.infinite, this._p, 4, n); }
    sigmaP(n) { return one(OP.infinite, this._p, 5, n); }
    xMatrix(i, j) { return one(OP.infinite, this._p, 6, i, j); }
  }

  class FiniteWell {
    constructor({ V0, a, m = 1, hbar = 1 }) {
      this._p = [V0, a, m, hbar];
      const v = call(OP.finite, this._p, 0);
      Object.assign(this, { V0, a, m, hbar });
      this.nMin = 1;
      this.gamma0 = v[0];
      this.count = v[1];
      this._states = [];
      for (let i = 0; i < this.count; i++) {
        const [n, parity, E, gamma, l, kappa] = v.slice(2 + 6 * i, 8 + 6 * i);
        this._states.push(Object.freeze({ n, parity: parity === 0 ? "even" : "odd", E, gamma, l, kappa }));
      }
    }
    boundStates() { return this._states.map((s) => ({ ...s })); }
    energy(n) { return one(OP.finite, this._p, 1, n); }
    psi(n, x) { return scalarOrArray(x, call(OP.finite, this._p, 2, n, xs(x))); }
  }

  class Harmonic {
    constructor({ omega, m = 1, hbar = 1 }) {
      this._p = [omega, m, hbar];
      this.x0 = one(OP.harmonic, this._p, 0);
      Object.assign(this, { omega, m, hbar });
      this.nMin = 0;
    }
    energy(n) { return one(OP.harmonic, this._p, 1, n); }
    psi(n, x) { return scalarOrArray(x, call(OP.harmonic, this._p, 2, n, xs(x))); }
    meanX(n) { return one(OP.harmonic, this._p, 3, n); }
    sigmaX(n) { return one(OP.harmonic, this._p, 4, n); }
    sigmaP(n) { return one(OP.harmonic, this._p, 5, n); }
    xMatrix(i, j) { return one(OP.harmonic, this._p, 6, i, j); }
  }

  const wells = Object.freeze({
    infinite: (opts) => new InfiniteWell(opts),
    finite: (opts) => new FiniteWell(opts),
    harmonic: (opts) => new Harmonic(opts),
  });

  // --- scatter ---
  class Barrier {
    constructor({ V0, a, m = 1, hbar = 1 }) {
      this._p = [V0, a, m, hbar];
      call(OP.barrier, this._p, 3);
      Object.assign(this, { V0, a, m, hbar });
    }
    T(E) { return one(OP.barrier, this._p, 0, E); }
    R(E) { return one(OP.barrier, this._p, 1, E); }
    TWide(E) { return one(OP.barrier, this._p, 2, E); }
  }
  class Well {
    constructor({ V0, a, m = 1, hbar = 1 }) {
      this._p = [V0, a, m, hbar];
      call(OP.well, this._p, 3);
      Object.assign(this, { V0, a, m, hbar });
    }
    T(E) { return one(OP.well, this._p, 0, E); }
    R(E) { return one(OP.well, this._p, 1, E); }
  }
  class Step {
    constructor({ V0, m = 1, hbar = 1 }) {
      this._p = [V0, m, hbar];
      call(OP.step, this._p, 3);
      Object.assign(this, { V0, m, hbar });
    }
    T(E) { return one(OP.step, this._p, 0, E); }
    R(E) { return one(OP.step, this._p, 1, E); }
  }
  class Piecewise {
    constructor({ edges, V, m = 1, hbar = 1 }) {
      this.edges = Array.from(edges, Number);
      this.V = Array.from(V, Number);
      this.m = m;
      this.hbar = hbar;
      if (this.V.length !== this.edges.length + 1) {
        throw new RangeError("need at least one edge and V.length == edges.length + 1");
      }
      this._p = [m, hbar, this.edges.length, this.edges, this.V];
      call(OP.piecewise, this._p, 0);
    }
    solve(E) {
      const v = call(OP.piecewise, this._p, 1, E);
      const p = this._p;
      return {
        r: { re: v[0], im: v[1] },
        t: { re: v[2], im: v[3] },
        T: v[4],
        R: v[5],
        psi: (x) => complexOut(x, call(OP.piecewise, p, 1, E, xs(x)).slice(6)),
      };
    }
  }
  const scatter = Object.freeze({
    barrier: (opts) => new Barrier(opts),
    well: (opts) => new Well(opts),
    step: (opts) => new Step(opts),
    piecewise: (opts) => new Piecewise(opts),
  });

  // --- packets ---
  class FreeGaussian {
    constructor({ sigma0, x0 = 0, k0 = 0, m = 1, hbar = 1 }) {
      this._p = [sigma0, x0, k0, m, hbar];
      this.sigmaK = one(OP.gaussian, this._p, 0);
      Object.assign(this, { sigma0, x0, k0, m, hbar });
    }
    psi(x, t = 0) { return complexOut(x, call(OP.gaussian, this._p, 1, t, xs(x))); }
    density(x, t = 0) { return scalarOrArray(x, call(OP.gaussian, this._p, 2, t, xs(x))); }
    phi(k, t = 0) { return complexOut(k, call(OP.gaussian, this._p, 3, t, xs(k))); }
    sigma(t = 0) { return one(OP.gaussian, this._p, 4, t); }
    meanX(t = 0) { return one(OP.gaussian, this._p, 5, t); }
  }
  const packets = Object.freeze({ freeGaussian: (opts) => new FreeGaussian(opts) });

  // --- fourier ---
  class Box {
    constructor({ a }) {
      call(OP.box, a, 0);
      this.a = a;
    }
    psi(x) { return scalarOrArray(x, call(OP.box, this.a, 1, xs(x))); }
    phi(k) { return scalarOrArray(k, call(OP.box, this.a, 2, xs(k))); }
    seriesCoeff(n, L) {
      if (!Number.isInteger(n)) throw new RangeError("n must be an integer");
      return one(OP.box, this.a, 3, n, L);
    }
  }
  const fourier = Object.freeze({ box: (opts) => new Box(opts) });

  // --- superpose ---
  class Superposition {
    constructor({ basis, coeffs, normalize = true }) {
      let head;
      if (basis instanceof InfiniteWell) head = [0, basis.L, basis.m, basis.hbar, 0];
      else if (basis instanceof FiniteWell) head = [1, basis.V0, basis.a, basis.m, basis.hbar];
      else if (basis instanceof Harmonic) head = [2, basis.omega, basis.m, basis.hbar, 0];
      else throw new RangeError("the wasm build superposes wells made by this module");
      const c = Array.from(coeffs, cplx);
      this._p = [head, normalize ? 1 : 0, c.length, c.map((v) => v[0]), c.map((v) => v[1])];
      const v = call(OP.superpose, this._p, 0);
      const n = c.length;
      this.basis = basis;
      this.nMin = basis.nMin;
      this.coeffs = Array.from({ length: n }, (_, i) => ({ re: v[i], im: v[n + i] }));
      this.probabilities = v.slice(2 * n, 3 * n);
      this.energies = v.slice(3 * n, 4 * n);
      this.meanEnergy = v[4 * n];
      this.deltaEnergy = v[4 * n + 1];
    }
    psi(x, t = 0) { return complexOut(x, call(OP.superpose, this._p, 1, t, xs(x))); }
    density(x, t = 0) { return scalarOrArray(x, call(OP.superpose, this._p, 2, t, xs(x))); }
    psiMap(x, t) {
      return halves(call(OP.superpose, this._p, 5, t.length, Array.from(t), xs(x)));
    }
    meanX(t = 0) { return one(OP.superpose, this._p, 3, t); }
    beatPeriod(i, j) { return one(OP.superpose, this._p, 4, i, j); }
  }
  const superpose = (opts) => new Superposition(opts);

  // --- solve1d ---
  const gridHeader = (grid) => {
    if (!(grid instanceof Grid)) throw new RangeError("pass a grid made by this module");
    return grid._hdr;
  };
  function eigen({ V, grid, m = 1, hbar = 1, count = 5 }) {
    positiveInt({ count });
    const v = call(OP.eigen, gridHeader(grid), m, hbar, count, V);
    const n = grid.n;
    const states = [];
    for (let i = 0; i < count; i++) states.push(v.slice(count + i * n, count + (i + 1) * n));
    return { energies: v.slice(0, count), states };
  }
  function shoot({ V, grid, E, m = 1, hbar = 1 }) {
    const v = call(OP.shoot, gridHeader(grid), E, m, hbar, V);
    return { psi: v.slice(1), mismatch: v[0] };
  }
  const condensate1D = ({ V, grid, g, m = 1, hbar = 1 }) => {
    const v = call(OP.condensate1D, gridHeader(grid), g, m, hbar, V);
    const [mu, energy, kinetic, potential, interaction] = v;
    return { psi: v.slice(5), mu, energy, kinetic, potential, interaction };
  };
  const solve1d = Object.freeze({ eigen, shoot, condensate: condensate1D });

  // --- solve2d ---
  const solve2d = Object.freeze({
    eigen({ V, grid, region = null, m = 1, hbar = 1, count = 5 }) {
      if (!(grid instanceof Grid2D)) throw new RangeError("solve2d needs a Grid2D");
      positiveInt({ count });
      const { size } = grid;
      for (const [name, a] of [["V", V], ["region", region ?? V]]) {
        if (a.length !== size) throw new RangeError(`${name} must have one value per grid point (${size})`);
      }
      const v = call(OP.eigen2D, grid._hdr, m, hbar, count, region ? 1 : 0, V, region ?? []);
      return { energies: v.slice(0, count), states: Array.from({ length: count }, (_, k) => v.slice(count + k * size, count + (k + 1) * size)) };
    },
  });

  // --- evolve1d ---
  function linePart(part, n, name) {
    if (part?.length !== n || !(Array.isArray(part) ? Array.from(part).every((v) => typeof v === "number")
      : ArrayBuffer.isView(part) && typeof part[0] === "number")) {
      throw new RangeError(`${name} must have one value per grid point (${n})`);
    }
  }
  function lineWave(psi, n) {
    if (psi && psi.re !== undefined && psi.im !== undefined) {
      linePart(psi.re, n, "psi.re");
      linePart(psi.im, n, "psi.im");
    } else linePart(psi, n, "psi");
    return complexParts(psi);
  }
  class SplitStep {
    constructor({ grid, V, dt, m = 1, hbar = 1, mask = null, g = 0 }) {
      this.grid = grid;
      this.dt = dt;
      this._hdr = gridHeader(grid);
      this._p = [dt, m, hbar, g];
      linePart(V, grid.n, "V");
      if (mask !== null) linePart(mask, grid.n, "mask");
      this._v = Float64Array.from(V);
      this._mask = mask ? Float64Array.from(mask) : null;
      // Construct once to check the arguments now rather than at the first step.
      this.step(new Float64Array(grid.n), 1);
    }
    step(psi, steps = 1) {
      positiveInt({ steps });
      const [re, im] = lineWave(psi, this.grid.n);
      const mask = this._mask ? [1, this._v, this._mask] : [0, this._v];
      return halves(call(OP.splitStep, this._hdr, this._p, steps, ...mask, re, im));
    }
  }
  const absorbingMask = ({ grid, width }) => call(OP.mask, gridHeader(grid), width);
  class Coupled {
    constructor({ grid, V, dt, g = 0, m = 1, hbar = 1, mask = null }) {
      const levels = V.length;
      if (mask !== null) linePart(mask, grid.n, "mask");
      if (V.some((row) => row.length !== levels)) throw new RangeError("V must have as many entries in each row as it has rows");
      const entry = (v) => {
        if (typeof v === "number" || typeof v.re === "number") return cplx(v).map((x) => new Float64Array(grid.n).fill(x));
        const parts = complexParts(v);
        if (parts.some((p) => p.length !== grid.n)) throw new RangeError(`each entry of V must be a number or one value per grid point (${grid.n})`);
        return parts.map((p) => Float64Array.from(p));
      };
      Object.assign(this, { grid, dt, g, m, hbar, levels });
      this._p = [gridHeader(grid), dt, m, hbar, g];
      this._v = [...(mask ? [1, Float64Array.from(mask)] : [0]), levels, V.flatMap((row) => Array.from(row, entry))];
      this.step(Array.from({ length: levels }, () => new Float64Array(grid.n)));
    }
    step(psi, steps = 1) {
      positiveInt({ steps });
      const waves = Array.from(psi, (wave) => lineWave(wave, this.grid.n));
      if (waves.length !== this.levels) {
        throw new RangeError(`psi must be a list of ${this.levels} waves of ${this.grid.n} values`);
      }
      const v = call(OP.coupled, this._p, steps, this._v, waves);
      const size = 2 * this.grid.n;
      return waves.map((_, i) => halves(v.slice(i * size, (i + 1) * size)));
    }
  }
  const evolve1d = Object.freeze({ splitStep: (opts) => new SplitStep(opts), coupled: (opts) => new Coupled(opts), absorbingMask });

  // --- evolve2d ---
  class SplitStep2D {
    constructor({ grid, V, dt, m = 1, hbar = 1, mask = null, A = null, g = 0 }) {
      if (!(grid instanceof Grid2D)) throw new RangeError("evolve2d needs a Grid2D");
      this.grid = grid;
      this.dt = dt;
      this._p = [dt, m, hbar, g];
      this._v = Float64Array.from(V);
      this._mask = mask ? Float64Array.from(mask) : null;
      for (const [name, a] of [["V", this._v], ["mask", this._mask ?? this._v]]) {
        if (a.length !== grid.size) throw new RangeError(`${name} must have one value per grid point (${grid.size})`);
      }
      if (A && (A.length !== 2 || A[0].length !== grid.size || A[1].length !== grid.size)) {
        throw new RangeError(`A must be a pair of arrays with one value per grid point (${grid.size})`);
      }
      this._a = A ? [Float64Array.from(A[0]), Float64Array.from(A[1])] : [];
      // Construct once to check the arguments now rather than at the first step.
      this.step(new Float64Array(grid.size), 1);
    }
    /** The same steps in another potential. */
    potential(V) {
      const other = Object.assign(Object.create(SplitStep2D.prototype), this, { _v: Float64Array.from(V) });
      if (other._v.length !== this.grid.size) throw new RangeError(`V must have one value per grid point (${this.grid.size})`);
      return other;
    }
    step(psi, steps = 1, absorbed = null) {
      positiveInt({ steps });
      const { size, _hdr } = this.grid;
      const [re, im] = complexParts(psi);
      if (re.length !== size) throw new RangeError(`expected ${size} values, got ${re.length}`);
      if (absorbed && absorbed.length !== size) throw new RangeError(`absorbed must have ${size} values`);
      const fields = [this._v, ...(this._mask ? [this._mask] : []), ...this._a];
      const v = call(OP.splitStep2D, _hdr, this._p, steps, this._mask ? 1 : 0, this._a.length ? 1 : 0, ...fields, re, im);
      if (absorbed && this._mask) for (let q = 0; q < size; q++) absorbed[q] += v[2 * size + q];
      return { re: v.slice(0, size), im: v.slice(size, 2 * size) };
    }
  }
  const evolve2d = Object.freeze({
    splitStep: (opts) => new SplitStep2D(opts),
    absorbingMask: ({ grid, width }) => call(OP.mask2D, grid._hdr, pair(width, "width")),
    fluxTube({ grid, flux, radius, center = 0, hbar = 1 }) {
      const v = call(OP.fluxTube, grid._hdr, flux, radius, pair(center, "center"), hbar);
      return [v.slice(0, grid.size), v.slice(grid.size)];
    },
  });

  // --- phase space ---
  class Cat {
    constructor({ alpha, phase = 0, kappa = 0, omega = 1, m = 1, hbar = 1 }) {
      const [re, im] = cplx(alpha);
      this._p = [re, im, phase, kappa, omega, m, hbar];
      Object.assign(this, { alpha: { re, im }, phase, kappa, omega, m, hbar, x0: one(OP.cat, this._p, 0) });
    }
    amplitude(t = 0) {
      const [re, im] = call(OP.cat, this._p, 1, t);
      return { re, im };
    }
    coherence(t = 0) { return one(OP.cat, this._p, 2, t); }
    meanN(t = 0) { return one(OP.cat, this._p, 3, t); }
    purity(t = 0) { return one(OP.cat, this._p, 4, t); }
    density(x, t = 0) { return scalarOrArray(x, call(OP.cat, this._p, 5, t, xs(x))); }
    wigner(x, p, t = 0) { return call(OP.cat, this._p, 6, t, x.length, xs(x), xs(p)); }
  }
  const phaseSpace = Object.freeze({
    wigner({ psi, grid, p, hbar = 1 }) {
      const [re, im] = complexParts(psi);
      if (re.length !== grid.n) throw new RangeError(`expected ${grid.n} values, got ${re.length}`);
      return call(OP.wigner, gridHeader(grid), hbar, re, im, xs(p));
    },
    cat: (opts) => new Cat(opts),
  });

  // --- hydrogen ---
  class Hydrogen {
    constructor({ Z = 1, m = 1, k = 1, hbar = 1 } = {}) {
      this._p = [Z, m, k, hbar];
      Object.assign(this, { Z, m, k, hbar, a: one(OP.hydrogen, this._p, 0) });
    }
    energy(n) { return one(OP.hydrogen, this._p, 1, n); }
    radial(n, l, r) { return scalarOrArray(r, call(OP.hydrogen, this._p, 2, n, l, xs(r))); }
    polar(l, m, u) { return scalarOrArray(u, call(OP.hydrogen, this._p, 3, l, m, xs(u))); }
    psi(state, x, y, z) {
      if (y.length !== x.length || z.length !== x.length) throw new RangeError("x, y and z must have the same length");
      return complexOut(x, call(OP.hydrogen, this._p, 4, state, xs(x), xs(y), xs(z)));
    }
    meanR(n, l) { return one(OP.hydrogen, this._p, 5, n, l); }
    rMatrix(n1, l1, n2, l2) { return one(OP.hydrogen, this._p, 6, n1, l1, n2, l2); }
    positionMatrix(s1, s2) {
      const v = call(OP.hydrogen, this._p, 7, s1, s2);
      return [0, 2, 4].map((i) => ({ re: v[i], im: v[i + 1] }));
    }
  }
  const hydrogen = (opts) => new Hydrogen(opts);

  // --- qubit and bell ---
  const qubit = Object.freeze({
    bloch: (c0, c1) => Array.from(call(OP.qubit, 0, cplx(c0), cplx(c1))),
    rotate: (v, { omega = 0, delta = 0, phase = 0, t }) => Array.from(call(OP.qubit, 1, Array.from(v), omega, delta, phase, t)),
    rabi: ({ omega, delta = 0, t }) => one(OP.qubit, 2, omega, delta, t),
    ramsey: ({ omega, delta = 0, wait }) => one(OP.qubit, 3, omega, delta, wait),
    p1: (v) => one(OP.qubit, 4, Array.from(v)),
  });
  const bell = Object.freeze({
    correlation: (a, b, visibility = 1) => one(OP.bell, 0, a, b, visibility),
    probabilities(a, b, visibility = 1) {
      const [pp, pm, mp, mm] = call(OP.bell, 1, a, b, visibility);
      return { pp, pm, mp, mm };
    },
    localCorrelation: (a, b) => one(OP.bell, 2, a, b),
    chsh(E) {
      if (E.length !== 4) throw new RangeError("chsh needs four correlations");
      return one(OP.bell, 3, Array.from(E));
    },
    estimate(counts) {
      if (counts.length !== 4 || counts.some((row) => row.length !== 4)) throw new RangeError("estimate needs four rows of four counts");
      const v = Array.from(call(OP.bell, 4, counts.map((row) => Array.from(row))));
      return { E: v.slice(0, 4), sigmaE: v.slice(4, 8), S: v[8], sigmaS: v[9] };
    },
  });

  // --- the eraser and ghost imaging ---
  class Slits {
    constructor({ separation, width, wavelength = 1, distance = 1 }) {
      this._p = [separation, width, wavelength, distance];
      Object.assign(this, { separation, width, wavelength, distance, fringe: one(OP.eraser, 2, this._p) });
    }
    total(x) { return scalarOrArray(x, call(OP.eraser, 3, this._p, xs(x))); }
    joint(x, { theta, phase = 0, coherence = 1 }) {
      const v = call(OP.eraser, 4, this._p, theta, phase, coherence, xs(x));
      return { plus: scalarOrArray(x, v.slice(0, v.length / 2)), minus: scalarOrArray(x, v.slice(v.length / 2)) };
    }
  }
  const eraser = Object.freeze({
    slits: (opts) => new Slits(opts),
    visibility: (theta, coherence = 1) => one(OP.eraser, 0, theta, coherence),
    distinguishability: (theta) => one(OP.eraser, 1, theta),
  });
  const planeOf = (plane) => {
    const at = ["position", "momentum"].indexOf(plane);
    if (at < 0) throw new RangeError(`plane must be "position" or "momentum", got ${plane}`);
    return at;
  };
  const rectangles = (rects) => {
    if (rects.some((r) => r.length !== 4)) throw new RangeError("a rectangle is [x0, x1, y0, y1]");
    return rects.map((r) => Array.from(r));
  };
  class PairSource {
    constructor(kind, { delta, spread }) {
      this._p = [kind, delta, spread];
      this.product = one(OP.ghost, this._p, 0);
    }
    parts(plane) {
      const v = call(OP.ghost, this._p, 1, planeOf(plane));
      return Array.from({ length: v.length / 3 }, (_, i) => ({ weight: v[3 * i], var: v[3 * i + 1], cov: v[3 * i + 2] }));
    }
    joint(plane, first, second) { return one(OP.ghost, this._p, 2, planeOf(plane), first, second); }
    beam(plane, x, y) { return call(OP.ghost, this._p, 3, planeOf(plane), x.length, xs(x), xs(y)); }
    click(plane, rects) { return one(OP.ghost, this._p, 4, planeOf(plane), rectangles(rects)); }
    image(plane, rects, x, y) { return call(OP.ghost, this._p, 5, planeOf(plane), x.length, xs(x), y.length, xs(y), rectangles(rects)); }
  }
  const ghost = Object.freeze({
    entangled: (opts) => new PairSource(0, opts),
    classical: (opts) => new PairSource(1, opts),
    thermal: (opts) => new PairSource(2, opts),
  });

  // --- paths ---
  const thirds = (v) => {
    const n = v.length / 3;
    return [v.slice(0, n), v.slice(n)];
  };
  const complexOne = (v) => ({ re: v[0], im: v[1] });
  class Free {
    constructor({ t, m = 1, hbar = 1 }) {
      this._p = [t, m, hbar];
      Object.assign(this, { t, m, hbar });
      call(OP.paths, 2, this._p, 0); // checks the numbers
    }
    action(a, b) { return scalarOrArray(b, thirds(call(OP.paths, 2, this._p, a, xs(b)))[0]); }
    kernel(a, b) { return complexOut(b, thirds(call(OP.paths, 2, this._p, a, xs(b)))[1]); }
  }
  class Kinked {
    constructor({ t1, t2, m = 1, hbar = 1 }) {
      this._p = [t1, t2, m, hbar];
      Object.assign(this, { t1, t2, m, hbar, zone: one(OP.paths, 3, this._p), whole: new Free({ t: t1 + t2, m, hbar }) });
    }
    straight(a, b) { return one(OP.paths, 4, this._p, a, b); }
    action(a, y, b) { return scalarOrArray(y, thirds(call(OP.paths, 5, this._p, a, b, xs(y)))[0]); }
    arrow(a, y, b) { return complexOut(y, thirds(call(OP.paths, 5, this._p, a, b, xs(y)))[1]); }
    opening(a, b, y0, y1) { return complexOne(call(OP.paths, 6, this._p, a, b, y0, y1)); }
  }
  const paths = Object.freeze({
    free: (opts) => new Free(opts),
    kinked: (opts) => new Kinked(opts),
    action({ x, dt, m = 1, V = null }) {
      if (V && V.length !== x.length) throw new RangeError(`V must have one value per point of the path (${x.length})`);
      return one(OP.paths, 1, dt, m, x.length, xs(x), V ? xs(V) : []);
    },
    meanArrow: ({ kinks, spread }) => complexOne(call(OP.paths, 0, kinks, spread)),
  });

  // --- two particles at a beam splitter ---
  const hom = Object.freeze({
    overlap: (delay, { sigma, detuning = 0, angle = 0, purity = 1 }) => scalarOrArray(delay, call(OP.hom, 0, sigma, detuning, angle, purity, xs(delay))),
    probabilities(overlap, { reflectivity = 0.5, statistics = "bosons" } = {}) {
      const kind = ["bosons", "fermions"].indexOf(statistics);
      if (kind < 0) throw new RangeError(`statistics must be "bosons" or "fermions", got ${statistics}`);
      const [coincidence, first, second] = call(OP.hom, 1, overlap, reflectivity, kind);
      return { coincidence, first, second };
    },
    visibility: (overlap, { reflectivity = 0.5 } = {}) => one(OP.hom, 2, overlap, reflectivity),
    classical: (overlap, { reflectivity = 0.5 } = {}) => one(OP.hom, 3, overlap, reflectivity),
  });

  // --- quantum reference frames ---
  const frames = Object.freeze({
    change: (psi) => halves(call(OP.frames, 0, ...complexParts(psi))),
    purity: (psi) => one(OP.frames, 1, ...complexParts(psi)),
  });

  // --- a lattice, and a force along it ---
  class Optical {
    constructor({ depth, d = 1, m = 1, hbar = 1 }) {
      this._p = [depth, d, m, hbar];
      const [recoil, width, gap] = call(OP.lattice, this._p, 0);
      Object.assign(this, { depth, d, m, hbar, recoil, width, gap });
    }
    potential(x) { return scalarOrArray(x, call(OP.lattice, this._p, 1, xs(x))); }
    energy(k, band = 0) { return scalarOrArray(k, call(OP.lattice, this._p, 2, band, xs(k))); }
    velocity(k, band = 0) { return scalarOrArray(k, call(OP.lattice, this._p, 3, band, xs(k))); }
    blochPeriod(force) { return call(OP.lattice, this._p, 4, force)[0]; }
    swing(force) { return call(OP.lattice, this._p, 4, force)[1]; }
    zener(force) { return call(OP.lattice, this._p, 4, force)[2]; }
    packet({ grid, x0 = 0, sigma = 1, k0 = 0, band = 0 }) {
      return halves(call(OP.lattice, this._p, 5, gridHeader(grid), x0, sigma, k0, band));
    }
    populations(psi, grid, count = 3) { return call(OP.lattice, this._p, 6, gridHeader(grid), count, ...complexParts(psi)); }
  }
  const lattice = Object.freeze({ optical: (opts) => new Optical(opts) });

  // --- Grover's search, Shor's algorithm and a trapped-ion gate ---
  class Search {
    constructor({ items, marked = 1 }) {
      this._p = [items, marked];
      const [angle, best] = call(OP.grover, this._p, 0);
      Object.assign(this, { items, marked, angle, best });
    }
    amplitudes(steps) {
      const [a, b, c, d] = call(OP.grover, this._p, 1, steps);
      return { marked: { re: a, im: c }, rest: { re: b, im: d } };
    }
    success(steps) { return one(OP.grover, this._p, 2, steps); }
    classical(looks) { return one(OP.grover, this._p, 3, looks); }
  }
  const grover = Object.freeze({ search: (opts) => new Search(opts) });

  class Register {
    constructor({ period, qubits }) {
      this._p = [period, qubits];
      one(OP.shor, 7, this._p, 0); // refuses what cannot be
      Object.assign(this, { period, qubits, size: 2 ** qubits });
    }
    teeth(offset = 0) { return one(OP.shor, 7, this._p, offset); }
    amplitude(reading, { offset = 0, teeth = null } = {}) {
      if (teeth !== null) positiveInt({ teeth });
      return complexOne(call(OP.shor, 8, this._p, reading, offset, teeth ?? 0));
    }
    probability(reading) { return one(OP.shor, 9, this._p, reading); }
    probabilities() { return call(OP.shor, 10, this._p); }
  }
  const shor = Object.freeze({
    power: ({ base, exponent, modulus }) => one(OP.shor, 0, base, exponent, modulus),
    order: ({ base, modulus }) => one(OP.shor, 1, base, modulus),
    qubits: ({ modulus }) => one(OP.shor, 2, modulus),
    register: (opts) => new Register(opts),
    convergents({ reading, qubits, modulus }) {
      const v = call(OP.shor, 3, reading, qubits, modulus);
      return Array.from({ length: v.length / 2 }, (_, i) => [v[2 * i], v[2 * i + 1]]);
    },
    period: ({ reading, qubits, base, modulus }) => one(OP.shor, 4, reading, qubits, base, modulus),
    factors: ({ base, period, modulus }) => Array.from(call(OP.shor, 5, base, period, modulus)),
    chance: ({ base, modulus, qubits = shor.qubits({ modulus }) }) => one(OP.shor, 6, base, modulus, qubits),
  });

  class Gate {
    constructor({ coupling, detuning, nbar = 0, heating = 0 }) {
      this._p = [coupling, detuning, nbar, heating];
      const [radius, loopTime] = call(OP.ions, 1, this._p);
      Object.assign(this, { coupling, detuning, nbar, heating, radius, loopTime });
    }
    displacement(t) {
      const v = call(OP.ions, 2, this._p, xs(t));
      return typeof t === "number" ? complexOne(v) : halves(v);
    }
    phase(t) { return scalarOrArray(t, call(OP.ions, 3, this._p, xs(t))); }
    blur(t) { return scalarOrArray(t, call(OP.ions, 4, this._p, xs(t))); }
    populations(t) {
      const [both0, odd, both1] = call(OP.ions, 5, this._p, t);
      return { both0, odd, both1 };
    }
    fidelity(t) { return one(OP.ions, 6, this._p, t); }
  }
  const ions = Object.freeze({
    gate: (opts) => new Gate(opts),
    design({ coupling, loops = 1 }) {
      const [detuning, time] = call(OP.ions, 0, coupling, loops);
      return { detuning, time };
    },
  });

  // --- the quantum Zeno effect ---
  class Decay {
    constructor({ rate, width, detuning = 0 }) {
      this._p = [rate, width, detuning];
      const [golden, zenoTime] = call(OP.zeno, 2, this._p);
      Object.assign(this, { rate, width, detuning, golden, zenoTime });
    }
    amplitude(t) { return complexOne(call(OP.zeno, 3, this._p, t)); }
    survival(t) {
      const { re, im } = halves(call(OP.zeno, 3, this._p, xs(t)));
      return scalarOrArray(t, re.map((v, i) => v * v + im[i] * im[i]));
    }
    watched(t, n) { return one(OP.zeno, 4, this._p, t, n); }
    watchedRate(interval) { return one(OP.zeno, 5, this._p, interval); }
  }
  const zeno = Object.freeze({
    driven: ({ n, angle = Math.PI }) => one(OP.zeno, 0, n, angle),
    population: ({ n, angle = Math.PI }) => one(OP.zeno, 1, n, angle),
    decay: (opts) => new Decay(opts),
  });

  // --- a free field ---
  class ScalarField {
    constructor({ mass = 0, c = 1, hbar = 1 } = {}) {
      this._p = [mass, c, hbar];
      Object.assign(this, { mass, c, hbar, gap: one(OP.field, this._p, 0) });
    }
    frequency(k) { return scalarOrArray(k, call(OP.field, this._p, 1, xs(k))); }
    velocity(k) { return scalarOrArray(k, call(OP.field, this._p, 2, xs(k))); }
    #on(grid, what, ...parts) { return call(OP.field, this._p, what, gridHeader(grid), ...parts); }
    static #state(v) {
      const { re: phi, im: pi } = halves(v);
      return { phi, pi };
    }
    static #waves(psi, grid) {
      const parts = complexParts(psi);
      if (parts[0].length !== grid.n) throw new RangeError(`psi must have one value per grid point (${grid.n}), got ${parts[0].length}`);
      return parts;
    }
    static #values(name, f, grid) {
      if (f?.length !== grid.n) throw new RangeError(`${name} must have one value per grid point (${grid.n}), got ${f?.length}`);
      return f;
    }
    static #both(phi, pi, grid) { return [ScalarField.#values("phi", phi, grid), ScalarField.#values("pi", pi, grid)]; }
    evolve(phi, pi, grid, t) { return ScalarField.#state(this.#on(grid, 3, t, ScalarField.#both(phi, pi, grid))); }
    energy(phi, pi, grid) { return this.#on(grid, 4, ScalarField.#both(phi, pi, grid)); }
    ripple(psi, grid, t = 0) { return ScalarField.#state(this.#on(grid, 5, t, ScalarField.#waves(psi, grid))); }
    particle(psi, grid, t = 0) {
      const v = this.#on(grid, 6, t, ScalarField.#waves(psi, grid));
      return { psi: halves(v.slice(0, 2 * grid.n)), energy: v.slice(2 * grid.n) };
    }
    quanta(phi, pi, grid) { return this.#on(grid, 7, ScalarField.#both(phi, pi, grid)); }
    correlation(grid) { return this.#on(grid, 8); }
    zeroPoint(grid) { return this.#on(grid, 9)[0]; }
    sample(normals, grid) { return this.#on(grid, 10, ScalarField.#values("normals", normals, grid)); }
  }
  const field = Object.freeze({ scalar: (opts) => new ScalarField(opts) });

  // --- atoms that arrive together or apart ---
  const hbt = Object.freeze({
    length: ({ size, t, m = 1, hbar = 1 }) => one(OP.hbt, 0, size, t, m, hbar),
    g2(distance, { length, statistics = "bosons", blur = 0, axes = 1 }) {
      const kind = ["bosons", "fermions", "coherent"].indexOf(statistics);
      if (kind < 0) throw new RangeError(`statistics must be one of bosons, fermions, coherent, got ${statistics}`);
      return scalarOrArray(distance, call(OP.hbt, 1, length, kind, blur, axes, xs(distance)));
    },
    filling: ({ density, length, axes = 1 }) => one(OP.hbt, 2, density, length, axes),
  });

  // --- a spin of any size ---
  const spin = Object.freeze({
    matrices(j) {
      const [x, y, z] = parted(call(OP.spin, 7, j), 3);
      return { x, y, z };
    },
    rotation: ({ j, angle }) => call(OP.spin, 0, j, angle),
    kernel: (j, s = 0) => call(OP.spin, 1, j, s),
    twisted: ({ n, angle }) => halves(call(OP.spin, 2, n, angle)),
    twist({ n, angle }) {
      const [mean, least, most, tilt, wineland] = call(OP.spin, 3, n, angle);
      return { mean, least, most, tilt, wineland };
    },
    evolve(state, { t, field = [0, 0, 0], twist = [[0, 0, 0], [0, 0, 0], [0, 0, 0]] }) {
      if (field.length !== 3 || twist.length !== 3 || twist.some((row) => row.length !== 3)) throw new RangeError("field is three numbers, and twist three rows of three");
      return halves(call(OP.spin, 4, Number(t), field, twist, complexParts(state)));
    },
    moments(state) {
      const v = Array.from(call(OP.spin, 5, complexParts(state)));
      return { arrow: v.slice(0, 3), spread: [3, 6, 9].map((i) => v.slice(i, i + 3)) };
    },
    squeezing(state) {
      const [mean, least, most, tilt, wineland, fisher] = call(OP.spin, 6, complexParts(state));
      return { mean, least, most, tilt, wineland, fisher };
    },
  });

  // --- a condensate ---
  class Trap {
    constructor({ atoms, axial, radial, a = 0, m = 1, hbar = 1 }) {
      this._p = [atoms, axial, radial, a, m, hbar];
      const [omega, length, kTc, eta] = call(OP.condensate, 1, this._p);
      Object.assign(this, { atoms, axial, radial, a, m, hbar, omega, length, kTc, eta });
    }
    chemical(share) { return one(OP.condensate, 8, this._p, share); }
    fraction(t) { return one(OP.condensate, 2, this._p, t); }
    fugacity(t) { return one(OP.condensate, 3, this._p, t); }
    scales(flight) { return Array.from(call(OP.condensate, 4, this._p, flight)); }
    cloud(t, flight = 0) { return Array.from(call(OP.condensate, 5, this._p, t, flight)); }
    core(t, flight = 0) { return Array.from(call(OP.condensate, 6, this._p, t, flight)); }
    column(x, y, { t, flight = 0 }) {
      const { re, im } = halves(call(OP.condensate, 7, this._p, t, flight, x.length, xs(x), xs(y)));
      return { thermal: re, core: im };
    }
  }
  const condensate = Object.freeze({
    slabMode({ height, coupling, density, k, profile = "periodic", m = 1, hbar = 1 }) {
      if (![height, coupling, density, k, m, hbar].every(Number.isFinite)) throw new RangeError("slabMode needs finite numbers");
      const [overlap, planar, mu, speed, omega] = call(OP.slabMode, height, coupling, density, k, ["periodic", "sine"].indexOf(profile), m, hbar);
      return { overlap, planar, mu, speed, omega };
    },
    trap: (opts) => new Trap(opts),
    polylog: (order, z) => scalarOrArray(z, call(OP.condensate, 0, order, xs(z))),
  });

  // --- a Fermi gas ---
  class FermiTrap {
    constructor({ atoms, axial, radial, m = 1, hbar = 1 }) {
      this._p = [atoms, axial, radial, m, hbar];
      const [omega, EF] = call(OP.fermi, 1, this._p);
      Object.assign(this, { atoms, axial, radial, m, hbar, omega, EF });
    }
    chemical(t) { return one(OP.fermi, 2, this._p, t); }
    occupation(E, t) { return scalarOrArray(E, call(OP.fermi, 3, this._p, t, xs(E))); }
    energy(t) { return one(OP.fermi, 4, this._p, t); }
    edge(flight = 0) { return Array.from(call(OP.fermi, 5, this._p, flight)); }
    cloud(t, flight = 0) { return Array.from(call(OP.fermi, 6, this._p, t, flight)); }
    column(x, y, { t, flight = 0 }) { return Float64Array.from(call(OP.fermi, 7, this._p, t, flight, x.length, xs(x), xs(y))); }
  }
  const fermi = Object.freeze({
    trap: (opts) => new FermiTrap(opts),
    integral: (order, u) => scalarOrArray(u, call(OP.fermi, 0, order, xs(u))),
  });

  // --- teleportation ---
  const arrowOf = (v) => {
    if (v.length !== 3) throw new RangeError("a state is an arrow of three numbers, no longer than 1");
    return xs(v);
  };
  const teleport = Object.freeze({
    arrows(v, { quality = 1 } = {}) {
      const out = Array.from(call(OP.teleport, 0, arrowOf(v), quality));
      return [0, 3, 6, 9].map((i) => out.slice(i, i + 3));
    },
    fix: (v, answer) => Array.from(call(OP.teleport, 1, arrowOf(v), answer)),
    fidelity: (quality = 1) => one(OP.teleport, 2, quality),
    intact: (quality = 1, qubits = 1) => one(OP.teleport, 3, quality, qubits),
    register: (psi, answers) => halves(call(OP.teleport, 5, answers.length, xs(answers), ...complexParts(psi))),
    swap(first = 1, second = 1) {
      const out = Array.from(call(OP.teleport, 4, first, second));
      return [0, 3, 6, 9].map((i) => out.slice(i, i + 3));
    },
  });

  // --- Bragg pulses ---
  const SHAPES = ["gaussian", "sine", "square", "sinc", "reburp"];
  /** The states of an answer that holds `n` of them: from −(n − 1) up, in steps of 2. */
  const orders = (n) => Float64Array.from({ length: n }, (_, i) => 2 * i - n + 1);
  class BraggPulse {
    constructor({ order, rabi, width, shape = "gaussian", step = 0.05, zeros = 3, tones = [[1, 0, 0]] }) {
      const kind = SHAPES.indexOf(shape);
      if (kind < 0) throw new RangeError(`shape must be one of ${SHAPES.join(", ")}, got ${shape}`);
      tones = Array.from(tones ?? [], (it) => Array.from(it ?? []));
      if (!tones.length || !tones.every((it) => it.length === 3 && it.every(Number.isFinite))) throw new RangeError("tones must be one or more of [share, rate, phase]");
      this._p = [order, rabi, width, kind, step, zeros, tones.length, ...tones];
      const [start, end, area] = call(OP.bragg, 2, this._p);
      Object.assign(this, { order, rabi, width, shape, step, zeros, tones, start, end, area });
    }
    envelope(t) { return scalarOrArray(t, call(OP.bragg, 3, this._p, xs(t))); }
    drive(t) { return complexOut(t, call(OP.bragg, 7, this._p, xs(t))); }
    amplitudes(offset = 0, t = this.end) {
      const v = halves(call(OP.bragg, 4, this._p, offset, t));
      return { orders: orders(v.re.length), ...v };
    }
    transfer(offset = 0) { return scalarOrArray(offset, call(OP.bragg, 5, this._p, xs(offset))); }
    trace(times, offset = 0) {
      const v = call(OP.bragg, 6, this._p, offset, xs(times));
      const n = times.length ? v.length / times.length : this.amplitudes(offset, this.start).re.length;
      return { orders: orders(n), rows: Array.from(times, (_, i) => v.slice(i * n, (i + 1) * n)) };
    }
  }
  const bragg = Object.freeze({
    pulse: (opts) => new BraggPulse(opts),
    effectiveRabi: ({ order, rabi }) => one(OP.bragg, 0, order, rabi),
    twoLevel: ({ order, rabi, time, offset = 0 }) => scalarOrArray(offset, call(OP.bragg, 1, order, rabi, time, xs(offset))),
  });

  // --- small matrices ---
  /** A state or a matrix as the module reads it: a count, the real parts, the imaginary ones. */
  const numbers = (v) => {
    const [re, im] = complexParts(v);
    if (re.length !== im.length) throw new RangeError("there must be as many imaginary parts as real ones");
    return [re.length, Array.from(re), Array.from(im)];
  };
  /** An answer that holds so many states or matrices. */
  const parted = (v, count) => {
    const size = v.length / count;
    return Array.from({ length: count }, (_, i) => halves(v.slice(i * size, (i + 1) * size)));
  };
  const matrix = Object.freeze({
    eigh(H) {
      const v = call(OP.matrix, 0, numbers(H));
      const n = numbers(H)[0] ** 0.5;
      return { values: v.slice(0, n), vectors: halves(v.slice(n)) };
    },
    evolve({ H, psi, t, hbar = 1 }) {
      const v = call(OP.matrix, 1, numbers(H), numbers(psi), hbar, xs(t));
      return typeof t === "number" ? halves(v) : parted(v, t.length);
    },
    kron: (A, B) => halves(call(OP.matrix, 2, numbers(A), numbers(B))),
    multiply: (A, B) => halves(call(OP.matrix, 3, numbers(A), numbers(B))),
    dagger: (A) => halves(call(OP.matrix, 4, numbers(A))),
    sum: (terms) => halves(call(OP.matrix, 5, terms.length, terms.map(([factor, A]) => [cplx(factor), numbers(A)]))),
  });

  // --- density matrices ---
  const listed = (v) => [typeof v === "number" ? 1 : v.length, xs(v)];
  const density = Object.freeze({
    pure: (psi) => halves(call(OP.density, 0, numbers(psi))),
    partialTrace: (rho, { dims, keep }) => halves(call(OP.density, 1, numbers(rho), listed(dims), listed(keep))),
    reduce: (psi, { dims, keep }) => halves(call(OP.density, 2, numbers(psi), listed(dims), listed(keep))),
    expect: (rho, A) => complexOne(call(OP.density, 3, numbers(rho), numbers(A))),
    purity: (rho) => one(OP.density, 4, numbers(rho)),
    entropy: (rho, { base = 2 } = {}) => one(OP.density, 5, numbers(rho), base),
    concurrence: (psi) => one(OP.density, 6, numbers(psi)),
  });

  // --- loss, heat and single runs ---
  const system = (H, jumps, hbar) => [hbar, numbers(H), jumps.length, Array.from(jumps, numbers)];
  const inOrder = (times) => {
    const t = Array.from(times, Number);
    if (!t.every((v, i) => Number.isFinite(v) && v >= (i ? t[i - 1] : 0))) throw new RangeError("times must be a list of times from 0 on that never go back");
    return t;
  };
  const drawn = (random) => {
    const v = random();
    if (!(v >= 0 && v < 1)) throw new RangeError(`random must give numbers from 0 up to but not 1, got ${v}`);
    return v;
  };
  const lindblad = Object.freeze({
    evolve: ({ H, jumps, rho, times, hbar = 1 }) => parted(call(OP.lindblad, 0, system(H, jumps, hbar), numbers(rho), inOrder(times)), times.length),
    steady: ({ H, jumps, hbar = 1 }) => halves(call(OP.lindblad, 1, system(H, jumps, hbar))),
    stepper({ H, jumps, dt, hbar = 1 }) {
      const all = system(H, jumps, hbar);
      call(OP.lindblad, 7, all, dt);
      return Object.freeze({ dt, step: (rho, steps = 1) => halves(call(OP.lindblad, 2, all, numbers(rho), dt, steps)) });
    },
    trajectory({ H, jumps, psi, times, random, hbar = 1 }) {
      const all = system(H, jumps, hbar);
      let at = halves(call(OP.lindblad, 3, all, numbers(psi)));
      let now = 0;
      const [states, clicks] = [[], []];
      const until = inOrder(times);
      let least = drawn(random);
      for (const t of until) {
        for (;;) {
          const v = call(OP.lindblad, 4, all, numbers(at), now, t, least);
          [now, at] = [v[1], halves(v.slice(2))];
          if (v[0] === 0) break;
          const after = call(OP.lindblad, 5, all, numbers(at), drawn(random));
          at = halves(after.slice(1));
          clicks.push({ t: now, jump: after[0] });
          least = drawn(random);
        }
        states.push(halves(call(OP.lindblad, 6, all, numbers(at), t)));
      }
      return { states, clicks };
    },
    monitor({ H, jumps, dt, efficiency = 1, drives = [], hbar = 1 }) {
      const eta = typeof efficiency === "number" ? new Array(jumps.length).fill(efficiency) : Array.from(efficiency);
      if (typeof efficiency === "number" && !(efficiency >= 0 && efficiency <= 1)) throw new RangeError(`efficiency must lie in [0, 1], got ${efficiency}`);
      const all = flatten([system(H, jumps, hbar), dt, eta.length, eta, drives.length, Array.from(drives, numbers)], []);
      const list = (v, size) => {
        const out = v === undefined || v === null ? new Array(size).fill(0) : typeof v === "number" ? [v] : Array.from(v);
        return [out.length, out];
      };
      call(OP.lindblad, 8, all);
      const count = jumps.length;
      return Object.freeze({
        dt,
        step(rho, { noise, drive }) {
          if (noise === undefined) throw new RangeError("step needs noise");
          const v = call(OP.lindblad, 9, all, numbers(rho), list(noise, count), list(drive, drives.length));
          return { state: halves(v.slice(count)), record: v.slice(0, count) };
        },
        follow(rho, { record, drive }) {
          if (record === undefined) throw new RangeError("follow needs a record");
          return halves(call(OP.lindblad, 10, all, numbers(rho), list(record, count), list(drive, drives.length)));
        },
      });
    },
  });

  // --- an oscillator that is watched and steered ---
  const spreadOf = ([xx, pp, xp]) => ({ xx, pp, xp });
  const gaussian = ([x, p, ...rest]) => ({ x, p, ...spreadOf(rest) });
  const number = (name, v) => {
    if (typeof v !== "number" || Number.isNaN(v)) throw new RangeError(`${name} must be a finite number, got ${v}`);
    return v;
  };
  const listOf = (state) => ["x", "p", "xx", "pp", "xp"].map((k) => number(k, state[k]));
  class WatchedOscillator {
    constructor({ strength, efficiency = 1, heating = 0, omega = 1, m = 1, hbar = 1 }) {
      this._p = Object.entries({ strength, efficiency, heating, omega, m, hbar }).map(([name, v]) => number(name, v));
      const v = this._ask(0);
      Object.assign(this, { strength, efficiency, heating, omega, m, hbar, variances: spreadOf(v), purity: v[3], floor: v[4] });
    }
    _ask(...parts) { return call(OP.feedback, this._p, ...parts); }
    thermal(nbar = 0) { return gaussian(this._ask(1, nbar)); }
    energy(state) { return this._ask(2, listOf(state))[0]; }
    stepper({ dt }) {
      this._ask(3, dt);
      return Object.freeze({
        dt,
        step: (state, { noise, force = 0 }) => {
          const v = this._ask(4, dt, listOf(state), number("noise", noise), number("force", force));
          return { state: gaussian(v.slice(0, 5)), record: v[5] };
        },
        follow: (state, { record, force = 0 }) => gaussian(this._ask(5, dt, listOf(state), number("record", record), number("force", force))),
      });
    }
    control({ gain, stiffness = null }) {
      const v = this._ask(6, number("gain", gain), stiffness === null ? NaN : number("stiffness", stiffness));
      return {
        gain: v[0], stiffness: v[1], wander: spreadOf(v.slice(2)), spread: spreadOf(v.slice(5)), energy: v[8],
        force: ({ x, p }) => -v[0] * number("p", p) - this.m * v[1] * number("x", x),
      };
    }
  }
  const feedback = Object.freeze({
    oscillator: (opts) => new WatchedOscillator(opts),
    filteredMoments({ omega, gain, bandwidth, noise, m = 1 }) {
      if (![omega, gain, bandwidth, noise, m].every(Number.isFinite)) throw new RangeError("filteredMoments needs finite numbers");
      const [xx, xv, xz, vv, vz, zz, potential, kinetic, total, inferred] = call(OP.filteredMoments, omega, gain, bandwidth, noise, m);
      return { xx, xv, xz, vv, vz, zz, potential, kinetic, total, inferred };
    },
  });

  // --- a flat quantum fluid ---
  const spots = (vortices) => [vortices.length, vortices.map(({ x, y, sign }) => [number("x", x), number("y", y), number("sign", sign)])];
  class Gas {
    constructor({ grid, g = 1, density = 1, m = 1, hbar = 1 }) {
      if (!(grid instanceof Grid2D)) throw new RangeError("fluid needs a Grid2D");
      this._p = [grid._hdr, g, density, m, hbar];
      const [mu, healing, speed, longestStep] = this._ask(3);
      Object.assign(this, { grid, g, density, m, hbar, mu, healing, speed, longestStep });
    }
    _ask(what, ...parts) { return call(OP.fluid, what, this._p, ...parts); }
    #field(name, f) {
      if (f.length !== this.grid.size) throw new RangeError(`${name} must have one value per grid point (${this.grid.size})`);
      return f;
    }
    #maybe(name, f) { return f ? [1, this.#field(name, f)] : [0]; }
    #psi(psi) { return complexParts(psi).map((f) => this.#field("psi", f)); }
    frequency(k) { return scalarOrArray(k, this._ask(4, xs(k))); }
    bogoliubov(k) {
      const at = xs(k);
      const modes = this._ask(14, at);
      const column = (i) => scalarOrArray(k, Float64Array.from(at, (_, j) => modes[3 * j + i]));
      return { u: column(0), v: column(1), structure: column(2) };
    }
    fastestFading(k, time) { return scalarOrArray(k, this._ask(5, time, xs(k))); }
    energy(psi, { V = null } = {}) { return this._ask(6, this.#maybe("V", V), ...this.#psi(psi))[0]; }
    motion(psi) {
      const [mass, px, py, vx, vy, kinetic, bulk, internal] = this._ask(15, ...this.#psi(psi));
      return { mass, px, py, vx, vy, kinetic, bulk, internal };
    }
    spectra(psi, { inside = null } = {}) { return this.#named(this._ask(7, this.#maybe("inside", inside), ...this.#psi(psi))); }
    spectraAt(psi, k, { inside = null } = {}) {
      const at = xs(k);
      return this.#named(this._ask(13, at.length, at, this.#maybe("inside", inside), ...this.#psi(psi)));
    }
    #named(v) {
      const n = v.length / 5;
      return Object.fromEntries(["k", "vortical", "sound", "pressure", "squeezed"].map((name, i) => [name, v.slice(i * n, (i + 1) * n)]));
    }
    vortices(psi, { inside = null } = {}) {
      const v = this._ask(8, this.#maybe("inside", inside), ...this.#psi(psi));
      return Array.from({ length: v.length / 3 }, (_, i) => ({ x: v[3 * i], y: v[3 * i + 1], sign: v[3 * i + 2] }));
    }
    flux(psi, scales, { V = null, loop = null } = {}) {
      const at = xs(scales);
      const v = this._ask(9, at.length, at, this.#maybe("V", V), this.#maybe("loop", loop), ...this.#psi(psi));
      return Object.fromEntries(["held", "up", "pressure", "beams", "loop"].map((name, i) => [name, Float64Array.from(at, (_, k) => v[5 * k + i])]));
    }
    loop({ rate, time, most = Infinity, delay = 0 }) {
      if (!Number.isInteger(delay) || delay < 0) throw new RangeError(`delay must be a whole number from 0, got ${delay}`);
      const { nx, ny, size, gx, gy } = this.grid;
      const wave = (j, n, dk) => (j < n / 2 ? j : j - n) * dk;
      const rates = new Float64Array(size - 1);
      for (let q = 1; q < size; q++) rates[q - 1] = typeof rate === "function" ? rate(Math.hypot(wave(Math.floor(q / ny), nx, gx.dk), wave(q % ny, ny, gy.dk))) : rate;
      const answer = (last, now) => this._ask(10, time, most, rates, last, now);
      answer(new Float64Array(size), new Float64Array(size)); // to check the arguments now rather than at the second look
      let last = null;
      const waiting = [];
      return Object.freeze({
        time, most, delay,
        look: (density) => {
          const now = Float64Array.from(this.#field("density", density));
          waiting.push(last ? answer(last, now) : new Float64Array(size));
          last = now;
          return waiting.length > delay ? waiting.shift() : new Float64Array(size);
        },
      });
    }
    imprint(psi, { vortices, side }) { return halves(this._ask(11, side, spots(vortices), ...this.#psi(psi))); }
    settle(psi, { V, time }) { return halves(this._ask(12, time, this.#field("V", V), ...this.#psi(psi))); }
  }
  function vortexLinks(what, before, after, { reach, period = null }) {
    if (period !== null && period.length !== 2) throw new RangeError("period needs two lengths");
    const v = call(OP.fluid, what, spots(before), spots(after), reach, period === null ? [0] : [1, period]);
    const n = before.length, m = n + after.length;
    const links = [];
    for (let at = m; at < v.length; at += 4) links.push({ i: v[at], j: v[at + 1], dx: v[at + 2], dy: v[at + 3] });
    return { links, before: Array.from(v.subarray(0, n)), after: Array.from(v.subarray(n, m)) };
  }
  const fluid = Object.freeze({
    gas: (opts) => new Gas(opts),
    flat({ a, omega, m = 1, hbar = 1 }) {
      const [thickness, strength, g] = call(OP.fluid, 0, a, omega, m, hbar);
      return { thickness, strength, g };
    },
    vortexPair({ x1, y1, x2, y2, circulation, t }) {
      if (![x1, y1, x2, y2, circulation, t].every(Number.isFinite)) throw new RangeError("a vortex pair needs six finite real numbers");
      const [a, b, c, d, distance, omega] = call(OP.fluid, 21, x1, y1, x2, y2, circulation, t);
      return { x1: a, y1: b, x2: c, y2: d, distance, omega };
    },
    dampedMode({ omega, rate, q, p, dt, steps }) {
      if (![omega, rate, q, p, dt].every(Number.isFinite) || !Number.isInteger(steps)) throw new RangeError("a damped mode needs finite inputs and a whole number of steps");
      const [endQ, endP, loss] = call(OP.fluid, 20, omega, rate, q, p, dt, steps);
      return { q: endQ, p: endP, loss };
    },
    box: ({ grid, side, height, edge = 1 }) => call(OP.fluid, 1, grid._hdr, side, height, edge),
    likeness: (vortices) => call(OP.fluid, 2, spots(vortices))[0],
    nextGap(short, long, preferLong) {
      for (const n of [short, long]) if (!Number.isInteger(n) || n < 0 || n >= 2 ** 32) throw new RangeError("gap counts must be unsigned 32-bit integers");
      if (typeof preferLong !== "boolean") throw new RangeError("preferLong must be a boolean");
      const [gap, a, b] = call(OP.fluid, 19, short, long, Number(preferLong));
      return { gap, short: a, long: b };
    },
    worldlines(phases, shape, { periodic = false } = {}) {
      if (shape?.length !== 3 || !Array.from(shape).every(Number.isSafeInteger)) throw new RangeError("shape needs three integer lengths");
      if (typeof periodic !== "boolean") throw new RangeError("periodic must be a boolean");
      if (phases?.length !== shape[0] * shape[1] * shape[2]) throw new RangeError("give one phase per vertex");
      for (const v of phases) if (typeof v !== "number") throw new RangeError("phases must be a flat list of numbers");
      const v = call(OP.fluid, 17, shape, Number(periodic), phases);
      let at = 2;
      const triples = (n) => Array.from({ length: n }, () => [v[at++], v[at++], v[at++]]);
      const ambiguous = triples(v[0]), masked = triples(v[1]), paths = [];
      while (at < v.length) paths.push(triples(v[at++]));
      return { paths, ambiguous, masked };
    },
    link: (before, after, options) => vortexLinks(16, before, after, options),
    nearest: (before, after, options) => vortexLinks(18, before, after, options),
  });

  // --- number states ---
  const cut = (v) => ({ ...halves(v.slice(1)), lost: v[0] });
  const fock = Object.freeze({
    beatWeight({ meanA, meanB, joint }) {
      if (![meanA, meanB, joint].every(Number.isFinite)) throw new RangeError("the number moments must be finite");
      const [weight, intensity, offset] = call(OP.fock, 6, meanA, meanB, joint);
      return { weight, intensity, offset };
    },
    lower: (size) => halves(call(OP.fock, 0, size)),
    poisson: (mean, n) => scalarOrArray(n, call(OP.fock, 1, mean, listed(n))),
    coherent: (alpha, size) => cut(call(OP.fock, 2, cplx(alpha), size)),
    modes: (sizes) => parted(call(OP.fock, 3, listed(sizes)), listed(sizes)[0]),
    beamSplitter: (psi, { sizes, theta, phase = 0 }) => cut(call(OP.fock, 4, theta, phase, listed(sizes), numbers(psi))),
    fermions: (modes) => parted(call(OP.fock, 5, modes), modes),
  });

  // --- an atom in a cavity ---
  class JaynesCummings {
    constructor({ g, delta = 0, hbar = 1 }) {
      Object.assign(this, { g, delta, hbar });
      this.rabi(0);
    }
    rabi(n) { return one(OP.cavity, 0, this.g, this.delta, this.hbar, n); }
    levels(n) { return Array.from(call(OP.cavity, 1, this.g, this.delta, this.hbar, n)); }
    excited(amplitudes, t) { return scalarOrArray(t, call(OP.cavity, 2, this.g, this.delta, this.hbar, numbers(amplitudes), xs(t))); }
  }
  const cavity = Object.freeze({ jaynesCummings: (opts) => new JaynesCummings(opts) });

  // --- atoms in six beams of light ---
  const three = (name, v) => {
    if (v?.length !== 3 || !Array.from(v).every(Number.isFinite)) throw new RangeError(`${name} must have three parts, all finite numbers, got ${v}`);
    return Array.from(v);
  };
  class LightTrap {
    #p;
    constructor({ detuning = NaN, saturation = NaN, gradient = 0, waist = Infinity, moment = 1, gamma = 1, k = 1, hbar = 1 }) {
      this.#p = [detuning, saturation, gradient, waist, moment, gamma, k, hbar];
      const [damping, stiffness, kT] = call(OP.cooling, 0, ...this.#p);
      Object.assign(this, { detuning, saturation, gradient, waist, moment, gamma, k, hbar, damping, stiffness, kT });
    }
    rates(position, velocity) { return Array.from(call(OP.cooling, 1, ...this.#p, three("position", position), three("velocity", velocity))); }
    force(position, velocity) { return Array.from(call(OP.cooling, 2, ...this.#p, three("position", position), three("velocity", velocity))); }
  }
  const cooling = Object.freeze({
    trap: (opts) => new LightTrap(opts),
    coldest({ saturation = 0, gamma = 1, hbar = 1 } = {}) {
      const [detuning, kT] = call(OP.cooling, 3, saturation, gamma, hbar);
      return { detuning, kT };
    },
  });

  // --- a few levels whose matrix changes ---
  const levels = Object.freeze({
    evolve({ H, psi, times, hbar = 1, start = 0, step = null }) {
      if (step !== null && !(step > 0)) throw new RangeError(`step must be positive, got ${step}`);
      const n = numbers(psi)[0];
      const one = Float64Array.from({ length: n * n }, (_, q) => (q % (n + 1) === 0 ? 1 : 0));
      let state = halves(call(OP.matrix, 1, numbers(one), numbers(psi), 1, 0)); // which checks it
      const first = call(OP.levels, 0, hbar, start, step ?? 0, Array.from(times));
      let [pace, nodes] = [first.slice(0, 4), Array.from(first.slice(4))];
      let from = start;
      return Array.from(times, (time) => {
        const until = time - from; // the pace counts from one of the times to the next
        pace[0] = 0;
        while (pace[0] < until) {
          const d = Math.min(pace[1], until - pace[0]);
          const v = call(OP.levels, 1, pace, until, hbar, numbers(state), nodes.map((s) => numbers(H(from + (pace[0] + d * s)))));
          pace = v.slice(1, 5);
          if (v[0]) state = halves(v.slice(5));
        }
        from = time;
        return { re: state.re.slice(), im: state.im.slice() };
      });
    },
    follow({ H, values }) {
      const places = Array.from(values);
      if (!places.length || !places.every(Number.isFinite)) throw new RangeError("values must be a list of finite numbers");
      const at = (x) => matrix.eigh(H(x));
      const given = ({ values: w, vectors: u }) => [w.length, w, u.re, u.im];
      const near = (a, b) => call(OP.levels, 3, a.values.length, a.values, b.values);
      const lineUp = (old, next, close) => {
        const v = call(OP.levels, 2, given(old), given(next), close);
        const n = next.values.length;
        return { sure: v[0] === 1, values: v.slice(1, n + 1), vectors: halves(v.slice(n + 1)) };
      };
      const go = (a, here, b, there, close) => {
        for (const ahead = [[b, there]]; ahead.length; ) {
          const [to, then] = ahead[ahead.length - 1];
          const next = lineUp(here, then, close);
          const middle = (a + to) / 2;
          if (next.sure || !(Math.min(a, to) < middle && middle < Math.max(a, to))) {
            [a, here] = [to, next];
            ahead.pop();
          } else ahead.push([middle, at(middle)]);
        }
        return here;
      };
      let here = at(places[0]);
      const [close, equal] = near(here, here);
      if (places.length > 1 && equal) here = lineUp(at(places[0] + 1e-4 * (places[1] - places[0])), here, close);
      const out = [here];
      for (let i = 1; i < places.length; i++) {
        const there = at(places[i]);
        out.push(go(places[i - 1], out[i - 1], places[i], there, near(out[i - 1], there)[0]));
      }
      return { values: out.map((v) => v.values), vectors: out.map((v) => v.vectors) };
    },
  });

  // --- perturbation theory ---
  class Series {
    constructor(levels, h, states) {
      const size = levels.length;
      Object.assign(this, { levels, h, states, order: h.length - 1 });
      this.energies = Float64Array.from(h, ({ re }) => levels.reduce((s, _, i) => s + re[i * (size + 1)], 0));
    }
    at(strength, { order = this.order } = {}) {
      const size = this.levels.length;
      const both = (list) => list.map(({ re, im }) => [re, im]);
      const v = call(OP.perturb, 1, strength, order, size, this.h.length, both(this.h), this.states[0].re.length, both(this.states));
      return { values: v.slice(0, size), vectors: halves(v.slice(size)) };
    }
  }
  const perturb = Object.freeze({
    expand(H0, V, { level, order = 2, within = 0 }) {
      const v = call(OP.perturb, 0, level, order, within, numbers(H0), numbers(V));
      const [size, orders] = [v[0], order + 1];
      const from = 1 + size;
      const to = from + 2 * size * size * orders;
      return new Series(Array.from(v.slice(1, from)), parted(v.slice(from, to), orders), parted(v.slice(to), orders));
    },
    mixing(H0, V, { level }) {
      const v = call(OP.perturb, 2, level, numbers(H0), numbers(V));
      const n = v.length / 4;
      return { levels: Array.from(v.slice(0, n)), amplitudes: halves(v.slice(n, 3 * n)), parts: v.slice(3 * n) };
    },
    radius(coefficients) {
      const [radius, angle, error] = call(OP.perturb, 3, xs(coefficients));
      return { radius, angle, error };
    },
  });

  // --- bosons on a few sites ---
  class Chain {
    constructor({ atoms, sites, J = 1, U = 0, ring = false, hbar = 1 }) {
      positiveInt({ atoms, sites });
      Object.assign(this, { atoms, sites, J, U, ring, hbar });
      this._p = [atoms, sites, J, U, ring ? 1 : 0, hbar];
      const all = Array.from(this._ask(1));
      this.states = Array.from({ length: all.length / sites }, (_, i) => all.slice(i * sites, (i + 1) * sites));
    }
    _ask(what, ...parts) { return call(OP.hubbard, what, this._p, ...parts); }
    ground() {
      const v = this._ask(2);
      return { energy: v[0], psi: v.slice(1) };
    }
    evolve(psi, t) {
      const v = this._ask(3, numbers(psi), xs(t));
      return typeof t === "number" ? halves(v) : parted(v, t.length);
    }
    numbers(psi) { return this._ask(4, numbers(psi)); }
    variance(psi) { return this._ask(5, numbers(psi)); }
    coherence(psi) { return halves(this._ask(6, numbers(psi))); }
    momentum(psi, k) { return scalarOrArray(k, this._ask(7, numbers(psi), xs(k))); }
  }
  const hubbard = Object.freeze({
    chain: (opts) => new Chain(opts),
    lobe: (mu, { filling = 1 } = {}) => scalarOrArray(mu, call(OP.hubbard, 0, filling, xs(mu))),
  });

  // --- errors carried through a calculation: f runs here, and where to ask it and what the answers say comes from the core ---
  const rowsOf = (v, long) => Array.from({ length: v.length / long }, (_, i) => v.slice(i * long, (i + 1) * long));
  const evenDraw = (random) => {
    const v = random();
    if (!(v >= 0 && v < 1)) throw new RangeError(`random must give numbers from 0 up to but not 1, got ${v}`);
    return v;
  };
  const uncertainty = Object.freeze({
    covariance(errors, correlation) {
      const n = errors.length;
      const rows = Array.from(correlation, (row) => Array.from(row));
      if (rows.length !== n || rows.some((row) => row.length !== n)) {
        throw new RangeError("correlation must be a square matrix, as large as errors is long, with 1 on its diagonal");
      }
      return rowsOf(call(OP.uncertainty, 0, n, Array.from(errors), rows), n);
    },
    propagate(f, values, errors, { method = "auto", tolerance = 0.1, samples = 2000, random = Math.random } = {}) {
      if (!["auto", "derivative", "sampling"].includes(method)) throw new RangeError(`method must be "auto", "derivative" or "sampling", got ${method}`);
      if (!(tolerance >= 0)) throw new RangeError(`tolerance must not be negative, got ${tolerance}`);
      if (!Number.isInteger(samples) || samples < 10) throw new RangeError(`samples must be a whole number from 10, got ${samples}`);
      const x = typeof values === "number" ? [values] : Array.from(values);
      const e = typeof errors === "number" ? [errors] : Array.from(errors);
      const n = x.length;
      const matrix = e.some((row) => typeof row !== "number");
      if (e.length !== n || (matrix && e.some((row) => row.length !== n))) {
        throw new RangeError("errors must hold one number for each value, or be their covariance matrix, as a list of rows");
      }
      const inputs = [n, x, matrix ? 1 : 0, matrix ? e.map((row) => Array.from(row)) : e];
      let count = null;
      const ask = (at) => {
        const got = f(...at);
        const list = typeof got === "number" ? [got] : ArrayBuffer.isView(got) || Array.isArray(got) ? Array.from(got) : [];
        if (list.length === 0 || !list.every((v) => typeof v === "number")) throw new RangeError("f must give a real number or a list of them");
        count ??= typeof got === "number" ? -1 : list.length;
        if (count !== (typeof got === "number" ? -1 : list.length)) throw new RangeError("f must give as many numbers each time");
        return list;
      };
      const finite = (at) => {
        const list = ask(at);
        if (!list.every(Number.isFinite)) throw new RangeError(`f gives ${list} at ${at}, which lies within the errors`);
        return list;
      };
      const plan = call(OP.uncertainty, method === "sampling" ? 5 : 1, inputs);
      const points = rowsOf(plan.slice(1), n);
      const centre = Float64Array.from(finite(points[0]));
      const q = centre.length;
      const list = (v) => (count === -1 ? v[0] : v);
      const square = (v) => (count === -1 ? v[0] : rowsOf(v, q));
      let told = { nonlinearity: null, linear: null, contributions: null };
      if (method !== "sampling") {
        const near = [Array.from(centre), ...points.slice(1, plan[0]).map(finite)];
        let far = [];
        try {
          far = points.slice(plan[0]).map(ask);
        } catch (error) {
          if (!(error instanceof RangeError)) throw error; // f does not accept what lies within the errors
        }
        const v = call(OP.uncertainty, 2, inputs, q, near.length, far.length === points.length - plan[0] ? 1 : 0, near, far);
        const [sigma, stray, share] = rowsOf(v.slice(0, 3 * q), q);
        const each = v.slice(3 * q, (3 + n) * q);
        const linear = share.every((s) => s <= tolerance);
        told = { nonlinearity: list(share), linear, contributions: count === -1 ? each : rowsOf(each, q) };
        if (linear || method === "derivative") {
          return {
            value: list(centre), sigma: list(sigma), low: list(centre.map((c, o) => c - sigma[o])), high: list(centre.map((c, o) => c + sigma[o])), mean: list(centre),
            method: "derivative", sigmaError: list(stray), ...told, covariance: square(v.slice((3 + n) * q)),
          };
        }
      }
      const draws = Float64Array.from({ length: 2 * Math.ceil((samples * n) / 2) }, () => evenDraw(random));
      const v = call(OP.uncertainty, 4, q, rowsOf(call(OP.uncertainty, 3, inputs, samples, draws), n).map(finite));
      const [mean, sigma, low, high, known] = rowsOf(v.slice(0, 5 * q), q).map(list);
      return { value: list(centre), sigma, low, high, mean, method: "sampling", sigmaError: known, ...told, covariance: square(v.slice(5 * q)) };
    },
  });

  // --- textbook conventions ---
  class FourierConvention {
    constructor(v) {
      [this.factor, this.scale, this.inverse, this.weight] = v;
    }
    _other(to, axis, phi) {
      const at = xs(axis);
      const whole = phi.re !== undefined;
      const [re, im] = whole ? [xs(phi.re), xs(phi.im)] : [xs(phi), at.map(() => 0)];
      const v = call(OP.conventions, 2, this.factor, this.scale, to, at.length, at, re, im);
      const out = complexOut(axis, v.slice(at.length));
      return [scalarOrArray(axis, v.slice(0, at.length)), whole ? out : out.re];
    }
    fromCore(k, phi) {
      const [q, out] = this._other(0, k, phi);
      return { q, phi: out };
    }
    toCore(q, phi) {
      const [k, out] = this._other(1, q, phi);
      return { k, phi: out };
    }
  }
  class PlacedInfiniteWell {
    constructor({ size, layout = "from_zero", m = 1, hbar = 1 }) {
      this._p = [3, size, text("layout", layout), m, hbar];
      const [left, right, shift] = this._ask(7);
      Object.assign(this, { core: new InfiniteWell({ L: right - left, m, hbar }), left, right, shift, lift: 0, m, hbar, nMin: 1 });
    }
    _ask(...parts) { return call(OP.conventions, this._p, ...parts); }
    k(n) { return this._ask(0, n)[0]; }
    energy(n) { return this._ask(1, n)[0]; }
    psi(n, x) { return scalarOrArray(x, this._ask(2, n, xs(x))); }
    meanX(n) { return this._ask(3, n)[0]; }
    sigmaX(n) { return this._ask(4, n)[0]; }
    sigmaP(n) { return this._ask(5, n)[0]; }
    xMatrix(i, j) { return this._ask(6, i, j)[0]; }
  }
  class PlacedFiniteWell {
    constructor({ V0, size, layout = "half_width", zero = "rim", m = 1, hbar = 1 }) {
      this._p = [4, V0, size, text("layout", layout), text("zero", zero), m, hbar];
      const [left, right, shift, lift, a, count] = this._ask(0);
      Object.assign(this, { core: new FiniteWell({ V0, a, m, hbar }), left, right, shift, lift, count, m, hbar, nMin: 1 });
    }
    _ask(...parts) { return call(OP.conventions, this._p, ...parts); }
    energy(n) { return this._ask(1, n)[0]; }
    psi(n, x) { return scalarOrArray(x, this._ask(2, n, xs(x))); }
  }
  const conventions = Object.freeze({
    convert: (value, quantity, source, target) =>
      scalarOrArray(value, call(OP.conventions, 0, text("quantity", quantity), text("source", source), text("target", target), xs(value))),
    fourier({ name = "symmetric", sign = -1, hbar = 1, factor = null, scale = null } = {}) {
      const own = (what, v) => {
        if (Number.isNaN(v)) throw new RangeError(`${what} must be a number, got ${v}`);
        return v ?? NaN;
      };
      return new FourierConvention(call(OP.conventions, 1, text("name", name), sign, hbar, own("factor", factor), own("scale", scale)));
    },
    infiniteWell: (opts) => new PlacedInfiniteWell(opts),
    finiteWell: (opts) => new PlacedFiniteWell(opts),
  });

  return Object.freeze({
    units,
    Grid,
    Grid2D,
    wells,
    scatter,
    packets,
    fourier,
    superpose,
    solve1d,
    solve2d,
    evolve1d,
    evolve2d,
    phaseSpace,
    hydrogen,
    qubit,
    bell,
    eraser,
    ghost,
    paths,
    hom,
    frames,
    lattice,
    grover,
    shor,
    ions,
    zeno,
    hbt,
    spin,
    condensate,
    fermi,
    teleport,
    bragg,
    matrix,
    density,
    lindblad,
    feedback,
    field,
    fluid,
    fock,
    cavity,
    cooling,
    levels,
    perturb,
    hubbard,
    uncertainty,
    conventions,
    version: "0.1.0",
    abi: ABI,
  });
}
