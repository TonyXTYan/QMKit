// The passes of js/fluid.js in Rust, as WebAssembly: rust/qmkit-rows. They give the same numbers to the last bit, in less than half the time.
//
//     import { Fluid } from "./js/fluid.js";
//     import { rowsFrom } from "./js/fluid-rust.js";
//     const rows = await rowsFrom(bytes);             // of rows-simd.wasm, which tools/build_wasm.sh makes
//     const gas = new Fluid({ n: 256, rows: rows(256) });

const PAGE = 65536;

/**
 * For one fluid on n × n points. Its fields lie in the module's memory, so that nothing is copied. The memory is made as large as it will ever be at the start,
 * because growing would take the page's views of it away. What finds no more room in it is an array like any other, and is copied in and out.
 */
class Rows {
  #x;
  #next;
  #end;
  #spare;
  #plans = new Map();
  constructor(module, n) {
    const x = (this.#x = new WebAssembly.Instance(module, {}).exports);
    const size = n * n;
    // ψ, three spare fields, V and the turn of each wave; two fields on twice as many points each way, for spectra; tables for these three sizes.
    const need = 8 * (11 * size + 8 * size + 2 * (n / 2 + n + 2 * n));
    this.#next = x.free();
    x.memory.grow(Math.ceil(need / PAGE));
    this.#end = this.#next + need;
    this.#spare = [0, 1].map(() => this.#take(4 * size));
    for (const m of [n / 2, n, 2 * n]) {
      const [cos, sin] = [this.#take(m), this.#take(m)];
      for (let k = 0; k < m; k++) [cos[k], sin[k]] = [Math.cos((2 * Math.PI * k) / m), -Math.sin((2 * Math.PI * k) / m)];
      this.#plans.set(m, [cos.byteOffset, sin.byteOffset]);
    }
  }
  #take(length) {
    if (this.#next + 8 * length > this.#end) return null;
    const a = new Float64Array(this.#x.memory.buffer, this.#next, length);
    this.#next += 8 * length;
    return a;
  }
  room(length) {
    return this.#take(length) ?? new Float64Array(length);
  }
  /** Calls `f` with the addresses of both parts of a field. */
  #with({ re, im }, f) {
    const { buffer } = this.#x.memory;
    const parts = [re, im];
    const there = parts.map((a, i) => {
      if (a.buffer === buffer) return a;
      const b = this.#spare[i].subarray(0, a.length);
      b.set(a);
      return b;
    });
    f(there[0].byteOffset, there[1].byteOffset, re.length);
    parts.forEach((a, i) => a !== there[i] && a.set(there[i]));
  }
  forward(z, n, wide = n) {
    this.#with(z, (re, im) => this.#x.forward(re, im, n, ...this.#plans.get(n), wide));
  }
  inverse(z, n, wide = n) {
    this.#with(z, (re, im) => this.#x.inverse(re, im, n, ...this.#plans.get(n), wide));
  }
  turn(z, { c, s }) {
    this.#with(z, (re, im, size) => this.#x.turn(re, im, c.byteOffset, s.byteOffset, size));
  }
  kick(z, V, by, rub) {
    this.#with(z, (re, im, size) => this.#x.kick(re, im, V.byteOffset, size, by, rub));
  }
}

/** `rows(n)` for a fluid on n × n points, out of the module's bytes, or a promise of them, and `rows.open()` for the module by itself, which can do other sums too. Fails where there is no WebAssembly with SIMD. */
export async function rowsFrom(bytes) {
  const module = await WebAssembly.compile(await bytes);
  return Object.assign((n) => new Rows(module, n), { open: () => new WebAssembly.Instance(module, {}).exports });
}
