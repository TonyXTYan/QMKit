// Finds the vortices in a block of ψ: the threads on which it is nothing, and round which its phase runs through a whole turn. Exact, up to
// the block's own points: a thread passes through a little square of four neighbours if and only if the phase, followed round the square,
// does not come back to where it was. Knows only numbers.

/** Where in the square the thread passes: ψ between its corners is a + b u + c v + d u v, and both its parts are nothing there. */
function zero([a, b, c, d]) {
  // Corners in the order (0,0), (1,0), (1,1), (0,1). Three steps of Newton from the middle are plenty for a square this small.
  let [u, v] = [0.5, 0.5];
  const [p, q, r, s] = [0, 1].map((k) => [a[k], b[k] - a[k], d[k] - a[k], a[k] - b[k] + c[k] - d[k]]).reduce((x, y) => x.map((_, i) => [x[i], y[i]]));
  for (let i = 0; i < 3; i++) {
    const f = [0, 1].map((k) => p[k] + q[k] * u + r[k] * v + s[k] * u * v);
    const [fu, fv] = [[0, 1].map((k) => q[k] + s[k] * v), [0, 1].map((k) => r[k] + s[k] * u)];
    const det = fu[0] * fv[1] - fu[1] * fv[0];
    if (Math.abs(det) < 1e-12) break;
    u -= (f[0] * fv[1] - f[1] * fv[0]) / det;
    v -= (fu[0] * f[1] - fu[1] * f[0]) / det;
  }
  return [Math.min(Math.max(u, 0), 1), Math.min(Math.max(v, 0), 1)];
}
const EDGE = 3; // so many points round a square say whether there is gas
const turnOf = (a, b) => Math.atan2(a[0] * b[1] - a[1] * b[0], a[0] * b[0] + a[1] * b[1]);

export class Threads {
  /** Blocks of n × n × n points, re and im after each other, the first axis fastest. */
  constructor(n) {
    this.n = n;
    this.data = new Float32Array(2 * n ** 3);
    this.signs = new Uint8Array(n ** 3);
    this.passes = new Map(); // squares that a thread goes through: where, by the square's number
  }
  /**
   * Looks again at the squares that start in layers `from` to `to` of the last axis. `dense` is the |ψ|² that has to be all round a thread
   * for it to count: where there is no gas the phase is only noise.
   */
  look(from, to, dense) {
    const { n, data, passes, signs } = this;
    const edge = EDGE;
    const [low, high] = [Math.max(from, edge), Math.min(to, n - edge - 1)];
    // Both parts have to change sign among the four corners. Which signs a point has, in two bits, settles nearly all of them.
    for (let q = low * n * n; q < (high + 1) * n * n; q++) signs[q] = (data[2 * q] > 0 ? 1 : 0) | (data[2 * q + 1] > 0 ? 2 : 0);
    for (const id of passes.keys()) {
      const k = Math.floor(id / (3 * n * n));
      if (k >= low && k < high) passes.delete(id);
    }
    for (let k = low; k < high; k++) for (let j = edge; j < n - edge - 1; j++) {
      const start = (k * n + j) * n;
      for (let q = start + edge; q < start + n - edge - 1; q++) {
        const [a, x, y, z] = [signs[q], signs[q + 1], signs[q + n], signs[q + n * n]];
        if (a === x && a === y && a === z && a === signs[q + 1 + n] && a === signs[q + n + n * n] && a === signs[q + 1 + n * n]) continue;
        this.#corner(q, [q - start, j, k], dense);
      }
    }
  }
  /** The three squares that have their first corner at point q. */
  #corner(q, place, dense) {
    const { n, data, passes, signs } = this;
    const stride = [1, n, n * n];
    const size = (p) => data[2 * p] ** 2 + data[2 * p + 1] ** 2;
    const edge = EDGE;
    for (let axis = 0; axis < 3; axis++) {
      const [u, v] = [stride[(axis + 1) % 3], stride[(axis + 2) % 3]];
      const corners = [q, q + u, q + u + v, q + v];
      const bits = corners.map((c) => signs[c]);
      if (((bits[0] | bits[1] | bits[2] | bits[3]) ^ (bits[0] & bits[1] & bits[2] & bits[3])) !== 3) continue;
      const z = corners.map((c) => [data[2 * c], data[2 * c + 1]]);
      const whole = turnOf(z[0], z[1]) + turnOf(z[1], z[2]) + turnOf(z[2], z[3]) + turnOf(z[3], z[0]);
      if (Math.abs(whole) < 3 || size(q - edge * u) + size(q + edge * u) + size(q - edge * v) + size(q + edge * v) < 4 * dense) continue;
      const [a, b] = zero(z);
      const p = [...place];
      p[(axis + 1) % 3] += a;
      p[(axis + 2) % 3] += b;
      passes.set(3 * q + axis, p);
    }
  }
  /**
   * For a block that comes in slabs, each whole layers thick, the first layers first: looks at what the newest slab, from layer `from` on,
   * completes. Says what `find` finds once the last has come, and null before that, because half of one moment and half of another can
   * have a turn between them that neither has.
   */
  gather(from, layers, dense) {
    this.look(from - EDGE, from + layers - EDGE, dense); // a square needs to know its neighbours this far on
    return from + layers >= this.n ? this.find() : null;
  }
  /** The threads as short pieces [from, to], in points of the block, and how many threads there are of at least `long` pieces. */
  find(long = 4) {
    const { n, passes } = this;
    const stride = [1, n, n * n];
    const root = new Map();
    const top = (id) => {
      while (root.has(id)) id = root.get(id);
      return id;
    };
    const pieces = [];
    const seen = new Set();
    for (const id of passes.keys()) {
      const [q, axis] = [Math.floor(id / 3), id % 3];
      for (const cell of [q, q - stride[axis]]) { // the two little cubes on either side of the square
        if (seen.has(cell)) continue;
        seen.add(cell);
        const faces = [0, 1, 2].flatMap((a) => [3 * cell + a, 3 * (cell + stride[a]) + a]).filter((f) => passes.has(f));
        for (let i = 1; i < faces.length; i += 2) {
          pieces.push([passes.get(faces[i - 1]), passes.get(faces[i]), faces[i]]);
          const [a, b] = [top(faces[i - 1]), top(faces[i])];
          if (a !== b) root.set(a, b);
        }
      }
    }
    const lengths = new Map();
    for (const [, , f] of pieces) lengths.set(top(f), (lengths.get(top(f)) ?? 0) + 1);
    return { pieces: pieces.filter(([, , f]) => lengths.get(top(f)) >= long).map(([a, b]) => [a, b]), many: [...lengths.values()].filter((v) => v >= long).length };
  }
}
