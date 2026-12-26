// A drawing of a cat as a wave: brightness is |ψ|² and hue the phase of ψ, so 2ⁿ by 2ⁿ pixels are a state of 2n qubits. It is worked out from a few
// curves, for any number of pixels, and not from a photograph.

const oval = (u, v, x, y, a, b, turn = 0) => {
  const [p, q] = [u - x, v - y];
  const [c, s] = [Math.cos(turn), Math.sin(turn)];
  return ((p * c + q * s) / a) ** 2 + ((q * c - p * s) / b) ** 2;
};
/** Whether a point is in the triangle a, b, c. */
const inside = (u, v, [a, b, c]) => {
  const side = ([x, y], [z, w]) => (z - x) * (v - y) - (w - y) * (u - x);
  const all = [side(a, b), side(b, c), side(c, a)];
  return all.every((d) => d >= 0) || all.every((d) => d <= 0);
};
/** How far a point is from a stretch between two points. */
const off = (u, v, [x, y], [z, w]) => {
  const [p, q] = [z - x, w - y];
  const along = Math.min(Math.max(((u - x) * p + (v - y) * q) / (p * p + q * q), 0), 1);
  return Math.hypot(u - x - along * p, v - y - along * q);
};
const TAIL = Array.from({ length: 25 }, (_, i) => {
  const s = i / 24;
  return [0.36 + 0.5 * Math.sin(2.1 * s) - 0.18 * s ** 4, -0.82 + 0.1 * s + 0.88 * s ** 1.7];
});
const FUR = 62; // degrees of phase, which are hues
const CREAM = 88;
const PINK = 5;
const GREEN = 150;
const [WHISKERS, STRIPE] = [0.5, 0.52];

/** What is at a point of the drawing, u to the right and v up, both from −1 to 1: [|ψ|, phase in degrees]. */
function at(u, v) {
  const m = Math.abs(u); // the face is its own mirror image
  if (oval(m, v, 0.17, 0.36, 0.105, 0.115) < 1) { // eyes
    if (oval(m, v, 0.165, 0.36, 0.042, 0.095) < 1) return [0, 0];
    return [1, GREEN];
  }
  if (oval(u, v, 0, 0.215, 0.055, 0.036) < 1) return [1, PINK];
  if (v < 0.19 && v > 0.09 && Math.abs(Math.hypot(m - 0.06, v - 0.175) - 0.062) < 0.017) return [0.12, PINK]; // mouth
  const head = oval(u, v, 0, 0.32, 0.45, 0.36) < 1;
  if (m > 0.2 && m < 0.72 && (off(m, v, [0.22, 0.2], [0.72, 0.27]) < 0.014 || off(m, v, [0.22, 0.155], [0.7, 0.1]) < 0.014)) return [head ? 0.25 : WHISKERS, CREAM];
  if (head) {
    if (oval(m, v, 0.085, 0.155, 0.13, 0.095) < 1) return [0.96, CREAM];
    if (v > 0.47 && (m < 0.03 || Math.abs(m - 0.11) < 0.026) && v < 0.68 - 0.6 * m) return [STRIPE, FUR];
    if (m > 0.31 && Math.abs(v - 0.31 - 0.2 * (m - 0.3)) < 0.022) return [STRIPE, FUR];
    return [0.86, FUR];
  }
  if (inside(m, v, [[0.13, 0.62], [0.4, 0.98], [0.45, 0.4]])) return inside(m, v, [[0.23, 0.64], [0.375, 0.87], [0.4, 0.55]]) ? [0.8, PINK] : [0.86, FUR];
  if (oval(m, v, 0.15, -0.9, 0.135, 0.075) < 1) return [m > 0.135 && m < 0.16 && v < -0.9 ? 0.4 : 0.96, CREAM];
  if (oval(u, v, 0, -0.22, 0.2, 0.32) < 1) return [0.96, CREAM];
  if (oval(u, v, 0, -0.5, 0.45, 0.47) < 1 || oval(m, v, 0.26, -0.72, 0.25, 0.24) < 1) {
    if (m > 0.25 && Math.abs(((v + 1.02 + 0.35 * m) % 0.2) - 0.1) < 0.028 && v > -0.75) return [STRIPE, FUR];
    if (m < 0.018 && v < -0.6) return [0.4, FUR];
    return [0.8, FUR];
  }
  let [near, where] = [1, 0];
  TAIL.forEach((p, i) => {
    if (!i) return;
    const d = off(u, v, TAIL[i - 1], p);
    if (d < near) [near, where] = [d, i / 24];
  });
  if (near < 0.095 - 0.02 * where) return where > 0.86 ? [0.96, CREAM] : [Math.floor(where * 9) % 2 ? STRIPE : 0.8, FUR];
  return [0, 0];
}

/** The amplitudes of `side` by `side` pixels, `side` a power of 2: row by row from the top, so the first half of the qubits count the rows. */
export function cat(side) {
  const [re, im] = [new Float64Array(side * side), new Float64Array(side * side)];
  const fine = 3; // points each way in a pixel
  let all = 0;
  for (let i = 0; i < side * side; i++) {
    const [x, y] = [i % side, Math.floor(i / side)];
    let [size, a, b] = [0, 0, 0];
    for (let k = 0; k < fine * fine; k++) {
      const [r, phase] = at((2 * (x + ((k % fine) + 0.5) / fine)) / side - 1, 1 - (2 * (y + (Math.floor(k / fine) + 0.5) / fine)) / side);
      size += (r * r) / (fine * fine);
      a += r * r * Math.cos((phase * Math.PI) / 180);
      b += r * r * Math.sin((phase * Math.PI) / 180);
    }
    const long = Math.hypot(a, b);
    if (!long) continue;
    re[i] = (Math.sqrt(size) * a) / long;
    im[i] = (Math.sqrt(size) * b) / long;
    all += size;
  }
  const by = 1 / Math.sqrt(all);
  for (let i = 0; i < re.length; i++) [re[i], im[i]] = [re[i] * by, im[i] * by];
  return { re, im };
}
