// Vectors as [x, y, z], turns as quaternions [x, y, z, w], and matrices as 16 numbers, column by column. Metres, with y up, as WebXR has them.

export const add = (a, b) => [a[0] + b[0], a[1] + b[1], a[2] + b[2]];
export const sub = (a, b) => [a[0] - b[0], a[1] - b[1], a[2] - b[2]];
export const times = (a, s) => [a[0] * s, a[1] * s, a[2] * s];
export const dot = (a, b) => a[0] * b[0] + a[1] * b[1] + a[2] * b[2];
export const cross = (a, b) => [a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0]];
export const length = (a) => Math.hypot(a[0], a[1], a[2]);
export const unit = (a) => times(a, 1 / (length(a) || 1));
export const clamp = (v, low, high) => Math.min(Math.max(v, low), high);
export const mixed = (a, b, s) => a.map((v, i) => v + (b[i] - v) * s);
/** How far `now` gets towards `goal` in `dt` seconds, if it covers all but 1/e of what is left every `lag` seconds. */
export const ease = (now, goal, dt, lag) => goal + (now - goal) * Math.exp(-dt / lag);

export const STILL = [0, 0, 0, 1];
export function turnAbout(axis, angle) {
  const s = Math.sin(angle / 2);
  return [axis[0] * s, axis[1] * s, axis[2] * s, Math.cos(angle / 2)];
}
/** First b, then a. */
export function after(a, b) {
  const q = [
    a[3] * b[0] + a[0] * b[3] + a[1] * b[2] - a[2] * b[1],
    a[3] * b[1] - a[0] * b[2] + a[1] * b[3] + a[2] * b[0],
    a[3] * b[2] + a[0] * b[1] - a[1] * b[0] + a[2] * b[3],
    a[3] * b[3] - a[0] * b[0] - a[1] * b[1] - a[2] * b[2],
  ];
  const n = Math.hypot(...q);
  return q.map((v) => v / n);
}
/** The shortest turn that takes the direction a to the direction b. */
export function fromTo(a, b) {
  const [p, q] = [unit(a), unit(b)];
  const w = 1 + dot(p, q);
  if (w < 1e-6) return STILL; // straight back: no turn is the shortest, so make none
  const v = cross(p, q);
  const n = Math.hypot(...v, w);
  return [v[0] / n, v[1] / n, v[2] / n, w / n];
}
export function turned(q, v) {
  const u = [q[0], q[1], q[2]];
  const t = times(cross(u, v), 2);
  return add(add(v, times(t, q[3])), cross(u, t));
}
export const back = (q) => [-q[0], -q[1], -q[2], q[3]];

/** Scale, then turn, then move. */
export function place(at, q = STILL, scale = 1) {
  const [x, y, z] = [[1, 0, 0], [0, 1, 0], [0, 0, 1]].map((v, i) => times(turned(q, v), Array.isArray(scale) ? scale[i] : scale));
  return new Float32Array([...x, 0, ...y, 0, ...z, 0, ...at, 1]);
}
export function product(a, b) {
  const out = new Float32Array(16);
  for (let c = 0; c < 4; c++) for (let r = 0; r < 4; r++) for (let k = 0; k < 4; k++) out[4 * c + r] += a[4 * k + r] * b[4 * c + k];
  return out;
}
export const point = (m, [x, y, z]) => [0, 1, 2].map((r) => m[r] * x + m[4 + r] * y + m[8 + r] * z + m[12 + r]);
export const direction = (m, [x, y, z]) => [0, 1, 2].map((r) => m[r] * x + m[4 + r] * y + m[8 + r] * z);
/** Of a matrix that only scales, turns and moves. */
export function inverse(m) {
  const axes = [0, 1, 2].map((c) => [m[4 * c], m[4 * c + 1], m[4 * c + 2]]);
  const rows = axes.map((a) => times(a, 1 / dot(a, a)));
  const at = [m[12], m[13], m[14]];
  const out = new Float32Array(16);
  rows.forEach((row, r) => {
    for (let c = 0; c < 3; c++) out[4 * c + r] = row[c];
    out[12 + r] = -dot(row, at);
  });
  out[15] = 1;
  return out;
}
export function perspective(fov, aspect, near = 0.05, far = 60) {
  const f = 1 / Math.tan(fov / 2);
  return new Float32Array([f / aspect, 0, 0, 0, 0, f, 0, 0, 0, 0, (far + near) / (near - far), -1, 0, 0, (2 * far * near) / (near - far), 0]);
}
/** A turn about the upright axis so that what faced +z faces `towards`, seen from above. */
export const facing = (towards) => turnAbout([0, 1, 0], Math.atan2(towards[0], towards[2]));
