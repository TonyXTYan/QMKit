// The floor of the Noether lab, seen from above at a slant: its height comes from the Lagrangian on the sheet. With it the ball, what it keeps drawn into the picture, and a copy of
// the floor that a hand turns, shifts or looks at later.

import { SANS, disc, polyline } from "../kit/draw.js";
import { EDGE, FLOORS, WIDTH, between, floorAt, lawIn } from "./noether.js";

const { PI, abs, atan2, cos, floor: down, hypot, max, min, round, sin } = Math;
const TILT = 0.92; // radians above the floor that it is seen from
const HIGH = 0.3; // metres drawn for a joule
const LINES = 0.25; // joules from one level line to the next
const HALF = 3.1; // half the length of the valley that shows

/** Where a point of the floor is in the picture, with its scale. */
export function camera([x, whole, w, tall], frame) {
  const over = tall > 150 ? 36 : 0; // for the words above it
  const [y, h] = [whole + over, tall - over];
  const bowl = frame.floor === "bowl";
  const [wide, deep] = bowl ? [2 * EDGE.bowl, 2 * EDGE.bowl * sin(TILT) + 0.9] : [2 * HALF, 2 * EDGE.valley * sin(TILT) + 1.2];
  const s = min(w / wide, h / deep) * 0.97;
  const [cx, cy] = [x + w / 2, y + h / 2 + (bowl ? 0.38 : 0.2) * s];
  const along = bowl ? 0 : frame.ball.x; // the valley goes by under the ball
  return { s, cx, cy, along, to: (u, v, z) => [cx + (u - along) * s, cy - (v * sin(TILT) + z * HIGH * cos(TILT)) * s] };
}

const MESH = { bowl: [15, 60], valley: [62, 16] };
/** The corners of the floor's patches, with their heights: rows of `n`, and whether each row closes on itself. */
function mesh(frame, change) {
  const height = floorAt(frame, change);
  const [a, b] = MESH[frame.floor];
  const out = [];
  if (frame.floor === "bowl") {
    for (let i = 0; i <= a; i++) for (let j = 0; j <= b; j++) {
      const [r, φ] = [(EDGE.bowl * i) / a, (2 * PI * j) / b];
      out.push([r * cos(φ), r * sin(φ), height(r, φ)]);
    }
  } else {
    // The corners stay with the floor, so that nothing swims while it goes by.
    const gap = (2 * HALF) / a;
    const [from, to] = [frame.ball.x - HALF, frame.ball.x + HALF];
    for (let i = 0; i <= a + 1; i++) for (let j = 0; j <= b; j++) {
      const [x, y] = [between((down(from / gap) + i) * gap, from, to), EDGE.valley * ((2 * j) / b - 1)];
      out.push([x, y, height(x, y)]);
    }
  }
  return { points: out, a: frame.floor === "bowl" ? a : a + 1, b };
}
/** Lines of equal height through a mesh, as pairs of points. `level(p)` is what is equal along them. */
function contours({ points, a, b }, levels, level = (p) => p[2]) {
  const values = points.map(level);
  return levels.map((v) => {
    const out = [];
    for (let i = 0; i < a; i++) for (let j = 0; j < b; j++) {
      const q = [i * (b + 1) + j, i * (b + 1) + j + 1, (i + 1) * (b + 1) + j + 1, (i + 1) * (b + 1) + j];
      const cuts = [];
      for (let k = 0; k < 4; k++) {
        const [p0, p1] = [q[k], q[(k + 1) % 4]];
        const [v0, v1] = [values[p0] - v, values[p1] - v];
        if (v0 < 0 === v1 < 0) continue;
        const s = v0 / (v0 - v1);
        cuts.push(points[p0].map((c, d) => c + s * (points[p1][d] - c)));
      }
      for (let k = 0; k + 1 < cuts.length; k += 2) out.push([cuts[k], cuts[k + 1]]);
    }
    return out;
  });
}
function strokes(c, to, pairs, style, width) {
  if (!pairs.length) return;
  c.beginPath();
  for (const [p, q] of pairs) {
    c.moveTo(...to(...p));
    c.lineTo(...to(...q));
  }
  c.strokeStyle = style;
  c.lineWidth = width;
  c.stroke();
}
const ladder = (points) => {
  let [lo, hi] = [Infinity, -Infinity];
  for (const [, , z] of points) [lo, hi] = [min(lo, z), max(hi, z)];
  const out = [];
  for (let k = Math.ceil((lo + 0.03) / LINES); k * LINES < hi - 0.01; k++) out.push(k * LINES + 1e-7);
  return out;
};
function edge(c, frame, to, height, style, width) {
  const n = 90;
  const lines = [];
  if (frame.floor === "bowl") lines.push(Array.from({ length: n + 1 }, (_, i) => [EDGE.bowl * cos((2 * PI * i) / n), EDGE.bowl * sin((2 * PI * i) / n), height(EDGE.bowl, (2 * PI * i) / n)]));
  else for (const y of [-EDGE.valley, EDGE.valley]) lines.push(Array.from({ length: n + 1 }, (_, i) => [frame.ball.x - HALF + (2 * HALF * i) / n, y, 0]).map(([x, v]) => [x, v, height(x, v)]));
  for (const line of lines) polyline(c, line.map((p) => to(...p)), style, width);
}

/** What a drag of `by` means: how far the copy of the floor is moved, and how much later it is seen. */
export function changeOf(frame, symmetry, by) {
  const which = lawIn(symmetry);
  if (which === "move") return { moved: by, later: 0 };
  if (which === "wait") return { moved: 0, later: by };
  const rate = frame.now[FLOORS[frame.floor].rate];
  return rate ? { moved: by, later: -by / rate } : { moved: 0, later: by }; // moved on, and looked at earlier by as much as the pattern needs for that way
}
/** How a drag from `a` to `b` changes `by`: along the floor, round its middle, or a second for each metre. */
export function dragged(frame, view, symmetry, a, b) {
  const which = lawIn(symmetry);
  const turns = which !== "wait" && frame.floor === "bowl" && !(which === "both" && !frame.now.Ω);
  if (!turns) return (b.x - a.x) / view.s;
  const angle = (p) => atan2(-(p.y - view.cy) / sin(TILT), p.x - view.cx);
  const d = angle(b) - angle(a);
  return d - 2 * PI * round(d / (2 * PI));
}
const place = ({ floor, ball }) => (floor === "bowl" ? [hypot(ball.x, ball.y), atan2(ball.y, ball.x)] : [ball.x, ball.y]);

/** What to say about the copy of the floor: whether it looks the same, and how much higher it is under the ball. */
export function compare(frame, symmetry, by) {
  const change = changeOf(frame, symmetry, by);
  const [was, is] = [floorAt(frame), floorAt(frame, change)];
  let most = 0;
  for (let i = 0; i < 24; i++) for (let j = 0; j < 6; j++) {
    const p = frame.floor === "bowl" ? [EDGE.bowl * ((j + 1) / 6), (2 * PI * i) / 24] : [frame.ball.x + HALF * (i / 12 - 1), EDGE.valley * (j / 2.5 - 1)];
    most = max(most, abs(is(...p) - was(...p)));
  }
  const kept = frame.seen.laws[lawIn(symmetry)].kept.is;
  const here = is(...place(frame)) - was(...place(frame));
  const degrees = (v) => `${v < 0 ? "−" : ""}${abs((v * 180) / PI).toFixed(0)}°`;
  const metres = (v) => `${v < 0 ? "−" : ""}${abs(v).toFixed(2)} m`;
  const did = [
    change.moved ? (frame.floor === "bowl" ? `Turned by ${degrees(change.moved)}` : `Shifted by ${metres(change.moved)}`) : "",
    change.later ? `${change.moved ? "seen " : "Seen "}${abs(change.later).toFixed(1)} s ${change.later > 0 ? "later" : "earlier"}` : "",
  ].filter(Boolean).join(", ");
  return { change, kept, here, did, same: most < 0.02 };
}

/** Draws it all into `box`. `by` is how far a hand has dragged the copy, or null. */
export function drawFloor(c, box, theme, { frame, symmetry, by = null, idle = false }) {
  const view = camera(box, frame);
  const { to } = view;
  const { ball, floor } = frame;
  const [keep, broke] = theme.apart;
  const which = lawIn(symmetry);
  const bowl = floor === "bowl";
  const height = floorAt(frame);
  const it = mesh(frame);
  const { points, a, b } = it;

  // The patches, each as grey as it leans to the light, the far ones first
  const patches = [];
  for (let i = 0; i < a; i++) for (let j = 0; j < b; j++) {
    const q = [i * (b + 1) + j, i * (b + 1) + j + 1, (i + 1) * (b + 1) + j + 1, (i + 1) * (b + 1) + j].map((k) => points[k]);
    const [u, v] = [[0, 1, 2].map((d) => q[2][d] - q[0][d]), [0, 1, 2].map((d) => q[3][d] - q[1][d])];
    const n = [u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0]];
    const long = hypot(...n);
    if (long < 1e-9) continue;
    const up = n[2] < 0 ? -1 : 1;
    patches.push([q[0][1] + q[2][1], q, max(0, (up * (-0.45 * n[0] + 0.5 * n[1] + 0.74 * n[2])) / long)]);
  }
  patches.sort((p, q) => q[0] - p[0]);
  for (const [, q, light] of patches) {
    const s = theme.light ? 0.03 + 0.2 * (1 - light) : 0.05 + 0.17 * light;
    c.fillStyle = c.strokeStyle = `rgb(${[0, 1, 2].map((k) => round(theme.tone(k, s))).join(" ")})`;
    c.beginPath();
    q.forEach((p, k) => c[k ? "lineTo" : "moveTo"](...to(...p)));
    c.closePath();
    c.fill();
    c.lineWidth = 0.8;
    c.stroke();
  }
  const faint = by === null ? 1 : 0.6;
  strokes(c, to, contours(it, ladder(points)).flat(), theme.veil(0.3 * faint), 1);
  edge(c, frame, to, height, theme.veil(0.75 * faint), 1.5);
  if (!bowl) { // metres along the edge, or nobody could tell that a smooth valley goes by
    c.font = `11px ${SANS}`;
    c.textAlign = "center";
    c.fillStyle = theme.soft;
    for (let x = Math.ceil(ball.x - HALF + 0.05); x < ball.x + HALF - 0.05; x++) {
      const p = to(x, -EDGE.valley, height(x, -EDGE.valley));
      polyline(c, [p, [p[0], p[1] + 6]], theme.rule, 1);
      c.fillText(String(x).replace("-", "−"), p[0], p[1] + 18);
    }
  }

  const on = (x, y) => to(x, y, bowl ? height(hypot(x, y), atan2(y, x)) : height(x, y));
  const { history } = frame;
  const size = history.length / WIDTH;
  const trail = [];
  for (let i = size - 1; i >= 0 && frame.t - history[i * WIDTH] < 9; i--) {
    if (Number.isNaN(history[i * WIDTH])) break;
    trail.push([history[i * WIDTH + 4], history[i * WIDTH + 5], frame.t - history[i * WIDTH]]);
  }
  const inside = ([x, y]) => (bowl ? hypot(x, y) < EDGE.bowl + 0.05 : abs(x - ball.x) < HALF);

  if (which === "move" && bowl && by === null) { // equal areas in equal times
    const swept = trail.filter(([, , ago]) => ago < 0.7);
    if (swept.length > 2) {
      c.beginPath();
      c.moveTo(...on(0, 0));
      c.lineTo(...on(ball.x, ball.y));
      for (const [x, y] of swept) c.lineTo(...on(x, y));
      c.closePath();
      c.globalAlpha = 0.3;
      c.fillStyle = keep;
      c.fill();
      c.globalAlpha = 1;
    }
  }
  if (which !== "move" && by === null) { // where the ball would have no motion left, which it cannot pass
    const rate = which === "both" ? frame.now[FLOORS[floor].rate] : 0;
    const q = frame.quantity[which];
    const wall = contours(it, [q], ([x, y, z]) => z - 0.5 * rate * rate * (bowl ? x * x + y * y : 1));
    strokes(c, to, wall.flat(), keep, 2);
  }
  for (let i = 1; i < trail.length; i++) {
    if (!inside(trail[i])) continue;
    polyline(c, [on(...trail[i - 1]), on(...trail[i])], theme.veil(0.75 * (1 - trail[i][2] / 9) + 0.02), 2);
  }
  const at = on(ball.x, ball.y);
  if (which === "move" && !bowl && by === null) arrow(c, at, [at[0] + 0.55 * ball.vx * view.s, at[1]], keep);

  if (by !== null) {
    const { change, did, same, here, kept } = compare(frame, symmetry, by);
    const copy = mesh(frame, change);
    const colour = same ? keep : broke;
    strokes(c, to, contours(copy, ladder(copy.points)).flat(), colour, 1.4);
    edge(c, frame, to, floorAt(frame, change), colour, 2);
    if (change.moved) handle(c, frame, to, floorAt(frame, change), change.moved, colour);
    const higher = `${abs(here).toFixed(2)} J ${here > 0 ? "higher" : "lower"} under the ball`;
    words(c, box, [did, same ? (kept ? "Nothing to be seen: it is a symmetry" : "Alike at just this step. Noether needs any step") : `Not the same floor: ${higher}`], colour, theme);
  } else if (idle && box[3] > 150) words(c, box, ["", { turn: "Drag the floor round", shift: "Drag the floor along", wait: "Drag sideways to look later", both: "Drag the floor on" }[symmetry]], theme.soft, theme);
  disc(c, at[0], at[1] - 0.05 * view.s, 0.1 * view.s + 1, theme.strong, theme.paper, 1.5);
  return view;
}
function words(c, [x, y, w], [first, second], colour, theme) {
  c.textAlign = "center";
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.ink;
  if (first) c.fillText(first, x + w / 2, y + 13);
  c.fillStyle = colour;
  c.fillText(second, x + w / 2, first ? y + 30 : y + 13);
}
/** A peg on the edge of the copy that shows how far it has come. */
function handle(c, frame, to, height, moved, colour) {
  if (frame.floor === "bowl") {
    const [r, φ] = [EDGE.bowl, moved - PI / 2];
    const p = to(r * cos(φ), r * sin(φ), height(r, φ));
    return disc(c, ...p, 6, colour);
  }
  const x = frame.ball.x + moved - 1.2;
  if (abs(moved - 1.2) > HALF) return undefined;
  const line = Array.from({ length: 13 }, (_, i) => [x, EDGE.valley * (i / 6 - 1)]).map(([u, v]) => to(u, v, height(u, v)));
  polyline(c, line, colour, 1.5, [4, 4]);
  return disc(c, ...line[0], 6, colour);
}
function arrow(c, [x, y], [u, v], colour) {
  const s = u < x ? -1 : 1;
  if (abs(u - x) < 3) return;
  polyline(c, [[x, y], [u - 7 * s, v]], colour, 3.5);
  c.beginPath();
  c.moveTo(u, v);
  c.lineTo(u - 11 * s, v - 6);
  c.lineTo(u - 11 * s, v + 6);
  c.closePath();
  c.fillStyle = colour;
  c.fill();
}
