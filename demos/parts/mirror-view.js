// The picture of the mirror in the Standard Model lab: something real on the left, its image on the right, and under both how often it happens. handedness.js has the numbers.

import { disc, polyline } from "../kit/draw.js";
import { kindOf } from "./standard-model.js";
import { lettered, letters } from "./diagram-picture.js";
import { calling, cosineAt, leftHalf } from "./handedness.js";
import { NAMES, room, words } from "./standard-model-view.js";

const { PI, abs, cos, floor, hypot, max, min, sin, sqrt } = Math;
const FORCES = { A: ["photon", "γ"], g: ["gluon", "g"], Z: ["Z", "Z"], W: ["W", "W"] };
const codeOf = (f, side) => (side === "matter" ? f : `${f}~`);
export const percent = (v) => (v > 0 && v < 0.0995 ? `${+(100 * v).toPrecision(2)}%` : v < 1 && v > 0.995 ? `${(100 * v).toFixed(1)}%` : `${Math.round(100 * v)}%`);

/** An arrow with a head, from one point to another. */
function arrow(c, [x0, y0], [x1, y1], colour, width = 2, head = 9) {
  const l = hypot(x1 - x0, y1 - y0);
  if (l < 1) return;
  const [a, b] = [(x1 - x0) / l, (y1 - y0) / l];
  polyline(c, [[x0, y0], [x1 - 0.6 * head * a, y1 - 0.6 * head * b]], colour, width);
  c.beginPath();
  c.moveTo(x1, y1);
  c.lineTo(x1 - head * a - 0.45 * head * b, y1 - head * b + 0.45 * head * a);
  c.lineTo(x1 - head * a + 0.45 * head * b, y1 - head * b - 0.45 * head * a);
  c.fillStyle = colour;
  c.fill();
}
/**
 * A ring about the upright axis, with three heads that go round: what spins. `turn` is +1 if the spin points up. Then the near side of the ring goes to the right, as the thumb of a
 * right hand has it. `half` draws the far side alone (0) or the near one (1), so that something can stand inside.
 */
function ring(c, x, y, r, turn, phase, colour, half, { size = 1 } = {}) {
  const flat = 0.3;
  const at = (a) => [x + r * sin(a), y + flat * r * cos(a)]; // a = 0 is nearest to the eye
  const from = half ? -PI / 2 : PI / 2;
  polyline(c, Array.from({ length: 25 }, (_, i) => at(from + (PI * i) / 24)), colour, (half ? 2 : 1.2) * size);
  for (let k = 0; k < 3; k++) {
    const a = turn * (phase + (2 * PI * k) / 3);
    if ((cos(a) > 0) !== Boolean(half)) continue;
    const [p, q] = [at(a - 0.16 * turn), at(a + 0.16 * turn)];
    arrow(c, p, q, colour, 0.1, max(7, 0.28 * r) * size * (half ? 1 : 0.75));
  }
}

/** Where things stand: the two halves, each [x, y, w, h], and the mirror between them. */
export function mirrorPlaces(state) {
  const [x, y, w, h] = room(state);
  const gap = w < 560 ? 14 : 34;
  const each = (w - gap - 16) / 2;
  return { halves: [[x + 8, y, each, h], [x + 8 + each + gap, y, each, h]], middle: x + w / 2, y, h, small: h < 300, narrow: each < 230 };
}

/** One particle on its way up, over and over, with its spin round it. */
function flier(c, [x, y, w, h], { code, turn, there, out }, theme, t) {
  const r = min(0.26 * w, 0.2 * h, 62);
  const colour = there ? theme.ink : theme.rule;
  const [low, high] = [y + h - r * 0.5 - 6, y + r * 0.6 + 16];
  const u = (0.24 * t + 0.42) % 1;
  const at = low + u * (high - low);
  const mid = x + w / 2;
  polyline(c, [[mid, low + 6], [mid, high - 12]], theme.line, 1, [3, 5]);
  c.save();
  c.globalAlpha = min(1, 7 * u, 7 * (1 - u));
  ring(c, mid, at, r, turn, 2.6 * t, there ? theme.soft : theme.rule, 0);
  if (there) disc(c, mid, at, 0.42 * r, theme.paper, colour, 2);
  else {
    c.setLineDash([3, 4]);
    disc(c, mid, at, 0.42 * r, theme.paper, theme.rule, 1.2);
    c.setLineDash([]);
  }
  arrow(c, [mid, at - 0.42 * r - 3], [mid, at - 0.42 * r - 3 - max(16, 0.55 * r)], colour, 2);
  lettered(c, letters(code), mid, at, { size: max(13, 0.42 * r), colour: there ? theme.strong : theme.soft });
  ring(c, mid, at, r, turn, 2.6 * t, there ? theme.ink : theme.rule, 1);
  // The arrow of the spin, on the side away from the mirror
  const s = mid + out * (r + 16);
  const long = 0.5 * r;
  if (there) arrow(c, [s, at + turn * long], [s, at - turn * long], theme.soft, 2, 8);
  if (there && w > 250) {
    words(c, "spin", s + out * 9, at + 4, theme.soft, { size: 12, align: out < 0 ? "right" : "left" });
    words(c, "flight", mid + out * 9, at - 0.42 * r - 3 - 0.4 * max(16, 0.55 * r), theme.soft, { size: 12, align: out < 0 ? "right" : "left" });
  }
  c.restore();
}

const R2 = [0.7548776662466927, 0.5698402909980532]; // steps that spread points evenly over a square
/** Something with a spin that falls apart. Electrons fly out as `lean` has it, and the shape behind them is how nature does it for this spin. `mirror` turns left and right over. */
function decay(c, [x, y, w, h], { name, turn, shown, real, mirror }, theme, t) {
  const [mx, my] = [x + w / 2, y + h / 2];
  const far = min(0.5 * w, 0.5 * h) - 6;
  const r = min(0.3 * far, 34);
  const differs = abs(shown - real) > 1e-9;
  // How nature does it: the further out, the more go there
  const reach = (up) => 0.5 * far * (1 + real * turn * up);
  c.beginPath();
  for (let i = 0; i <= 72; i++) {
    const a = (2 * PI * i) / 72;
    const l = reach(cos(a));
    c[i ? "lineTo" : "moveTo"](mx + l * sin(a), my - l * cos(a));
  }
  c.closePath();
  c.fillStyle = theme.well;
  c.fill();
  c.strokeStyle = differs ? theme.strong : theme.soft;
  c.lineWidth = differs ? 1.8 : 1;
  c.stroke();
  ring(c, mx, my, r, turn, 1.6 * t, theme.soft, 0);
  const colour = differs ? theme.soft : theme.ink;
  const LIFE = 2.4;
  const EVERY = 0.07;
  const last = floor(t / EVERY);
  for (let n = max(0, last - floor(LIFE / EVERY)); n <= last; n++) {
    const u = (t - n * EVERY) / LIFE;
    if (u < 0 || u > 1) continue;
    const along = cosineAt((0.5 + (n + 1) * R2[0]) % 1, mirror ? -shown : shown); // about the spin of the thing itself, which stands on the left
    const round = 2 * PI * ((0.5 + (n + 1) * R2[1]) % 1);
    const up = along * (mirror ? -turn : turn);
    const side = sqrt(max(0, 1 - along * along)) * cos(round) * (mirror ? -1 : 1);
    const [a, b] = [r * 0.5 + (far - 0.5 * r) * u, max(0, u - 0.09) * (far - 0.5 * r) + r * 0.5];
    c.save();
    c.globalAlpha = min(1, 5 * (1 - u));
    polyline(c, [[mx + b * side, my - b * up], [mx + a * side, my - a * up]], colour, 1.2);
    disc(c, mx + a * side, my - a * up, 2.6, colour);
    c.restore();
  }
  disc(c, mx, my, 0.55 * r, theme.paper, theme.ink, 2);
  lettered(c, name, mx, my, { size: max(11, 0.5 * r), colour: theme.strong });
  ring(c, mx, my, r, turn, 1.6 * t, theme.ink, 1);
}

/** Bars: an outline as long as the mirror shows it, filled as far as nature goes. */
function bars(c, [x, y, w], rows, theme, { step, label, image }) {
  rows.forEach(([name, shown, real], i) => {
    const top = y + i * step;
    const long = w - label - 44;
    words(c, name, x, top + 9, theme.soft, { size: 12 });
    c.fillStyle = theme.line;
    c.fillRect(x + label, top + 1, long, 9);
    const off = image && abs(shown - real) > 1e-9;
    c.fillStyle = off ? theme.strong : theme.bar;
    c.fillRect(x + label, top + (image ? 3 : 1), max(long * real, real > 0 ? 1 : 0), image ? 5 : 9);
    if (image) {
      c.setLineDash([4, 3]);
      c.strokeStyle = theme.ink;
      c.lineWidth = 1.2;
      c.strokeRect(x + label, top - 0.5, long * shown, 12);
      c.setLineDash([]);
    }
    words(c, percent(real), x + w, top + 10, off ? theme.strong : theme.soft, { size: 12, align: "right", bold: off });
  });
}
const handed = (hand) => `${hand}-handed`;
const SIGNS = { cobalt: { matter: "Co", anti: "C̄o" }, muon: { matter: "μ⁻", anti: "μ⁺" } };
const what = (f, scene) => (scene === "cobalt" ? (f.side === "matter" ? "cobalt-60" : "anticobalt-60") : f.side === "matter" ? "muon" : "antimuon");

export function mirror(c, state) {
  const { frame: f, theme, t, still } = state;
  const it = mirrorPlaces(state);
  const clock = still ? 9.3 : t + 3; // as if it had run for a while
  const one = f.scene === "one";
  const n = f.image.rows.length;
  const step = it.small ? 14 : 18;
  const label = one ? (it.narrow ? 20 : 54) : it.narrow ? 54 : 100;
  const foot = n * step + (it.small ? 4 : 26);
  const top = it.small ? 20 : 42;
  // The mirror itself
  c.fillStyle = theme.line;
  c.fillRect(it.middle - 1.5, it.y, 3, it.h);
  for (let y = it.y + 4; y < it.y + it.h - 6; y += 11) polyline(c, [[it.middle + 2, y + 6], [it.middle + 7, y]], theme.line, 1);
  [f.here, f.image].forEach((side, i) => {
    const [x, y, w, h] = it.halves[i];
    const head = i ? (it.narrow ? "In the mirror" : f.image.side === f.here.side ? "In the mirror" : "In the mirror, with matter and antimatter swapped") : "Here";
    const named = one ? `${handed(side.hand)} ${calling(f.f, side.side, NAMES)}` : `${what(side, f.scene)}, spin ${i ? "down" : "up"}`;
    words(c, it.small ? named : head, x + w / 2, y + 12, it.small ? theme.ink : theme.soft, { size: 12, align: "center" });
    if (!it.small) words(c, named, x + w / 2, y + 30, theme.ink, { size: it.narrow ? 12 : 15, align: "center", bold: true });
    const box = [x, y + top, w, h - top - foot];
    if (box[3] > 40) {
      if (one) flier(c, box, { code: codeOf(f.f, side.side), turn: side.hand === "right" ? 1 : -1, there: side.there, out: i ? 1 : -1 }, theme, clock);
      else {
        const name = SIGNS[f.scene][side.side];
        decay(c, box, { name, turn: i ? -1 : 1, shown: side.lean, real: i ? side.real : side.lean, mirror: Boolean(i) }, theme, clock);
      }
    }
    const rows = side.rows.map(([id, a, b]) => [one ? FORCES[id][it.narrow ? 1 : 0] : it.narrow ? (id === "along" ? "with it" : "against") : id === "along" ? "along the spin" : "against it", a, b]);
    bars(c, [x + 2, y + h - foot + 4, w - 6], rows, theme, { step, label, image: Boolean(i) });
    if (!it.small) words(c, i ? (f.same ? "nature does this too" : it.narrow ? "dashed: the mirror" : "dashed: as the mirror shows it. Filled: what nature does") : one ? (it.narrow ? "how it is felt" : "how often each force takes hold of it") : `where the ${side.side === "matter" ? "electrons" : "positrons"} go`, x + w / 2, y + h - 5, theme.soft, { size: 11, align: "center" });
  });
}

/** The small chart: how much of a particle the W meets against its speed, or how many electrons leave at each angle. */
export function mirrorSmall(c, { frame: f, params: p, w, h, theme }) {
  const box = [10, 8, w - 20, h - 30];
  const X = (u) => box[0] + u * box[2];
  const Y = (v) => box[1] + (1 - v) * box[3];
  polyline(c, [[X(0), Y(0)], [X(1), Y(0)]], theme.rule, 1);
  const curve = (g, colour, width, dash) => polyline(c, Array.from({ length: 61 }, (_, i) => [X(i / 60), Y(g(i / 60))]), colour, width, dash);
  const axis = (low, middle, high) => [[low, 10, "left"], [middle, w / 2, "center"], [high, w - 10, "right"]].forEach(([s, x, align]) => words(c, s, x, h - 5, theme.soft, { size: 11, align }));
  if (f.scene === "one") {
    const { side, hand } = f.here;
    const at = (to, mine) => (u) => 0.96 * leftHalf(mine, to, u);
    curve(at(f.image.side, f.image.hand), theme.soft, 1.5, [5, 4]);
    curve(at(side, hand), theme.strong, 2.2);
    const v = kindOf(f.f).mass ? p.speed : 1;
    polyline(c, [[X(v), Y(0)], [X(v), Y(1)]], theme.soft, 1, [3, 4]);
    disc(c, X(v), Y(at(side, hand)(v)), 4, theme.strong);
    disc(c, X(v), Y(at(f.image.side, f.image.hand)(v)), 3.2, theme.paper, theme.strong, 1.5);
    axis("at rest", "what the W meets, against speed", "light's");
    return;
  }
  const top = 1 + max(abs(f.here.lean), 0.05);
  const at = (a) => (u) => (0.96 * (1 + a * cos(PI * u))) / top;
  if (!f.same) curve(at(f.image.lean), theme.soft, 1.5, [5, 4]);
  curve(at(f.image.real), theme.strong, 2.2);
  axis("along the spin", "", "against it");
}

/** The pictures on the switch for the hand, and on that for the mirror. */
export function handSwatch(c, w, h, hand, theme) {
  const [x, y, r] = [w / 2, h * 0.62, min(0.34 * w, 0.36 * h)];
  const turn = hand === "right" ? 1 : -1;
  ring(c, x, y, r, turn, 0.9, theme.soft, 0, { size: 0.7 });
  arrow(c, [x, y + 0.2 * h], [x, 3], theme.ink, 1.6, 7);
  ring(c, x, y, r, turn, 0.9, theme.ink, 1, { size: 0.7 });
}
