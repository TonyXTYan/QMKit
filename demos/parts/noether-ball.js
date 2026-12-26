// The first step of the Noether lab: a ball on a floor, all of which is turned, shifted or made to happen earlier. The algebra and the motion are in noether.js, the equations in
// noether-sheet.js and the floor in noether-floor.js.

import { SANS, disc, polyline, signed } from "../kit/draw.js";
import { LAWS, WIDTH, floorOf, lawIn } from "./noether.js";
import { camera, dragged, drawFloor } from "./noether-floor.js";
import { QUANTITY, drawLaw } from "./noether-sheet.js";

const { abs, max, min } = Math;
export const bowl = (p) => floorOf(p) === "bowl";
export const none = { squash: 0, bumps: 0, tilt: 0, pulse: 0, spin: 0, travel: 0 };
export const moving = { squash: 0.35, spin: 0.4, bumps: 0.25, travel: 0.5 };
/** The settings that break the law that shows, and those that mend it. */
export const breaking = (p) => ({ move: bowl(p) ? { squash: 0.35 } : { bumps: 0.25 }, wait: { pulse: 0.4 }, both: { tilt: 0.2 } }[lawIn(p.symmetry)]);
export const mending = (p) => ({ move: { squash: 0, bumps: 0, tilt: 0 }, wait: { pulse: 0, spin: 0, travel: 0 }, both: { pulse: 0, tilt: 0 } }[lawIn(p.symmetry)]);

/** Where the three parts stand: the equations over all of it, the floor and the chart side by side, or under each other where it is narrow. */
export function lay({ w, h, room = 0, head = 0 }) {
  const edge = min(18, 0.03 * w + 2);
  const [x, y, wide, high] = [edge, head + 0.5 * edge, w - 2 * edge, h - head - room - edge];
  if (w > 1.05 * high) {
    const law = min(0.52 * high, 330);
    const top = y + law + 6;
    const across = 0.56 * wide;
    return { law: [x, y, wide, law], floor: [x, top, across, y + high - top], chart: [x + across + 24, top + 4, wide - across - 24, y + high - top - 8] };
  }
  const [law, chart] = [0.4 * high, 0.2 * high];
  return { law: [x, y, wide, law], floor: [x, y + law + 4, wide, high - law - chart - 12], chart: [x, y + high - chart, wide, chart] };
}

export function draw(c, state) {
  const { frame, params, theme, keep } = state;
  const at = lay(state);
  const { symmetry } = params;
  drawLaw(c, at.law, theme, { frame, symmetry });
  drawFloor(c, at.floor, theme, { frame, symmetry, by: keep.drag?.by ?? null, idle: Boolean(state.hands) && !keep.known });
  course(c, at.chart, theme, frame, symmetry);
}

/** The quantity over the last seconds, and where the term in the law says that it goes next. Under it the state of all three laws. */
export function course(c, [x, y, w, h], theme, frame, symmetry) {
  const which = lawIn(symmetry);
  const { history, t, floor, seen } = frame;
  const [keep, broke] = theme.apart;
  const col = 1 + LAWS.indexOf(which);
  const [past, ahead] = [14, 3]; // seconds
  const n = history.length / WIDTH;
  const lines = [[]];
  let [lo, hi] = [Infinity, -Infinity];
  for (let i = 0; i < n; i++) {
    const [when, q] = [history[i * WIDTH], history[i * WIDTH + col]];
    if (Number.isNaN(when)) lines.push([]);
    else if (when > t - past) {
      lines.at(-1).push([when, q]);
      [lo, hi] = [min(lo, q), max(hi, q)];
    }
  }
  const [q, rate] = [frame.quantity[which], frame.rate[which]];
  lines.at(-1).push([t, q]);
  [lo, hi] = [min(lo, q), max(hi, q)];
  const span = max(hi - lo, 1.2) * 1.25;
  const mid = (lo + hi) / 2;
  const status = 24;
  const [top, tall] = [y + 22, h - 22 - status];
  const px = (when) => x + ((when - t + past) / (past + ahead)) * w;
  const py = (v) => top + tall * (0.5 - (v - mid) / span);
  const { name, unit } = QUANTITY[floor][which];
  c.textBaseline = "alphabetic";
  c.textAlign = "left";
  c.font = `13px ${SANS}`;
  c.fillStyle = theme.ink;
  c.fillText(`${which === "both" ? (seen.moving ? (floor === "bowl" ? "E − Ω L" : "E − u p") : "Energy") : w < 190 ? (which === "wait" ? "E" : floor === "bowl" ? "L" : "p") : w < 260 ? name.replace(" along the valley", "") : name}: ${signed(q, 2)} ${unit}`, x, y + 11);
  if (tall > 24) {
    // A hand that changes the floor is itself a change in time.
    if (frame.turned > t - past) {
      const [a, b] = [px(frame.turned), px(min(t, frame.turned + frame.ramp))];
      c.fillStyle = theme.veil(0.12);
      c.fillRect(a, top, max(b - a, 1), tall);
      if (tall > 60) {
        c.fillStyle = theme.soft;
        c.font = `11px ${SANS}`;
        c.fillText("floor changed", min(max(a, x), x + w - 74), top + 11);
      }
    }
    polyline(c, [[x, top + tall], [x + w, top + tall]], theme.rule, 1);
    if (0 > mid - span / 2 && 0 < mid + span / 2) {
      polyline(c, [[x, py(0)], [x + w, py(0)]], theme.line, 1);
      c.fillStyle = theme.soft;
      c.font = `11px ${SANS}`;
      c.textAlign = "right";
      c.fillText("0", x + w, py(0) - 3);
      c.textAlign = "left";
    }
    for (const line of lines) if (line.length > 1) polyline(c, line.map(([when, v]) => [px(when), py(v)]), keep, 2.5);
    // The slope that the equation gives, drawn on from now
    const on = 2;
    const [y0, y1] = [py(q), py(q + rate * on)];
    const cut = min(1, y1 < top ? (y0 - top) / (y0 - y1) : y1 > top + tall ? (top + tall - y0) / (y1 - y0) : 1);
    polyline(c, [[px(t), y0], [px(t + on * cut), y0 + (y1 - y0) * cut]], abs(rate) < 1e-9 ? theme.soft : broke, 2, [5, 4]);
    disc(c, px(t), y0, 4, theme.strong);
    for (const when of frame.thrown) {
      if (when < t - past) continue;
      c.fillStyle = theme.soft;
      c.font = `11px ${SANS}`;
      c.textAlign = "center";
      c.fillText("thrown again", min(max(px(when), x + 34), x + w - 34), top + tall - 6);
    }
  }
  // All three laws: a whole ring, or a broken one
  const names = floor === "bowl" ? ["turn", "wait", "both"] : ["shift", "wait", "both"];
  LAWS.forEach((id, i) => {
    const [cx, cy] = [x + 7 + (i * w) / 3, y + h - 8];
    const { is } = seen.laws[id].kept;
    if (is) disc(c, cx, cy, 5, null, keep, 2);
    else for (const [from, dx, dy] of [[-0.9, 1.5, -1], [Math.PI - 0.9, -1.5, 1]]) {
      c.beginPath();
      c.arc(cx + dx, cy + dy, 5, from, from + 2.5);
      c.strokeStyle = broke;
      c.lineWidth = 2;
      c.stroke();
    }
    c.textAlign = "left";
    c.font = `${id === which ? "600 " : ""}12px ${SANS}`;
    c.fillStyle = id === which ? theme.ink : theme.soft;
    c.fillText(names[i], cx + 11, cy + 4);
  });
}

export const hand = {
  cursor: "grab",
  scroll: "free",
  down(p, state) {
    const { floor } = lay(state);
    const [x, y, w, h] = floor;
    if (p.x < x || p.x > x + w || p.y < y || p.y > y + h) return false;
    state.keep.drag = { from: p, last: p, by: 0 };
    state.keep.known = true;
    return true;
  },
  move(p, state) {
    const { drag } = state.keep;
    if (!drag) return false;
    // Added up from one place to the next, so that it can go round more than once
    drag.by += dragged(state.frame, camera(lay(state).floor, state.frame), state.params.symmetry, drag.last, p);
    drag.last = p;
    return true;
  },
  up(p, { keep }) {
    keep.drag = null;
    return true;
  },
  cancel(p, { keep }) {
    keep.drag = null;
    return true;
  },
  /** The arrow keys move the copy too, and Escape puts it back. */
  key(name, { keep }) {
    if (name === "Escape") keep.drag = null;
    else if (name === "ArrowLeft" || name === "ArrowRight") {
      keep.known = true;
      keep.drag = { by: (keep.drag?.by ?? 0) + (name === "ArrowRight" ? 0.1 : -0.1) };
    } else return false;
    return true;
  },
};

export function tell(frame, { symmetry }) {
  const which = lawIn(symmetry);
  const { is } = frame.seen.laws[which].kept;
  const { name } = QUANTITY[frame.floor][which];
  const round = frame.floor === "bowl";
  const story = {
    move: is
      ? round ? "Turn a round bowl and nobody can tell. The angle φ stands nowhere in the Lagrangian, so nothing can change the angular momentum. The blue wedge sweeps out equal areas in equal times." : "Shift a smooth valley along and nobody can tell. The place x stands nowhere in the Lagrangian, so nothing can change the momentum along it, the blue arrow."
      : round ? "Now it matters which way the bowl is turned: φ has come into the Lagrangian. What its term changes by, when everything is turned, is the rate at which the angular momentum changes." : "Now it matters where along the valley the ball is: x has come into the Lagrangian. What its term changes by, when everything is shifted, is the push on the ball.",
    wait: is
      ? "Do it all later and nothing differs. No time t stands in the Lagrangian, so nothing can change the energy, however the floor is shaped. The ball never passes the blue line, where it would have no motion left."
      : "Now it matters when: t has come into the Lagrangian. The moving floor pushes energy into the ball and takes it out again, at the rate that the term gives.",
    both: is
      ? frame.seen.moving
        ? `Turning is no symmetry any more, and waiting is none either: ${round ? "angular momentum" : "momentum"} and energy both change. But wait, and move on with the pattern, and all looks as before. What one gives the other takes, so one combination of the two is kept.`
        : "The pattern does not move, so there is only waiting left, and what is kept is the energy. Set the pattern moving."
      : "This spoils even the two together: moving on with the pattern no longer brings back the same floor.",
  }[which].replace("Turning is", round ? "Turning is" : "Shifting is");
  return {
    story,
    figure: [is ? "0" : signed(frame.rate[which], 2), is ? `is how fast it changes: ${which === "both" && !frame.seen.moving ? "Energy" : name.replace(/^(.)/, (s) => s.toLowerCase())} is kept` : `is how fast it changes now, in ${which === "move" ? (round ? "J" : "N") : "W"}`],
    key: "Line: the quantity over the last seconds. Dashes: where the equation says it goes next. Rings: which laws hold. Blue is what is kept and orange what breaks it. These colours are no phases, as they are in the other labs.",
    rows: LAWS.map((id) => [QUANTITY[frame.floor][id].name, `${signed(frame.quantity[id], 3)} ${QUANTITY[frame.floor][id].unit}, ${frame.seen.laws[id].kept.is ? "kept" : "changing"}`]),
  };
}
