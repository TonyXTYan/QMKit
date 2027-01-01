// A ring round the tip of an arrow in a Bloch ball, by which a hand turns it. A picture with one puts where it is in `keep.starts` each time it draws:
// `[{ at, ball, side }, …]`, its place, its Globe and 1 on the near side or −1 on the far one.

import { disc } from "../kit/draw.js";

const { PI, acos, atan2, hypot, max, min, round, sqrt } = Math;

/** The arrow that a pointer means on a ball, in degrees: under it, on the side that was held. Over the rim it comes round to the other side. */
export function startUnder(ball, p, held) {
  let [a, b] = [(p.x - ball.x) / ball.radius, (ball.y - p.y) / ball.radius];
  const far = hypot(a, b);
  if (far > 1) {
    [a, b] = [a / far, b / far];
    if (!held.out) held.side = -held.side;
  }
  held.out = far > 1;
  const d = far > 1 ? 0 : held.side * sqrt(max(1 - a * a - b * b, 0));
  const v = [0, 1, 2].map((k) => a * ball.right[k] + b * ball.up[k] + d * ball.back[k]);
  const polar = round((acos(min(max(v[2], -1), 1)) * 180) / PI);
  return { polar, ...(polar > 0 && polar < 180 ? { azimuth: (round((atan2(v[1], v[0]) * 180) / PI) + 360) % 360 } : {}) };
}

/** Draws the ring round an arrow's tip and gives what `keep.starts` takes. */
export function startRing(c, ball, v, { theme, hands, keep }, radius) {
  const at = ball.put(v);
  const near = ball.near(v);
  disc(c, ...at, radius, null, hands && keep.over ? theme.strong : theme.veil(near ? 0.9 : 0.5), hands && (keep.over || keep.held) ? 2.5 : 1.5);
  return { at, ball, side: near ? 1 : -1 };
}

/** The hand for it. `settings({ polar, azimuth })` gives what the lab's own settings become, where the azimuth is left out at a pole. */
export const startHand = (settings) => ({
  down(p, { keep }) {
    const near = p.touch ? 30 : 18;
    const i = keep.starts?.findIndex(({ at: [x, y] }) => hypot(p.x - x, p.y - y) < near) ?? -1;
    if (i < 0) return false;
    keep.held = { i, side: keep.starts[i].side, out: false };
    return true;
  },
  move(p, { keep }, view) {
    const { held } = keep;
    if (!held || !keep.starts?.[held.i]) return false;
    view.set(settings(startUnder(keep.starts[held.i].ball, p, held)));
    return true;
  },
  up: (p, { keep }) => Boolean(delete keep.held),
  cancel: (p, { keep }) => Boolean(delete keep.held),
  over(p, { keep }) {
    const on = !p.touch && Boolean(keep.starts?.some(({ at: [x, y] }) => hypot(p.x - x, p.y - y) < 18));
    if (on === Boolean(keep.over)) return false;
    keep.over = on;
    return true;
  },
  leave(p, { keep }) {
    if (!keep.over) return false;
    keep.over = false;
    return true;
  },
});
