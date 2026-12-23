// What a hand can take hold of, and what it does with it. A pointer is a mouse, a finger on the glass, a controller, or a pinch: on
// Apple Vision Pro a pinch points where the eyes looked as it began, and exists only while it lasts, so nothing can light up under a gaze.
// Whatever it is, it has a ray, and a place in the room that moves with it. Knows nothing about the page or about WebXR.

import { add, dot, inverse, length, point, direction, sub, times, unit } from "./math.js";

const NEAR = 0.075; // radians off a thing's edge that still take hold of it: eyes and hands are not exact
const TAP = { far: 0.018, long: 0.45 }; // a pinch that moved less than this, in metres, for less than this, in seconds, was a tap

/** How far off the ray passes a thing, in radians past its edge: below 0 it hits it. `Infinity` behind the viewer. */
export function miss(thing, { from, to }) {
  if (thing.board) {
    const m = inverse(thing.board);
    const [o, d] = [point(m, from), direction(m, to)];
    const s = -o[2] / d[2];
    if (!(s > 0) || o[2] < 0) return Infinity;
    const [x, y, w, h] = thing.rect;
    const at = [o[0] + s * d[0], o[1] + s * d[1]];
    const off = Math.hypot(Math.max(x - at[0], 0, at[0] - x - w), Math.max(y - at[1], 0, at[1] - y - h));
    return off ? off / (s * length(d)) : -0.01;
  }
  const way = sub(thing.at, from);
  const far = length(way);
  if (far <= thing.radius) return -0.001;
  return Math.acos(Math.min(1, Math.max(-1, dot(unit(way), to)))) - Math.asin(thing.radius / far);
}
/** What the ray takes hold of. Of two that it could be, the one with the higher `first`, then the one it passes closer. */
export function under(things, ray, near = NEAR) {
  let best = null;
  for (const thing of things) {
    const off = miss(thing, ray);
    if (off > (thing.near ?? near)) continue;
    const rank = (thing.first ?? 0) - (off > 0 ? 0.5 + off : 0);
    if (!best || rank > best.rank || (rank === best.rank && off < best.off)) best = { thing, off, rank };
  }
  return best?.thing ?? null;
}

export class Hands {
  #held = new Map();
  /** `things()` lists what can be taken hold of now. Each is { id, at, radius } or { id, board, rect }, with any of take, move, let and tap.
   *  `move` is told where it is held now, `at`, and since the last time, `by`; and the `ray` of a pointer that is exact. */
  constructor(things) {
    this.things = things;
  }
  /** `hand` is { ray: { from, to }, grip, exact }: `grip` is where the fingers are, and `exact` a pointer that moves what is on its ray. */
  down(key, hand, time) {
    const thing = under(this.things(), hand.ray, hand.exact ? 0.02 : NEAR);
    if (!thing) return null;
    const far = thing.at ? length(sub(thing.at, hand.ray.from)) : 1;
    const start = this.#at(hand, far);
    this.#held.set(key, { thing, far, start, last: start, time, most: 0 });
    thing.take?.({ key, at: start });
    return thing;
  }
  #at(hand, far) {
    return hand.exact || !hand.grip ? add(hand.ray.from, times(hand.ray.to, far)) : hand.grip;
  }
  move(key, hand) {
    const held = this.#held.get(key);
    if (!held) return;
    const at = this.#at(hand, held.far);
    const by = sub(at, held.last);
    held.last = at;
    held.most = Math.max(held.most, length(sub(at, held.start)));
    if (held.most < TAP.far && held.thing.tap) return; // not yet more than the tremble of a tap
    held.thing.move?.({ key, at, by, ray: hand.exact ? hand.ray : null, moved: sub(at, held.start), others: this.#others(key, held.thing.id) });
  }
  #others(key, id) {
    return [...this.#held].filter(([k, h]) => k !== key && h.thing.id === id).map(([, h]) => h.last);
  }
  up(key, time, { lost = false } = {}) {
    const held = this.#held.get(key);
    if (!held) return;
    this.#held.delete(key);
    if (!lost && held.most < TAP.far && (time - held.time < TAP.long || !held.thing.move)) held.thing.tap?.();
    held.thing.let?.({ key });
  }
  /** Everything let go at once, as when the headset is taken off. */
  drop() {
    for (const key of [...this.#held.keys()]) this.up(key, 0, { lost: true });
  }
  holding(id) {
    return [...this.#held.values()].some((h) => h.thing.id === id);
  }
}
