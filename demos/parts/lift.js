// A ball that floats freely in space, and the same ball seen from a lift that moves up and down. In the lift the ball seems to be pulled about, though nothing touches it. The equation
// that a passenger writes down gets it right only with a field g in it, which goes along with the lift: h(t) is the lift's height, and g = ḧ.
//
// Beside the ball goes a ghost, which moves as the passenger's equation says.

import { Steps } from "./glide.js";

const { abs, cos } = Math;
const STEP = 1 / 240;
const RAMP = 0.8;
const [KEEP, EVERY] = [16, 12];
export const ROOM = { wide: 3.2, high: 2 }; // half the width and height that show, in metres
const FAST = 0.75; // metres a second sideways: from one side of the room to the other, and then the next ball
const WILL = 2.2; // how fast the lift goes after what it is told, in 1/s
const G = 1.4; // metres a second squared, how hard it is shaken
const EVEN = 0.2; // and how hard it is pushed if it only ever goes faster

export class Lift {
  t = 0;
  #n = 0;
  #steps = new Steps(STEP);
  constructor(params) {
    this.params = params;
    this.changed = -Infinity;
    this.told = null; // where a hand wants the lift to be
    this.lift = { h: 0, v: 0, a: 0 };
    this.seen = this.#look(-Infinity);
    this.past = [];
    this.trail = [];
    this.#throw();
    this.#note();
  }
  /** How the lift moves by itself: the acceleration now. */
  #push({ h, v }, t) {
    const { moves, amount } = this.params;
    if (this.told !== null) return WILL * WILL * (this.told - h) * 2 - 2.4 * WILL * v;
    if (moves === "shaken") return amount * G * cos(1.7 * t);
    if (moves === "faster") return amount * EVEN;
    return 0;
  }
  /** The next ball. The lift comes back into sight with it, for space looks the same everywhere, and so nothing is lost by that. */
  #throw() {
    const even = this.params.moves === "faster" && this.told === null;
    if (even) this.lift = { h: 0, v: (-this.params.amount * EVEN * ROOM.wide) / FAST, a: 0 }; // down, then up again, while the ball goes by
    else if (abs(this.lift.h) > 1.2 && this.told === null) this.lift.h = 0;
    this.x = -ROOM.wide;
    this.ball = { y: (even ? -0.75 : 0.45) + this.lift.h, v: 0 }; // in space
    this.#ghost();
    this.trail = [];
  }
  /** The ghost begins where the ball is, as fast as it is, both as seen from the lift. */
  #ghost() {
    const { h, v } = this.lift;
    this.ghost = { y: this.ball.y - h, v: this.ball.v - v };
    this.since = this.t;
  }
  again() {
    this.#ghost();
  }
  /** A hand on the lift: `h` is the height that it should have, and null lets go. */
  pull(h) {
    this.told = h;
  }
  advance(by) {
    const to = this.#n + this.#steps.due(by);
    while (this.#n < to) {
      const { lift, ghost, ball } = this;
      const field = this.params.gravity === "on";
      const a0 = this.#push(lift, this.t);
      const mid = { h: lift.h + 0.5 * STEP * lift.v, v: lift.v + 0.5 * STEP * a0 };
      const a = this.#push(mid, this.t + STEP / 2);
      lift.h += STEP * mid.v;
      lift.v += STEP * a;
      lift.a = a;
      const pull = field ? -a : 0;
      ghost.y += STEP * (ghost.v + 0.5 * STEP * pull);
      ghost.v += STEP * pull;
      ball.y += STEP * ball.v;
      this.x += STEP * FAST;
      this.t = ++this.#n * STEP;
      if (this.#n % EVERY === 0) this.#note();
      if (this.x > ROOM.wide) {
        this.past.push([NaN, NaN, NaN]);
        this.#throw();
      }
    }
  }
  #note() {
    const { t, ball, lift, ghost, x } = this;
    this.past.push([t, ball.y - lift.h, ghost.y]);
    if (this.past.length > KEEP / STEP / EVERY + 1) this.past.shift();
    this.trail.push([x, ball.y, ball.y - lift.h, ghost.y]);
  }
  #look(when) {
    const { params: { gravity, moves }, seen } = this;
    const since = (was, is) => (was?.is === is ? was : { is, at: when });
    const field = gravity === "on";
    return { field: since(seen?.field, field), kept: since(seen?.kept, field), moves };
  }
  set(params) {
    if (params.moves !== this.params.moves || params.chapter !== this.params.chapter || params.amount !== this.params.amount) return false;
    this.params = params;
    const fresh = this.t === 0;
    const was = this.seen.field.is;
    this.seen = this.#look(fresh ? -Infinity : this.t);
    if (this.seen.field.is !== was) {
      this.changed = fresh ? -Infinity : this.t;
      this.#ghost();
    }
    return true;
  }
  frame() {
    const { t, x, ball, lift, ghost, seen, changed, told, since } = this;
    const history = Float64Array.from(this.past.flat());
    const trail = Float64Array.from(this.trail.flat());
    const y = ball.y - lift.h;
    return {
      chapter: "view", t, x, y, outside: ball.y, lift: { ...lift }, ghost: { ...ghost }, seen, changed, copied: since, ramp: RAMP, held: told !== null, field: this.params.gravity === "on",
      apart: abs(y - ghost.y), rate: -y * lift.a, history, trail, spare: [history, trail],
    };
  }
}
