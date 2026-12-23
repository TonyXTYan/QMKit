// A demo's simulation with its settings and its clock, and nothing to look at. It runs in a page, in a worker and in Node alike.

import { settle } from "./define.js";

/** Random numbers from 0 up to 1 that are the same every time for the same seed (mulberry32). */
export function randomFrom(seed) {
  let a = Math.floor(seed) >>> 0;
  return () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

/**
 * `new Run(demo, settings, { seed })`. The clock counts in the demo's own unit, `demo.clock.unit`: pairs, passes, turns.
 * With a seed, everything it does depends only on the settings, the seed and the time, however the time was cut into frames.
 * Without one, each start is another sample.
 */
export class Run {
  #sim;
  #frame = null;
  constructor(demo, given = {}, { seed = null } = {}) {
    this.demo = demo;
    this.seed = seed;
    this.params = settle(demo, given);
    this.reset();
  }
  /** Back to time 0. `sample` is the seed this start goes by, also where none was asked for: with it, anyone can have the same again. */
  reset() {
    this.sample = this.seed ?? Math.floor(Math.random() * 2 ** 32);
    this.#sim = this.demo.simulate(this.params, { random: randomFrom(this.sample) });
    this.#frame = null;
  }
  get t() {
    return this.#sim.t;
  }
  /** Where the run stops, or Infinity. */
  get end() {
    return this.#sim.end ?? this.demo.clock.end ?? Infinity;
  }
  /** How far the clock goes in a second when it plays. */
  get pace() {
    return this.demo.clock.pace(this.params, this.#sim);
  }
  /** How many of `demo.clock.real.unit` go into one unit of the clock, for a clock that counts passes or periods whose length depends on the settings. */
  get real() {
    return this.demo.clock.real?.per(this.params, this.#sim) || 1;
  }
  /**
   * Changes some settings. Says what it took: "look" if the simulation was not concerned, "kept" if it took the change in its
   * stride, and "fresh" if it started again from time 0. With `anew` a run with a history starts again whatever it could take, so that
   * all of it goes by the new settings.
   */
  set(given, { anew = false } = {}) {
    const before = this.params;
    this.params = settle(this.demo, given, before);
    const changed = Object.keys(this.params).filter((k) => this.params[k] !== before[k]);
    if (changed.length) this.#frame = null;
    const deep = changed.filter((k) => !this.demo.params[k].look);
    if (!deep.length) return "look";
    const t = this.t;
    if (this.#sim.set?.(this.params, deep)) {
      if (this.t < t && this.t === 0) return "fresh";
      if (!anew || t === 0 || this.#sim.seek) return "kept";
    }
    this.reset();
    return "fresh";
  }
  advance(by) {
    const to = Math.min(this.t + by, this.end);
    if (to > this.t) {
      this.#sim.advance(to - this.t);
      this.#frame = null;
    }
  }
  /** One of the demo's own steps on, a twentieth of the whole where it names none. */
  step(n = 1) {
    this.seek(this.t + n * stepOf(this.demo, this.end));
  }
  /** To a time, earlier or later. Going back starts again from 0, unless the simulation can go anywhere at once. */
  seek(t) {
    const to = Math.min(Math.max(t, 0), this.end);
    if (this.#sim.seek) {
      this.#sim.seek(to);
      this.#frame = null;
      return;
    }
    if (to < this.t) this.reset();
    this.advance(to - this.t);
  }
  /** Does something the simulation offers by name, such as measuring what waits. */
  act(name, ...rest) {
    this.#sim[name](...rest);
    this.#frame = null;
  }
  /** What there is to draw and to read now, as plain data. */
  get frame() {
    return (this.#frame ??= this.#sim.frame());
  }
  /** Makes the next frame anew, because this one has been given away. */
  spend() {
    this.#frame = null;
  }
  /** The numbers behind the picture. */
  get readings() {
    return this.demo.readings(this.frame, this.params);
  }
}
export const stepOf = (demo, end) => demo.clock.step ?? (Number.isFinite(end) ? end / 20 : 1);

/**
 * A run at the other end of a line: it takes one message at a time and answers each with a frame. A view talks to one of these,
 * and it makes no difference to the view whether that is in the same thread or in a worker.
 */
export function engine(find, send) {
  let run = null;
  return ({ open, seed, reset, set, anew, acts = [], seek, step, advance }) => {
    const from = performance.now();
    if (open) run = new Run(find(open.name), open.params, { seed: open.seed });
    if (seed !== undefined) run.seed = seed; // for the next start
    if (reset) run.reset();
    const fresh = (set && run.set(set, { anew }) === "fresh") || Boolean(open || reset);
    for (const [name, ...rest] of acts) run.act(name, ...rest);
    if (seek !== undefined) run.seek(seek);
    if (step) run.step(step);
    if (advance) run.advance(advance);
    const { frame, params, t, end, pace, real, sample } = run;
    send({ frame, params, t, end, pace, real, sample, fresh, took: performance.now() - from });
    if (frame.spare) run.spend();
  };
}
