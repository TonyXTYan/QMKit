// How good the picture may be on this computer: it is made coarser where the frames come too slowly, and finer again where there is time to spare. The physics stays as it is, and so
// do the words and lines. No drawing and no DOM.

/** From the best, which is the film's, to the coarsest: see BEST in stage.js. */
export const QUALITIES = [
  { scale: 1, share: 1, stride: 0.11, net: 1 },
  { scale: 0.8, share: 1, stride: 0.13, net: 1 },
  { scale: 0.64, share: 0.85, stride: 0.15, net: 2 },
  { scale: 0.5, share: 0.75, stride: 0.18, net: 2 },
  { scale: 0.4, share: 0.65, stride: 0.22, net: 4 },
  { scale: 0.3, share: 0.5, stride: 0.28, net: 4 },
];
const SLOW = 1000 / 45; // ms from one frame to the next, above which the picture gets coarser
const FAST = 1000 / 57; // and below which there is time to spare
const COUNT = 12; // frames to a judgement, by their median
const LAST = QUALITIES.length - 1;

export class Pace {
  #times = [];
  #calm = 0; // judgements in a row with time to spare
  #wait = 8; // how many of these it takes before a finer picture is tried
  #from = null; // where a way down began: { level, time }
  #vain = 0; // a time that no coarser picture made shorter, as with a screen that shows 30 frames a second
  #raised = Infinity; // judgements since the last finer picture
  constructor(level = 0) {
    this.level = level;
  }
  get quality() {
    return QUALITIES[this.level];
  }
  /** Tells it that a frame came `ms` after the last. Gives back whether the quality changed. */
  frame(ms) {
    if (!(ms > 0) || ms > 1000) return false; // the page was hidden
    this.#times.push(ms);
    if (this.#times.length < COUNT) return false;
    const time = this.#times.sort((a, b) => a - b)[COUNT / 2];
    this.#times = [];
    this.#raised++;
    const was = this.level;
    if (time > SLOW && !(this.#vain && time < 1.25 * this.#vain)) this.#down(time);
    else {
      if (time <= SLOW) [this.#from, this.#vain] = [null, 0];
      this.#calm = time < FAST ? this.#calm + 1 : 0;
      if (this.#calm >= this.#wait && this.level > 0) {
        this.level--;
        [this.#calm, this.#raised] = [0, 0];
      }
    }
    return this.level !== was;
  }
  #down(time) {
    this.#calm = 0;
    if (this.#raised <= 3 && this.#wait < 200) [this.#wait, this.#raised] = [2 * this.#wait, Infinity]; // the last finer picture was too much, so the next try waits for longer
    this.#from ??= { level: this.level, time };
    const steps = this.level - this.#from.level;
    // Two steps, or the last, and no faster: something else sets the pace, so it may as well look its best.
    if (steps && (steps >= 2 || this.level === LAST) && time > 0.9 * this.#from.time) {
      this.#vain = time;
      this.level = this.#from.level;
      this.#from = null;
    } else if (this.level < LAST) this.level++;
  }
}

/** What each quality took in a trial, in ms a frame. Gives the first that is quick enough to start with, or null where even the coarsest makes no film, which is less than 15 frames a second. */
export function startAt(times) {
  const quick = times.findIndex((ms) => ms < 15);
  if (quick >= 0) return quick;
  const last = times.at(-1);
  return last < 1000 / 15 ? times.length - 1 : null;
}
