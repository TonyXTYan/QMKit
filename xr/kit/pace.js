// Keeps the picture smooth by drawing the clouds with fewer pixels when a frame takes too long, and with more when there is time to spare.
// A headset shows a late frame as a jolt of the whole room, so this matters more than sharpness. Knows only times.

const ENOUGH = 45; // frames looked at before anything changes

export class Pace {
  /** `most` and `least` are the shares of the full width and height to draw. `rate` is how many frames a second the screen shows. */
  constructor({ most = 0.75, least = 0.3, rate = 90 } = {}) {
    Object.assign(this, { most, least, rate, share: most, waits: [], calm: 0, patience: 3, tried: null });
    this.frames = 0;
    this.seconds = 0;
  }
  /** Seconds since the frame before. */
  tick(dt) {
    if (!(dt > 0 && dt < 0.5)) return; // the first one, or back from somewhere else
    this.frames++;
    this.seconds += dt;
    this.waits.push(dt);
    if (this.waits.length < ENOUGH) return;
    const middle = this.waits.sort((a, b) => a - b)[ENOUGH >> 1];
    this.waits = [];
    const late = middle > 1.2 / this.rate;
    if (this.tried && middle > 0.93 * this.tried.middle && this.tried.steps >= 3) {
      // Three times fewer pixels have not helped, so pixels are not what takes the time: this screen is simply slower.
      this.rate = 1 / middle;
      this.share = this.tried.share;
      this.tried = null;
    } else if (late && this.share > this.least) {
      this.tried = { middle: this.tried?.middle ?? middle, share: this.tried?.share ?? this.share, steps: (this.tried?.steps ?? 0) + 1 };
      if (this.raised) this.patience *= 2; // it was the last step up that was too much
      this.share = Math.max(this.least, this.share * 0.84);
      this.raised = false;
      this.calm = 0;
    } else if (late) {
      this.tried = null;
    } else {
      this.tried = null;
      this.raised = false;
      if (++this.calm >= this.patience && this.share < this.most) {
        this.share = Math.min(this.most, this.share * 1.1);
        this.calm = 0;
        this.raised = true;
      }
    }
  }
  get average() {
    return this.seconds ? this.frames / this.seconds : 0;
  }
}
