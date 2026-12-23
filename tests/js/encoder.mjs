// Pretends to be a browser that can make pictures and films, in page.mjs, which only pretends to draw. What comes out has the form of a
// film and no picture in it.

import "./page.mjs";

/** What only a browser has, and what it was asked to do. */
export const asked = { frames: [], configs: [], closed: 0, made: 0 };
export const canvas = Object.getPrototypeOf(document.createElement("canvas"));
canvas.toBlob = function (done) { done(new Blob([`png ${this.width}x${this.height} ${this.context?.rects ?? 0}`])); };
globalThis.VideoFrame = class {
  constructor(from, { timestamp }) { Object.assign(this, { from, timestamp }); }
  close() { asked.closed++; }
};
/** From now on the browser has encoders for the codecs that `yes(codec)` says. */
export const encoders = (yes) => {
  asked.frames.length = asked.configs.length = asked.closed = 0;
  globalThis.VideoEncoder = class {
    static async isConfigSupported(config) { asked.configs.push(config); return { supported: yes(config.codec) }; }
    state = "configured";
    encodeQueueSize = 0;
    constructor({ output }) {
      this.output = output;
      asked.made++;
    }
    configure(config) { this.config = config; }
    encode({ from, timestamp }, { keyFrame }) {
      asked.frames.push({ size: [from.width, from.height], timestamp, keyFrame });
      const data = new Uint8Array([asked.frames.length, 7, 7]);
      this.output({ byteLength: 3, copyTo: (to) => to.set(data), type: keyFrame ? "key" : "delta", timestamp }, { decoderConfig: { description: new Uint8Array([1, 100, 0, 40]) } });
    }
    async flush() {}
    close() { this.state = "closed"; }
  };
};
