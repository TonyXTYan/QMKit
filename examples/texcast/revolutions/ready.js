// What the film has to work out before it can play, each in a thread of its own where the page allows one, so that the page stays awake. A worker is started from the script's
// own text. Where there can be none, as in some frames, the page does the same work itself. No drawing here.

import { own, rowsInside } from "../../../demos/kit/own.js";
import { rowsFrom } from "../../../js/fluid-rust.js";
import { inWorld } from "./places.js";
import * as physics from "./physics.js";

let rows; // the passes in Rust, once they are open
const passes = () => (rows ??= (async () => {
  const bytes = rowsInside();
  return bytes ? rowsFrom(bytes).catch(() => null) : null; // no WebAssembly with SIMD here, so JavaScript does it
})());

/** The 30,000 looks and how the lamp falls on each dot: x, y, z in the world, and the light. */
export function looksOf(atom) {
  const psi = atom.boxed(atom.levels);
  const { from, size, n } = physics.BOX;
  const { max, min, round, sqrt } = Math;
  const thick = (i, j, k) => {
    const q = 2 * ((k * n[1] + j) * n[0] + i);
    return psi[q] * psi[q] + psi[q + 1] * psi[q + 1];
  };
  const out = new Float32Array(4 * physics.LOOKS);
  atom.looks(physics.LOOKS, physics.randomFrom(11)).forEach((p, q) => {
    const [i, j, k] = p.map((v, d) => min(max(round(((v - from[d]) / size[d]) * (n[d] - 1)), 2), n[d] - 3));
    const [a, b, c] = [thick(i - 2, j, k) - thick(i + 2, j, k), thick(i, j - 2, k) - thick(i, j + 2, k), thick(i, j, k - 2) - thick(i, j, k + 2)]; // towards where the cloud is thinner
    out.set([...inWorld(p), 0.2 + 0.8 * max((-0.45 * a + 0.62 * b + 0.75 * c) / (sqrt(a * a + b * b + c * c) || 1) / 1.07, 0)], 4 * q);
  });
  return out;
}

const WORK = {
  slits: async (given) => new physics.Slits({ ...given, rows: await passes() }).fly().pack(),
  atom: () => {
    const it = new physics.HydrogenCat();
    return { ...it.pack(), looks: looksOf(it) };
  },
  electron: () => new physics.Electron().pack(),
};
/** What came out of the work, as it is used. */
export const MADE = {
  slits: (known, given) => new physics.Slits({ ...given, known }),
  atom: (known) => Object.assign(new physics.HydrogenCat({ known: { share: known.share, amplitudes: known.amplitudes } }), { dots: known.looks }),
  electron: (known) => new physics.Electron({ known }),
};

const HERE = "QMKitWork"; // set in a worker of ours, and nowhere else
if (own && globalThis[HERE]) {
  globalThis.onmessage = async ({ data: { name, given } }) => {
    const known = await WORK[name](given);
    const parts = new Set();
    const look = (it) => {
      if (ArrayBuffer.isView(it)) parts.add(it.buffer);
      else if (it && typeof it === "object") Object.values(it).forEach(look);
    };
    look(known);
    globalThis.postMessage(known, [...parts]);
  };
}
function thread() {
  const url = URL.createObjectURL(new Blob([`globalThis.${HERE} = true; (${own})()`], { type: "text/javascript" }));
  setTimeout(() => URL.revokeObjectURL(url), 10000);
  return new Worker(url);
}
/** Does one of the works, in a thread if that can be, and gives a promise of what it makes. */
export async function make(name, given = {}) {
  let known = null;
  if (own && typeof Worker !== "undefined") {
    let worker;
    try {
      known = await new Promise((done, failed) => {
        worker = thread();
        worker.onmessage = ({ data }) => done(data);
        worker.onerror = (e) => {
          e.preventDefault?.();
          failed(new Error(e.message));
        };
        worker.postMessage({ name, given });
      });
    } catch {
      known = null;
    }
    worker?.terminate();
  }
  if (!known) {
    await new Promise((done) => setTimeout(done, 20));
    known = await WORK[name](given);
  }
  return MADE[name](known, given);
}

/**
 * Work for a slider: it starts once the slider rests, and only what was asked for last counts. An older answer that comes later is dropped, and asking for the same thing twice is asking
 * once.
 */
export class Newest {
  #asked = new Map();
  constructor(rest = 260) {
    this.rest = rest; // ms
  }
  /** `make` gives the answer to `key`, or a promise of it, and `put` takes it. */
  ask(name, key, make, put) {
    const before = this.#asked.get(name);
    if (before?.key === key) return;
    clearTimeout(before?.timer);
    const mine = { key };
    this.#asked.set(name, mine);
    const last = () => this.#asked.get(name) === mine;
    mine.timer = setTimeout(async () => {
      try {
        const it = await make();
        if (last()) put(it);
      } finally {
        if (last()) this.#asked.delete(name);
      }
    }, this.rest);
  }
  /** Nothing is wanted any more under this name, so an answer that is still on its way is dropped. */
  drop(name) {
    clearTimeout(this.#asked.get(name)?.timer);
    this.#asked.delete(name);
  }
  stop() {
    for (const { timer } of this.#asked.values()) clearTimeout(timer);
    this.#asked.clear();
  }
}
