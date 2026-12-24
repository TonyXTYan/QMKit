// What the benchmark page measures, for each backend in backends.js: a step in a long run, a picture as a demo makes them, and how far
// the wave is from the right one. No DOM here, so it also runs in Node.

import * as qm from "../../js/qmkit.js";
import { DoubleSlit, SLITS } from "../parts/sim.js";
import { apart as between } from "./kernels.js";

export const PER_FRAME = 2; // steps between two pictures as the demos play: the double slit makes about 100 a second
const now = () => performance.now();
/** Lets the page draw. */
export const breathe = () => new Promise((r) => setTimeout(r, 0));

/** A packet moving in a bowl with a bump in it, on n × n points. */
export function scene(n) {
  const grid = qm.Grid2D.periodic({ n, length: 40 });
  const V = new Float64Array(grid.size);
  for (let i = 0, q = 0; i < n; i++) for (let j = 0; j < n; j++, q++) V[q] = 0.05 * (grid.x[i] ** 2 + grid.y[j] ** 2) + 4 * Math.exp(-((grid.x[i] - 3) ** 2) - grid.y[j] ** 2);
  const at = (x0, k0, x) => qm.packets.freeGaussian({ sigma0: 1.5, x0, k0 }).psi(x);
  const psi = grid.normalize(grid.product(at(-6, 2, grid.x), at(1, 1, grid.y)));
  return { options: { grid, V, dt: 0.001 }, psi };
}

/** Milliseconds a step takes, in each of `goes` goes that are long enough (`go` ms) for a browser's coarse clock. `signal` ends it early, by throwing. */
async function perStep(run, { go = 150, goes = 3, signal }) {
  await run(1); // the first is slower: code is compiled and memory is touched
  let steps = 1;
  let ms = await run(steps);
  while (ms < go && steps < 50000) {
    signal?.throwIfAborted();
    steps = Math.min(50000, Math.ceil(steps * Math.min(8, Math.max(1.5, (1.2 * go) / Math.max(ms, 0.1)))));
    ms = await run(steps);
    await breathe();
  }
  const each = [ms / steps];
  // A step that takes seconds is not worth more than one go.
  for (let i = 1; i < goes && ms < 4 * go; i++) {
    signal?.throwIfAborted();
    each.push((await run(steps)) / steps);
  }
  return each;
}

/**
 * Times one backend on an n × n grid, in milliseconds: `step`, one of many in a row; `picture`, `each` steps and the wave back in the
 * page; and `onCard`, the same with the picture drawn on the graphics card instead, or null for one that is not on it.
 * Each is the list of its goes. `care` is `{ go, goes, signal }`.
 */
export async function timeGrid(backend, n, { each = PER_FRAME, ...care } = {}) {
  const { options, psi } = scene(n);
  const s = await backend.open(options);
  const timed = (work) => perStep(async (count) => {
    await breathe();
    const t = now();
    await work(count);
    return now() - t;
  }, care);
  try {
    s.load(psi);
    const step = await timed(async (steps) => {
      s.run(steps);
      await s.done();
    });
    const picture = await timed(async (frames) => {
      for (let f = 0; f < frames; f++) {
        s.run(each);
        await s.interleaved();
      }
    });
    const onCard = s.draw ? await timed(async (frames) => {
      for (let f = 0; f < frames; f++) {
        s.run(each);
        await s.draw(0.3);
      }
    }) : null;
    return { step, picture, onCard };
  } finally {
    s.destroy();
  }
}

/** Times one of kernels.js on each of `libraries`, the first of which is the reference: `[{ goes, off }]`, or `{ failed }` for one that cannot. */
export async function timeKernel(kernel, libraries, care = {}) {
  let right = null;
  const out = [];
  for (const library of libraries) {
    try {
      const work = kernel.open(library);
      const got = work();
      right ??= got;
      const goes = await perStep(async (times) => {
        await breathe();
        const t = now();
        for (let i = 0; i < times; i++) work();
        return now() - t;
      }, care);
      out.push({ goes, off: between(right, got) });
    } catch (e) {
      care.signal?.throwIfAborted();
      out.push({ failed: `could not run: ${e.message}` });
    }
  }
  return out;
}

/** The largest difference of ψ, as `interleaved` gives it, from { re, im }, against the largest value there is. */
function apart(data, { re, im }) {
  let [far, top] = [0, 0];
  for (let q = 0; q < re.length; q++) {
    far = Math.max(far, Math.hypot(re[q] - data[2 * q], im[q] - data[2 * q + 1]));
    top = Math.max(top, Math.hypot(re[q], im[q]));
  }
  return far / top;
}

/**
 * How far a free packet is from its formula after 200 steps, against its peak. The steps have no error of their own without a potential,
 * so this is the backend's rounding alone, and that of the 32-bit floats it is read back in, about 6 × 10⁻⁸.
 */
export async function exact(backend, n = 128) {
  const grid = qm.Grid2D.periodic({ n, length: 40 });
  const [x, y] = [[-3, 2], [1, 1]].map(([x0, k0]) => qm.packets.freeGaussian({ sigma0: 1.5, x0, k0 }));
  const s = await backend.open({ grid, V: new Float64Array(grid.size), dt: 0.01 });
  try {
    s.load(grid.product(x.psi(grid.x, 0), y.psi(grid.y, 0)));
    s.run(200);
    return apart(await s.interleaved(), grid.product(x.psi(grid.x, 2), y.psi(grid.y, 2)));
  } finally {
    s.destroy();
  }
}

/** The double slit as the demo has it, or with `flux` the Aharonov-Bohm demo, as the arguments of a stepper and what goes with them. */
export function slits(flux = null) {
  const s = new DoubleSlit({ flux });
  const { grid, V, dt, start, peak } = s;
  const mask = s.stepper._loss.map((v) => Math.sqrt(1 - v));
  const { tube } = SLITS;
  const A = flux === null ? null : qm.evolve2d.fluxTube({ grid, flux: -flux, radius: tube.radius, center: tube.at });
  return { options: { grid, V, dt, mask, A }, psi: start, peak, steps: Math.ceil(s.tEnd / dt) };
}

/**
 * What the quantum fluid demo opens with, by the library alone: 48 vortices in a box 228 healing lengths wide, on points one healing length
 * apart, and a loop that takes the long sound out. It looks every two steps, so once to a picture.
 */
export function fluidBox(n = 256) {
  const grid = qm.Grid2D.periodic({ n, length: n });
  const gas = qm.fluid.gas({ grid });
  const [side, dt, every] = [0.89 * n, 0.25, 2];
  const V = qm.fluid.box({ grid, side, height: 5 });
  // Places from a sequence that fills a square evenly, so that they are the same every time.
  const place = (i, by) => (((i * by) % 1) - 0.5) * 0.9 * side;
  const vortices = Array.from({ length: 48 }, (_, i) => ({ x: place(i + 0.5, 0.7548776662466927), y: place(i + 0.5, 0.5698402909980532), sign: i % 2 ? 1 : -1 }));
  const still = gas.settle(V.map((v) => Math.sqrt(Math.max(1 - v, 0))), { V, time: 4 });
  const psi = gas.settle(gas.imprint(still, { vortices, side }), { V, time: 2 });
  const loop = { density: 1, rate: (k) => 0.05 * Math.exp(-((k / 0.75) ** 6)), time: every * dt };
  return { options: { grid, V, dt, g: 1 }, psi, peak: 1, steps: 400, loop, every };
}

/**
 * A demo from start to end the way it plays, `each` steps to a picture with the wave back in the page each time. Gives the time of a
 * picture, in every tenth of a second, the last wave and what the mask took. `told` hears the share that is done.
 */
export async function play(backend, { options, psi, steps, loop = null, every }, told = () => {}, { each = PER_FRAME, signal } = {}) {
  const s = await backend.open(options);
  try {
    s.load(psi);
    if (loop) s.follow(loop, every);
    const stretches = [];
    let data;
    for (let done = 0; done < steps;) {
      // Many pictures to one reading of the clock, which in Safari only counts whole milliseconds.
      const t = now();
      let pictures = 0;
      while (done < steps && now() - t < 100) {
        s.run(Math.min(each, steps - done));
        data = await s.interleaved();
        done += each;
        pictures++;
      }
      stretches.push([(now() - t) / pictures, pictures]);
      told(Math.min(done / steps, 1));
      await breathe();
      signal?.throwIfAborted();
    }
    // The last stretch is a short one, so it does not count if there are others.
    const full = stretches.length > 1 ? stretches.slice(0, -1) : stretches;
    return { picture: full.map(([ms]) => ms), wave: data, taken: await s.absorbed() };
  } finally {
    s.destroy();
  }
}

/** Two results of `play` against each other: the wave and the clicks, against their peaks, and the share of the atoms that `run` gained or lost. */
export function compare({ options: { grid }, psi }, right, run) {
  const { size } = grid;
  const half = (data, k) => Float64Array.from({ length: size }, (_, q) => data[2 * q + k]);
  let [click, most] = [0, 0];
  for (let q = 0; q < size; q++) {
    click = Math.max(click, Math.abs(right.taken[q] - run.taken[q]));
    most = Math.max(most, right.taken[q]);
  }
  const [want, got] = [right, run].map(({ wave }) => ({ re: half(wave, 0), im: half(wave, 1) }));
  return { wave: apart(run.wave, want), clicks: most > 0 ? click / most : 0, kept: (grid.norm(got) ** 2 + grid.integrate(run.taken)) / grid.norm(psi) ** 2 - 1 };
}
