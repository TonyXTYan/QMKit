// The orbital sculptor, against closed forms and sums over the cloud.
//
//     node tests/js/demos/sculptor.test.mjs

import { test } from "node:test";
import assert from "node:assert/strict";
import { $, parse, settle } from "../page.mjs";
import { mount } from "../../../demos/index.js";
import { places } from "../../../demos/kit/volume.js";
import { CLAY, N, Sculpture, amplitudes } from "../../../demos/sculptor.js";
import * as qm from "../../../js/qmkit.js";

const near = (a, b, tolerance, words = "") => assert.ok(Math.abs(a - b) <= tolerance, `${words} got ${a}, wanted ${b} ± ${tolerance}`);

// --- the sculptor ------------------------------------------------------------------------------------------------------------------------
const mix = (some) => ({ ...Object.fromEntries(Object.keys(CLAY).map((k) => [k, 0])), ...some });
test("the shares of a mixture add up to one, and a minus sign turns a state over", () => {
  const c = amplitudes(mix({ s2: 30, p0: -40 }));
  near(c.s2, 0.6, 1e-12);
  near(c.p0, -0.8, 1e-12);
  assert.ok(Object.values(amplitudes(mix({}))).every((v) => v === 0));
  const it = new Sculpture(mix({}));
  assert.ok(it.frame().block.every((v) => v === 0) && it.beat === null);
});
test("the block holds the mixture at its places, and its phases run with the energies", () => {
  const it = new Sculpture(mix({ p0: 60, d2: 80 }));
  const atom = qm.hydrogen();
  const { reach } = it.samples;
  const at = places(N);
  const [i, j, k] = [20, 33, 38];
  const where = [i, j, k].map((v) => [at[v] * reach]);
  const [p, d] = [CLAY.p0, CLAY.d2].map((s) => atom.psi(s, ...where));
  const ratio = (atom.energy(2) - atom.energy(3)) / (qm.CONSTANTS?.fs ?? 1);
  assert.ok(ratio < 0);
  for (const share of [0, 0.25, 0.5]) {
    it.seek(share * it.beat);
    const [cos, sin] = [Math.cos(2 * Math.PI * share), -Math.sin(2 * Math.PI * share)]; // e^{−i(E₃−E₂)t} after a share of a beat
    const block = it.block();
    const q = 2 * ((k * N + j) * N + i);
    const re = 0.6 * p.re[0] + 0.8 * (d.re[0] * cos - d.im[0] * sin);
    const im = 0.6 * p.im[0] + 0.8 * (d.re[0] * sin + d.im[0] * cos);
    near(block[q] * it.scale, re, 1e-6 * Math.hypot(re, im) + 1e-9);
    near(block[q + 1] * it.scale, im, 1e-6 * Math.hypot(re, im) + 1e-9);
  }
  // 2 → 3 is the Balmer α line: 656 nm, a period of 2.19 fs.
  near(it.beat, 2.19, 0.005);
});
test("the mean position is the integral over the cloud", () => {
  const it = new Sculpture(mix({ s2: 50, p0: 60, pp: 20, d0: -40, f3: 30 }));
  // A grid of its own, of midpoints in a wide cube: the block's places are too few far out.
  const atom = qm.hydrogen();
  const n = 96;
  const wide = 60;
  const d = (2 * wide) / n;
  const axis = Float64Array.from({ length: n }, (_, q) => (q + 0.5) * d - wide);
  const size = n ** 3;
  const [x, y, z] = [0, 1, 2].map((a) => Float64Array.from({ length: size }, (_, q) => axis[Math.floor(q / n ** a) % n]));
  const t = 0.7;
  const [re, im] = [new Float64Array(size), new Float64Array(size)];
  for (const k of it.used) {
    const psi = atom.psi(CLAY[k], x, y, z);
    const level = it.levels.find((l) => l.n === CLAY[k][0]);
    const a = -(level.energy - it.levels[0].energy) * t * (2 * Math.PI) / ((atom.energy(4) - atom.energy(3)) * it.beat);
    for (let q = 0; q < size; q++) {
      re[q] += it.c[k] * (psi.re[q] * Math.cos(a) - psi.im[q] * Math.sin(a));
      im[q] += it.c[k] * (psi.re[q] * Math.sin(a) + psi.im[q] * Math.cos(a));
    }
  }
  const mean = [0, 0, 0];
  let norm = 0;
  for (let q = 0; q < size; q++) {
    const p = (re[q] ** 2 + im[q] ** 2) * d ** 3;
    norm += p;
    mean[0] += p * x[q];
    mean[1] += p * y[q];
    mean[2] += p * z[q];
  }
  near(norm, 1, 4e-3, "norm"); // points 1.25 a₀ apart miss a little of the peak that 2s has at the nucleus
  it.mean(t).forEach((v, a) => near(v, mean[a], 0.01, "xyz"[a]));
  assert.ok(Math.hypot(...mean) > 1);
});
test("states of one energy stand still, and the planet's lump goes round", () => {
  const still = new Sculpture(mix({ s2: 70, p0: 70 }));
  assert.equal(still.beat, null);
  const before = still.block();
  still.advance(3);
  assert.deepEqual(still.block(), before);
  near(Math.hypot(...still.mean(0)), 3, 1e-6, "3 a₀, as in the Stark effect"); // ⟨2s|z|2p₀⟩ = −3 a₀, times 2·½
  const planet = new Sculpture(mix({ pp: 25, d2: 65, f3: 80 }));
  const angle = (t) => { const [x, y] = planet.mean(t); return Math.atan2(y, x); };
  const go = (angle(0.05 * planet.beat) - angle(0) + 3 * Math.PI) % (2 * Math.PI) - Math.PI;
  assert.ok(go > 0.2, `it goes round the way that +m says: ${go}`);
});

// --- hands -------------------------------------------------------------------------------------------------------------------------------
parse('<body><div id="a"></div></body>');

test("without WebGL 2 the sculptor's slice leaves out what is thin too", async () => {
  const view = mount($("a"), "sculptor", { play: false, params: { cut: 0 } });
  settle([$("a")]);
  await view.settled();
  const lit = () => {
    const { data } = view.main.canvas.context.images.at(-1).context.put;
    let n = 0;
    for (let q = 0; q < data.length; q += 4) n += Math.max(data[q], data[q + 1], data[q + 2]) > 8;
    return n;
  };
  const seen = [lit()];
  for (const cut of [20, 60]) {
    view.set({ cut });
    await view.settled();
    seen.push(lit());
  }
  assert.ok(seen[0] > seen[1] && seen[1] > seen[2] && seen[2] > 0, seen.join(", "));
  view.destroy();
});
