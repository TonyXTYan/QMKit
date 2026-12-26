// What js_side.mjs does for galaxy.py.
import * as galaxy from "../../../demos/parts/galaxy.js";

const real = (all) => [all, all.map(() => 0)];

export default ({ wasm }) => ({
  cusp: ({ x }) => (wasm ? null : real(x.map(galaxy.cusp))),
  lump: ({ u }) => (wasm ? null : real(u.map(galaxy.lump))),
  fading: ({ x }) => (wasm ? null : real(x.map(galaxy.fading))),
  faded: ({ size, core, r, reach }) => (wasm ? null : real([galaxy.faded((s) => size * galaxy.cusp(s / core), r, reach, 300)])),
  boost: ({ inside: hidden, total, a }) => {
    if (wasm) return null;
    const mass = (r) => (r <= 1 ? hidden : total);
    return real([galaxy.boost(mass, 2, a, 1), galaxy.boost(mass, 0.5, a, 1)]);
  },
  rolled: ({ x }) => (wasm ? null : real(x.map(galaxy.rolled))),
  mond: ({ g, a0 }) => (wasm ? null : real(g.map((v) => galaxy.mond(v, a0)))),
});
