// What js_side.mjs does for labs.py.
export default ({ wasm, collapse, slits, clock }) => ({
  ionCloud: ({ squeeze, trap, t }) => {
    if (wasm) return null;
    return [[clock.SCHEMES.ion({ squeeze, trap }).overlap(t).re], [0]];
  },
  slitVelocity: ({ set, at, t }) => {
    if (wasm) return null;
    const wave = new slits.SlitWave(set);
    return [at.map((y) => wave.velocity(y, t * wave.end)), at.map(() => 0)];
  },
  slitEnds: ({ set, from }) => {
    if (wasm) return null;
    const wave = new slits.SlitWave(set);
    const all = [...from.map((y) => wave.lands.place(wave.starts.below(y))), ...from.map((y) => wave.path(y).at(-1)[1])];
    return [all, all.map(() => 0)];
  },
  photon: ({ part, ...p }) => {
    if (wasm) return null;
    const it = clock.SCHEMES.photon(p), t = part * it.end, z = it.overlap(t);
    return [[z.re, it.late(t)], [z.im, 0]];
  },
  falling: ({ t, ...p }) => {
    if (wasm) return null;
    const it = clock.SCHEMES.falling(p);
    return [[it.lead(t), it.total], [0, 0]];
  },
  twin: ({ t, ...p }) => {
    if (wasm) return null;
    const it = clock.SCHEMES.twin(p);
    return [t.map(it.lead), t.map(() => 0)];
  },
  erf: ({ x }) => {
    if (wasm) return null;
    return [x.map(collapse.erf), x.map(() => 0)];
  },
});
