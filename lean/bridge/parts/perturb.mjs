// What js_side.mjs does for perturb.py.
export default async ({ qm, wasm, c }) => {
  const lab = wasm ? {} : await import(new URL("../../../demos/parts/perturbed.js", import.meta.url).href);
  const plain = (list) => [list, list.map(() => 0)];
  return {
    perturb: ({ H0, V, level, order, within, strength, upTo }) => {
      const z = qm.perturb.expand(H0, c(V), { level, order, within });
      const all = [...z.h, ...z.states], tail = [...z.energies, ...z.at(strength, { order: upTo }).values];
      return [[...all.flatMap((m) => [...m.re]), ...tail], [...all.flatMap((m) => [...m.im]), ...tail.map(() => 0)]];
    },
    mixing: ({ H0, V, level }) => {
      const z = qm.perturb.mixing(H0, c(V), { level });
      return [[...z.amplitudes.re, ...z.parts], [...z.amplitudes.im, ...z.parts.map(() => 0)]];
    },
    twoLevels: ({ coupling, lean, t }) => {
      if (wasm) return null;
      const run = new lab.Perturbed({ system: "two", coupling, lean, far: 1, level: 1, within: 0, order: 4 });
      run.seek(t);
      const { energy, reach } = run.frame();
      return plain([energy, reach.radius, Math.abs(reach.angles[0])]);
    },
  };
};
