// What js_side.mjs does for quantum_field.py.
export default ({ qm, c }) => {
  const real = (list) => [Array.from(list), Array.from(list, () => 0)];
  const grid = ({ n, length, center }) => qm.Grid.periodic({ n, length, center });
  return {
    field: ({ m, phi, pi, normals, at, t, ...p }) => {
      const f = qm.field.scalar({ mass: m, c: p.c, hbar: p.hbar }), g = grid(p), [u, v, z] = [phi, pi, normals].map((l) => Float64Array.from(l));
      const e = f.evolve(u, v, g, t);
      return real([f.gap, ...at.map((k) => f.frequency(k)), ...at.map((k) => f.velocity(k)), ...e.phi, ...e.pi, ...f.energy(u, v, g), ...f.correlation(g), ...f.sample(z, g), f.zeroPoint(g)]);
    },
    fieldQuanta: ({ m, psi, alone, t, ...p }) => {
      const f = qm.field.scalar({ mass: m, c: p.c, hbar: p.hbar }), g = grid(p), r = f.ripple(c(psi), g, t);
      return real([...f.quanta(r.phi, r.pi, g)].map((v, i) => (alone[i] ? v : 0)).concat(f.particle(c(psi), g, t).energy.reduce((a, b) => a + b, 0) * g.dx));
    },
  };
};
