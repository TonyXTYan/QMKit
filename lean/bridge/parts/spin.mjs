// What js_side.mjs does for spin.py.
export default ({ qm, c, out }) => ({
  spinTurn: ({ j, angle }) => {
    const { x, y, z } = qm.spin.matrices(j), d = qm.spin.rotation({ j, angle });
    return [[...x.re, ...y.re, ...z.re, ...d], [...x.im, ...y.im, ...z.im, ...d.map(() => 0)]];
  },
  twisted: ({ n, angle }) => {
    const psi = qm.spin.twisted({ n, angle }), { mean, least, most, tilt } = qm.spin.twist({ n, angle });
    return [[...psi.re, mean, least, most, tilt], [...psi.im, 0, 0, 0, 0]];
  },
  moments: ({ state }) => {
    const { arrow, spread } = qm.spin.moments(c(state)), { mean, least, most, tilt } = qm.spin.squeezing(c(state));
    const all = [...arrow, ...Array.from(spread).flatMap((row) => Array.from(row)), mean, least, most, tilt];
    return [all, all.map(() => 0)];
  },
  coherent: ({ alpha, size }) => {
    const s = qm.fock.coherent({ re: alpha[0], im: alpha[1] }, size), chances = qm.fock.poisson(alpha[0] ** 2 + alpha[1] ** 2, Array.from({ length: size }, (_, n) => n));
    return [[...s.re, s.lost, ...chances], [...s.im, 0, ...Array.from(chances, () => 0)]];
  },
  lower: ({ size }) => out(qm.fock.lower(size)),
  modes: ({ sizes }) => { const all = qm.fock.modes(sizes); return [all.flatMap((m) => [...m.re]), all.flatMap((m) => [...m.im])]; },
  fermions: ({ modes }) => { const all = qm.fock.fermions(modes); return [all.flatMap((m) => [...m.re]), all.flatMap((m) => [...m.im])]; },
  beamSplitter: ({ psi, sizes, theta, phase }) => { const s = qm.fock.beamSplitter(c(psi), { sizes, theta, phase }); return [[...s.re, s.lost], [...s.im, 0]]; },
});
