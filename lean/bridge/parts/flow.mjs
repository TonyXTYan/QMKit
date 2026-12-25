// What js_side.mjs does for flow.py.
export default ({ qm, c, out }) => ({
  hubbard: ({ atoms, sites, J, U, ring, hbar, psi, t }) => out(qm.hubbard.chain({ atoms, sites, J, U, ring, hbar }).evolve(c(psi), t)),
  spinEvolve: ({ psi, t, field, twist }) => out(qm.spin.evolve(c(psi), { t, field, twist })),
  master: ({ H, jumps, hbar, rho, t }) => out(qm.lindblad.evolve({ H: c(H), jumps: jumps.map(c), rho: c(rho), times: [t], hbar })[0]),
  steady: ({ H, jumps, hbar }) => out(qm.lindblad.steady({ H: c(H), jumps: jumps.map(c), hbar })),
  run: ({ H, jumps, hbar, psi, t, numbers }) => {
    const all = numbers.slice(), { states, clicks } = qm.lindblad.trajectory({ H: c(H), jumps: jumps.map(c), psi: c(psi), times: [t], random: () => all.shift(), hbar });
    const when = clicks.flatMap(({ t: at, jump }) => [at, jump]);
    return [[...states[0].re, ...when], [...states[0].im, ...when.map(() => 0)]];
  },
  pulse: ({ order, rabi, width, shape, zeros, tones, offset, times, at }) => {
    const pulse = qm.bragg.pulse({ order, rabi, width, shape, zeros, tones }), { orders, re, im } = pulse.amplitudes(offset, at);
    const drive = times.map((t) => pulse.drive(t)), two = [pulse.start, qm.bragg.effectiveRabi({ order, rabi }), qm.bragg.twoLevel({ order, rabi, time: width, offset })];
    return [[...re, ...drive.map((z) => z.re), ...two], [...im, ...drive.map((z) => z.im), ...two.map(() => 0)]];
  },
  changing: ({ A, B, C, psi, t, hbar }) => {
    const [a, b, d] = [A, B, C].map(c), mix = (x, y, z, s) => x.map((v, i) => v + Math.sin(3 * s) * y[i] + s * s * z[i]);
    const H = (s) => ({ re: mix(a.re, b.re, d.re, s), im: mix(a.im, b.im, d.im, s) });
    return out(qm.levels.evolve({ H, psi: c(psi), times: [t], hbar })[0]);
  },
  lines: ({ first, second }) => {
    const { values, vectors } = qm.levels.follow({ H: (x) => c(x < 0.5 ? first : second), values: [0, 1] });
    return [[...values[1], ...vectors[1].re], [...Array.from(values[1], () => 0), ...vectors[1].im]];
  },
});
