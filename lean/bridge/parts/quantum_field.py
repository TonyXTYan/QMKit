"""Holds the code against Field. See `../compare.py`."""
import numpy as np

import quantum_field_model as M


def cases(case, rng, qmkit, modules, wave, split):
    for n in (1, 2, 5, 8, 15, 16, 33):
        for m in (0.0, rng.uniform(.1, 4)):
            (c, hb), L, center, t = rng.uniform(.4, 2, 2), rng.uniform(3, 20), rng.uniform(-3, 3), rng.uniform(-6, 6)
            f, g = M.Scalar(m, c, hb), M.Grid(n, L, center - L / 2)
            phi, pi, z, psi, at = *rng.normal(size=(3, n)), wave(n), rng.uniform(.1, 5, 4) * [1, -1, 1, -1]
            later, rate = M.field(f, g, g.toK(phi), g.toK(pi), t)
            want = [f.gap, *f.freq(at), *f.speed(at), *np.real(later), *np.real(rate), *M.density(f, g, phi, pi), *np.real(M.alike(f, g)), *np.real(M.share(f, g, z)), M.atRest(f, g)]

            def run(qm):
                a, b = qm.field.scalar(mass=m, c=c, hbar=hb), qm.Grid.periodic(n, L, center)
                e = a.evolve(phi, pi, b, t)
                return [a.gap, *np.asarray(a.frequency(at)), *np.asarray(a.velocity(at)), *e["phi"], *e["pi"], *a.energy(phi, pi, b), *a.correlation(b), *a.sample(z, b), a.zero_point(b)]

            sent = dict(m=m, c=c, hbar=hb, n=n, length=L, center=center, t=t)
            case(f"field n={n}", want, run, ["field", dict(phi=phi.tolist(), pi=pi.tolist(), normals=z.tolist(), at=at.tolist(), **sent)], 1e-10)

            # quanta_of, ripple_turns and particle_energy: what the ripple of psi holds is |psi(k)|² dk in each wave, and both have the energy Σ ħω|psi(k)|² dk
            w, a = f.freq(g.k), g.toK(psi)
            if not np.any(w):                                                          # one point and no mass: nothing is left to hold a particle
                continue
            kept = np.where(w > 0, abs(a) ** 2, 0) * g.dk
            alone = np.arange(n) != 0 if n % 2 == 0 else np.arange(n) >= 0             # an even grid has no partner for its shortest wave
            fair = [*np.where(alone, kept, 0), hb * np.sum(w * kept)]

            def back(qm):
                b, s = qm.Grid.periodic(n, L, center), qm.field.scalar(mass=m, c=c, hbar=hb)
                r = s.ripple(psi, b, t)
                return [*np.where(alone, s.quanta(r["phi"], r["pi"], b), 0), np.sum(s.particle(psi, b, t)["energy"]) * b.dx]

            case(f"field quanta n={n}", fair, back, ["fieldQuanta", dict(psi=split(psi), alone=alone.tolist(), **sent)], 1e-10)
