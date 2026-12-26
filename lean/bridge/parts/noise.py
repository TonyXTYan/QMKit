"""Holds `demos/parts/qubit-noise.js` and `demos/parts/ball-image.js` against Noise, NoiseRuns and NoiseCloud. See `../compare.py`."""
import numpy as np

import noise_model as M


def cases(case, rng, qmkit, modules, wave, split):
    def ball():
        r = rng.normal(size=3)
        return r / np.hypot.reduce(r)
    for t in (0.01, .7, 6):                                                        # dephased, depolarised, damped with fades_only
        r = ball() * rng.uniform(); a, b, d, w = *rng.uniform(.1, 2, 3), rng.uniform(0, .5)
        want = [M.dephased(r, a, k, t) for k in range(3)] + [M.depolarised(r, b, t), M.damped(r, d, w, t), M.damped(r, d, 0, t)]
        case("noise: the whole ball", np.concatenate(want), None, ["balls", dict(r=r.tolist(), a=a, b=b, d=d, w=w, t=t)])
    a = np.linspace(0, .1, 21)                                                     # four_steps
    v = np.array([M.shake(q) for q in a])
    assert np.allclose(M.shrink(v), np.exp(-a), atol=1e-15, rtol=0) and np.all(v <= a)
    case("noise: how far a turn from all sides goes", v, None, ["shakes", dict(a=a.tolist())])
    f32 = lambda q: np.asarray(q, np.float32).astype(float)
    for which in range(6):                                                         # turn_eq and the leaks, in the order of a step
        n, dt = 40, .05
        rates = np.where([which in (0, 4), which in (1, 4, 5), which in (2, 3, 4)], rng.uniform(.5, 2, 3), 0)
        w, turning, axis = (0 if which == 2 else .3), (.8 if which > 3 else 0), int(rng.integers(3))
        start, luck = np.array([f32(ball()) for _ in range(n)]), f32(np.concatenate([rng.normal(size=(n, 4)), rng.uniform(size=(n, 4))], 1))
        luck[::4, 4] *= .02                                                        # some that surely jump
        lost, swing, ax = 1 - np.exp(-rates[2] * dt / 2), -np.pi * turning * dt, np.eye(3)[axis]
        want = []
        for r, q in zip(start, luck):
            half = lambda r: M.turn(np.array([0, 0, 1.]), r, np.cos(swing), np.sin(swing))
            r = half(M.leak(r, lost, w, q[4], q[5]))
            blur = np.sqrt(2 * rates[0] * dt) * q[0]
            r = M.turn(ax, r, np.cos(blur), np.sin(blur))
            by = np.sqrt(M.shake(rates[1] * dt)) * q[1:4]
            long = np.sqrt(by @ by)
            if long: r = M.turn(by / long, r, np.cos(long), np.sin(long))
            r = M.leak(half(r), lost, w, q[6], q[7])
            assert np.isclose(r @ r, 1)                                            # turn_keeps, leak_pure, leak_pure_warm
            want += [*r]
        case("noise: a step of single qubits", want, None, ["singles", dict(start=start.tolist(), luck=luck.ravel().tolist(), dephase=rates[0], depolarise=rates[1],
             damp=rates[2], warm=w, turning=turning, axis="xyz"[axis], dt=dt)], 1e-6)
    for K in (2, 3, 6, 20):                                                        # thick_eq, seen_through
        yaw, pitch = rng.uniform(0, 6), rng.uniform(-1, 1); m, b = rng.normal(size=(3, 3)) * .5, rng.normal(size=3) * .2
        x, y = rng.uniform(-.5, .5, (2, 12))
        right, up = [np.cos(yaw), np.sin(yaw), 0], [-np.sin(yaw) * np.sin(pitch), np.cos(yaw) * np.sin(pitch), np.cos(pitch)]
        s = M.share(right @ m, up @ m, x, y)
        assert np.allclose(M.thick(K - 2, 1 - s), np.maximum(1 - s, 0)**(K - 1.5))
        case("noise: how thick the cloud is", np.concatenate([s, M.thick(K - 2, 1 - s), M.thick(K - 2, 1 - np.linspace(0, 1.2, 13))]), None,
             ["cloud", dict(yaw=yaw, pitch=pitch, m=m.ravel().tolist(), b=b.tolist(), x=x.tolist(), y=y.tolist(), K=K)], 1e-7)
