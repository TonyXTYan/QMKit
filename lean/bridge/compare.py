"""Holds QMKit's code against the definitions that the Lean theorems are about: `python3 lean/bridge/compare.py`.

Lean proves statements about the formulas in `model.py`, in exact arithmetic. This is the other half: that the code computes
those formulas, to rounding, on random inputs: even and odd sizes, with masks and with a vector potential. It samples; it does
not prove. It needs NumPy and Node, no Lean, and writes nothing.

It runs the Python and JavaScript tracks as they stand in the repository, and the Rust track where its two bindings are built:
the module `qmkit_rs`, if this Python has it, and the WebAssembly file. `tools/check_all.sh` builds both and sets
QMKIT_STRICT=1, with which a missing one is an error. Another copy of QMKit can be given as the argument.
"""
import json
import os
import subprocess
import sys

import numpy as np

import model as M

here = os.path.dirname(os.path.abspath(__file__))
root = os.path.abspath(sys.argv[1]) if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(here))
sys.path.insert(0, os.path.join(root, "python"))
import qmkit                                                                      # noqa: E402

strict = os.environ.get("QMKIT_STRICT") == "1"
modules, scripts = {"Python": qmkit}, {"JavaScript": ["js/qmkit.js"]}
try:
    import qmkit_rs
    modules["Rust in Python"] = qmkit_rs
except ImportError:
    if strict:
        raise
wasm = "rust/target/wasm32-unknown-unknown/release/qmkit_wasm.wasm"
if os.path.exists(os.path.join(root, wasm)):
    scripts["Rust in WebAssembly"] = ["rust/qmkit-wasm/js/qmkit_wasm.js", wasm]
elif strict:
    sys.exit("the WebAssembly build is missing")

rng = np.random.default_rng(20261223)
wave = lambda shape: rng.normal(size=shape) + 1j * rng.normal(size=shape)
split = lambda z: [np.real(z).ravel().tolist(), np.imag(z).ravel().tolist()]
jobs, rows = [], []


def case(label, want, py, js, scale=None):
    jobs.append(js)
    rows.append((label, np.asarray(want).ravel(), {name: np.asarray(py(qm)).ravel() for name, qm in modules.items()} if py else {}, scale))


for n in (1, 2, 3, 5, 8, 15, 16, 31, 64, 100, 128):
    psi, L, x0 = wave(n), rng.uniform(1, 30), rng.uniform(-9, 9)
    g = M.Grid(n, L, x0); center = x0 + L / 2
    case(f"dft n={n}", M.dft(psi), lambda qm: np.fft.fft(psi), ["fft", dict(psi=split(psi))])
    case(f"toK n={n}", g.toK(psi), lambda qm: qm.Grid.periodic(n, L, center).to_k(psi), ["toK", dict(n=n, length=L, center=center, psi=split(psi))])
    phi = g.toK(psi)                                                              # fromK_toK: this must give psi back
    case(f"fromK n={n}", psi, lambda qm: qm.Grid.periodic(n, L, center).from_k(phi), ["fromK", dict(n=n, length=L, center=center, psi=split(phi))])
    m, hb, dt, V = rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(-.1, .1), rng.normal(size=n) * 5
    for mask in (None, rng.uniform(0, 1, n)):
        g0 = M.Grid(n, L, -L / 2); th = g0.kineticAngle(m, hb, dt); want = psi
        for _ in range(4):
            want = M.step(-V * dt / (2 * hb), lambda f: M.turnBins(th, f), want) * (1 if mask is None else mask)
        case(f"evolve1d n={n} mask={mask is not None}", want,
             lambda qm: qm.evolve1d.split_step(qm.Grid.periodic(n, L), V, dt, m, hb, mask).step(psi, 4),
             ["step1", dict(n=n, length=L, V=V.tolist(), dt=dt, m=m, hbar=hb, steps=4, mask=None if mask is None else mask.tolist(), psi=split(psi))])


def gauge(A, g, axis, hb):
    """Λ/ħ and the mean of A on every line, from A's links: the running integral of A less its mean."""
    A = np.moveaxis(A, axis, 0); n = g.n
    link = np.array([g.dx * (13 * (A[i] + A[(i + 1) % n]) - A[i - 1] - A[(i + 2) % n]) / 24 for i in range(n)])
    mean = link.sum(0) / g.L
    lam = np.array([link[:i].sum(0) - mean * g.dx * i for i in range(n)]) / hb
    k = np.array([M.freq(n, b) * g.dk for b in range(n)])
    return np.moveaxis(lam, 0, axis), lambda m, dt: np.moveaxis(-(hb * k[:, None] - mean) ** 2 * dt / (2 * m * hb), 0, axis)


for n in ((2, 4), (8, 8), (16, 8), (4, 32), (32, 16)):
    L = tuple(rng.uniform(3, 20, 2)); psi = wave(n); gx, gy = M.Grid(n[0], L[0], -L[0] / 2), M.Grid(n[1], L[1], -L[1] / 2)
    m, hb, dt, V, w = rng.uniform(.5, 2), rng.uniform(.5, 2), .03, rng.normal(size=n) * 5, rng.uniform(0, 1, n)
    for with_A in (False, True):
        A = rng.normal(size=(2, *n)) if with_A else None
        if with_A:
            (Lx, tx), (Ly, ty) = gauge(A[0], gx, 0, hb), gauge(A[1], gy, 1, hb)
            K = lambda f: M.turn(Lx, M.kineticA(Lx, Ly, tx(m, dt / 2), ty(m, dt), M.turn(-Lx, f)))
        else:
            K = lambda f: M.kinetic2D(gx.kineticAngle(m, hb, dt), gy.kineticAngle(m, hb, dt), f)
        s = (psi, np.zeros(n))
        for _ in range(3):
            s = M.bookStep(w, -V * dt / (2 * hb), K, s)

        def run(qm):
            lost = np.zeros(n)
            out = qm.evolve2d.split_step(qm.Grid2D.periodic(n, L), V, dt, m, hb, w, None if A is None else tuple(A)).step(psi, 3, lost)
            return np.concatenate([out.ravel(), lost.ravel()])

        case(f"evolve2d n={n} A={with_A}", np.concatenate([s[0].ravel(), s[1].ravel()]), run,
             ["step2", dict(n=n, length=L, V=V.ravel().tolist(), dt=dt, m=m, hbar=hb, steps=3, mask=w.ravel().tolist(),
                            A=None if A is None else [a.ravel().tolist() for a in A], psi=split(psi))])

margin = 0.0
for _ in range(12):
    t1, t2, m, hb = rng.uniform(.3, 3, 4); a, b = rng.uniform(-3, 3, 2); y = rng.uniform(-6, 6, 40)
    args = dict(t1=t1, t2=t2, m=m, hbar=hb, a=a, b=b)
    case("paths arrow", M.arrow(m, hb, t1, t2, a, y, b), lambda qm: qm.paths.kinked(t1, t2, m, hb).arrow(a, y, b), ["arrow", dict(args, y=y.tolist())])
    z, s, K = M.zone(m, hb, t1, t2), M.straight(t1, t2, a, b), M.kernel(m, hb, t1 + t2, a, b)
    R = z * rng.uniform(.2, 8); u = np.linspace(-R, R, 400001); f = M.arrow(m, hb, t1, t2, a, s + u, b)
    total = (f.sum() - (f[0] + f[-1]) / 2) * (u[1] - u[0])                        # the integral of kinks_error
    case("paths opening", [total], lambda qm: qm.paths.kinked(t1, t2, m, hb).opening(a, b, s - R, s + R), ["opening", dict(args, y0=s - R, y1=s + R)], 1e-8)
    margin = max(margin, abs(total - K) / (2 / np.pi * z / R * abs(K)))

for _ in range(12):
    k, eta, hot, w, m, hb, g = [*rng.uniform(.05, 1, 3), *rng.uniform(.4, 2.5, 3), rng.uniform(.1, 4)]
    a, s, dt = M.Atom(k, eta, hot, w, m, hb), rng.uniform(-.3, 1) * w**2, rng.uniform(.6, 2)
    setting = dict(strength=k, efficiency=eta, heating=hot, omega=w, m=m, hbar=hb)
    where, spread = rng.uniform(-2, 2, 2), hb * rng.uniform(.8, 3, 2)
    start = dict(x=where[0], p=where[1], xx=spread[0], pp=spread[1], xp=hb * rng.uniform(-.5, .5))
    record, force = rng.normal(), rng.normal()
    c, sn, (fx, fp, fy) = np.cos(w * dt), np.sin(w * dt), a.push(dt)
    xx, pp, xp, gx, gp = a.after(dt, start["xx"], start["pp"], start["xp"])
    off = record * dt - (sn / w * where[0] + (1 - c) / (m * w * w) * where[1] + fy * force)
    want = [a.xx, a.pp, a.xp, a.purity, a.floor, a.usual(g), a.energy(g, a.usual(g)), *a.wander(g, s), a.energy(g, s),
            c * where[0] + sn / (m * w) * where[1] + fx * force + gx * off, -m * w * sn * where[0] + c * where[1] + fp * force + gp * off, xx, pp, xp]

    def run(qm):
        atom, five = qm.feedback.oscillator(k, eta, hot, w, m, hb), ("x", "p", "xx", "pp", "xp")
        usual, other, v = atom.control(g), atom.control(g, s), atom.variances
        after = atom.stepper(dt).follow(start, record, force)
        return [*(v[q] for q in five[2:]), atom.purity, atom.floor, usual.stiffness, usual.energy, *(other.wander[q] for q in five[2:]), other.energy, *(after[q] for q in five)]

    case("feedback", want, run, ["feedback", dict(setting=setting, gain=g, stiffness=s, dt=dt, start=start, record=record, force=force)])

for n, count in ((2, 1), (2, 2), (3, 1), (3, 3), (4, 2)):
    A, F = wave((n, n)), wave((n, n)); H, F = A + A.conj().T, F + F.conj().T
    jumps, eta, y, u = [wave((n, n)) / 2 for _ in range(count)], rng.uniform(.1, 1, count), rng.normal(size=count) * 3, rng.normal()
    B = wave((n, n)); rho = B @ B.conj().T; rho /= np.trace(rho).real
    dt, hb = .1, rng.uniform(.6, 1.6)
    want = M.watchedStep(H + u * F, list(zip(jumps, eta, y)), dt, hb, rho)
    case(f"monitor n={n} jumps={count}", want, lambda qm: qm.lindblad.monitor(H, jumps, dt, eta, [F], hb).follow(rho, y, [u]),
         ["monitor", dict(H=split(H), jumps=[split(L) for L in jumps], dt=dt, efficiency=eta.tolist(), drives=[split(F)], hbar=hb, rho=split(rho), record=y.tolist(), drive=[u])])

for n, dx, turns in ((8, 0.8, 0), (16, 1.0, 0), (16, 1.0, 2), (32, 0.6, 3)):                 # js/fluid.js, which only the demo has
    dt, every, steps, rate, last = 0.2 * dx * dx, max(turns, 1), 3 * max(turns, 1) + 1, 0.08, 1.4
    wild, V = wave((n, n)) / 2, rng.normal(size=(n, n))
    f = M.Fluid(n, dx, dt)
    psi, U = f.run(wild, V, steps, (lambda k: rate if k < last else 0.0) if turns else None, every)
    case(f"fluid n={n} loop={turns > 0}", np.concatenate([psi.ravel(), U.ravel()]), None,
         ["fluid", dict(n=n, dx=dx, dt=dt, V=V.ravel().tolist(), psi=split(wild), steps=steps, rate=rate if turns else 0, last=last, every=every)], 1e-9)
    rings, whole = f.spectra(wild)
    case(f"spectra n={n}", np.concatenate([*rings, whole]), None, ["spectra", dict(n=n, dx=dx, dt=dt, psi=split(wild))], 1e-9)

for n, dx in ((4, 0.9), (8, 0.7), (16, 1.1), (32, 0.6)):                                       # `fluid` and `evolve2d` with a push, which every track has
    dt, time, rate, last = 0.2 * dx * dx, rng.uniform(.1, .3), rng.uniform(.01, .1), 1.4
    wild, V, then = wave((n, n)) / 2, rng.normal(size=(n, n)), [np.abs(wave((n, n))) ** 2 for _ in range(2)]
    k = rng.uniform(.1, 5, 4)
    f = M.Fluid(n, dx, dt)
    gamma = np.where((f.k > 0) & (f.k < last), 2 * rate / np.where(f.k > 0, f.k, 1) ** 2, 0)
    want = np.concatenate([f.run(wild, V, 3)[0].ravel(), M.answer(gamma, (then[1] - then[0]) / time).real.ravel(), *f.spectra(wild)[0], [M.longestStep(dx)],
                           [M.lookLimit(w, time) for w in k * np.sqrt(1 + k**2 / 4)]])

    def run(qm):
        grid = qm.Grid2D.periodic(n, n * dx)
        gas = qm.fluid.gas(grid)
        loop, parts = gas.loop(lambda q: rate if q < last else 0.0, time), gas.spectra(wild)
        loop.look(then[0])
        return np.concatenate([np.ravel(qm.evolve2d.split_step(grid, V - 1, dt, g=1.0).step(wild, 3)), np.ravel(loop.look(then[1])),
                               parts["sound"], parts["vortical"], parts["pressure"], [gas.longest_step], gas.fastest_fading(k, time)])

    case(f"a fluid in the library n={n}", want, run, ["gas", dict(n=n, length=n * dx, dt=dt, time=time, rate=rate, last=last, V=(V - 1).ravel().tolist(),
                                                                   psi=split(wild), then=[d.ravel().tolist() for d in then], k=k.tolist())])

for _ in range(6):
    dx, w, t = rng.uniform(.3, 2), rng.uniform(.2, 4), rng.uniform(.1, 1)
    case("fluid limits", [M.longestStep(dx), M.lookLimit(w, t), M.followedLimit(w, t)], None, ["limits", dict(dx=dx, w=w, t=t)])
    known = 10 ** rng.uniform(-2, 3)                                                             # from faint light to light far stronger than the wave
    case("fluid camera", M.steadyGains(w, t, known), None, ["gains", dict(w=w, t=t, known=known)])

levels = []
for n, kind in ((1, "flat"), (2, "flat"), (3, "flat"), (7, "flat"), (8, "flat"), (24, "wells"), (40, "wells"), (24, "noise"), (40, "noise"), (32, "far")):
    a, m, hb = ((n + 1) / 2, 1.0, 1.0) if kind == "flat" else (rng.uniform(2, 6), rng.uniform(.5, 2), rng.uniform(.5, 2))    # flat ones meet pivots of 0
    x = qmkit.Grid.dirichlet(n, -a, a); count = min(n, 6)
    V = {"flat": np.zeros(n), "wells": np.where(abs(x.x) < a / 4, 1e4, 0.0), "noise": rng.normal(size=n) * 20, "far": rng.normal(size=n) - 1e6}[kind]
    t = hb * hb / (2 * m * x.dx * x.dx)
    want, bound = M.lowest(V + 2 * t, t, count)
    levels.append((len(rows), V + 2 * t, t, bound))
    case(f"levels n={n} {kind}", want, lambda qm: qm.solve1d.eigen(V, qm.Grid.dirichlet(n, -a, a), m, hb, count)["energies"],
         ["levels", dict(n=n, end=a, V=V.tolist(), m=m, hbar=hb, count=count)])

for name, files in scripts.items():
    out = subprocess.run(["node", os.path.join(here, "js_side.mjs"), *(os.path.join(root, f) for f in files)], input=json.dumps(jobs),
                         capture_output=True, text=True)
    if out.returncode:
        sys.exit(f"{name}: {out.stderr}")
    for (_, _, got, _), js in zip(rows, json.loads(out.stdout), strict=True):
        if js is None:
            continue
        z = np.atleast_1d(np.asarray(js[0]) + 1j * np.asarray(js[1]))
        got[name] = np.concatenate([z, js[2]]) if len(js) == 3 else z

worst, bad = {name: 0.0 for name in (*modules, *scripts)}, 0
for label, want, got, tol in rows:
    for name, values in got.items():
        error = np.max(np.abs(values - want)) / np.max(np.abs(want))
        if tol is None:
            worst[name] = max(worst[name], error)
        if not error < (tol or 1e-11):
            bad += 1
            print("DIFFERS", name, label, error)
skipped = 0
for at, d, t, bound in levels:                                                                   # lowest_rounded, for the tracks that count and halve
    for name, values in rows[at][2].items():
        if name != "Python":                                                                     # that one asks LAPACK
            skipped += sum(not M.surrounds(d, t, E.real, b, i) for i, (E, b) in enumerate(zip(values, bound, strict=True)))
print(f"{len(rows)} cases, {bad} differences. Largest relative error: " + ", ".join(f"{k} {v:.1e}" for k, v in worst.items()))
print(f"Largest cut-off error of the path integral, as a share of the proved bound: {margin:.2f}")
print(f"Levels out of place by more than the proved bound, by a count in fractions: {skipped}")
sys.exit(1 if bad or margin > 1 or skipped else 0)
