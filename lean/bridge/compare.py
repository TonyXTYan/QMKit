"""Holds QMKit's code against the definitions that the Lean theorems are about: `python3 lean/bridge/compare.py`.

Lean proves statements about the formulas in `model.py`, in exact arithmetic. This is the other half: that the code computes
those formulas, to rounding, on random inputs: even and odd sizes, with masks and with a vector potential. It samples; it does
not prove. It needs NumPy and Node, no Lean, and writes nothing.

It runs the Python and JavaScript tracks as they stand in the repository, and the Rust track where its two bindings are built:
the module `qmkit_rs`, if this Python has it, and the WebAssembly file. `tools/check_all.sh` builds both and sets
QMKIT_STRICT=1, with which a missing one is an error. Another copy of QMKit can be given as the argument.
"""
import importlib
import json
import os
import subprocess
import sys
import zlib
from fractions import Fraction

import numpy as np

import coverage
import expectation_roundoff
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


def check_gaps(m, n, flags):
    def run(qm):
        short, long, time, result = m, n, 0, []
        for _ in range(m + n):
            step = qm.fluid.next_gap(short, long, flags[time])
            short, long = step["short"], step["long"]
            time += step["gap"]
            result.append(step["gap"])
        return [*result, short, long]

    case(f"observation gaps {m} {n}", [*M.gaps(m, n, flags), 0, 0], run,
         ["gaps", dict(m=m, n=n, flags=flags)])


gap_rng = np.random.default_rng(719)
for short in range(7):
    for long in range(7):
        check_gaps(short, long, gap_rng.choice([True, False], short + 2*long).tolist())


def check_links(label, left, right, reach, period=None, expected=None):
    def picture(v):
        return [dict(x=x, y=y, sign=s) for x, y, s in v]

    def run(qm):
        r = getattr(qm.fluid, method)(**args)
        return [len(r["before"]), len(r["after"]), *r["before"], *r["after"], *(p[k] for p in r["links"] for k in ("i", "j", "dx", "dy"))]

    args = dict(before=picture(left), after=picture(right), reach=reach, period=period)
    for method in ("link", "nearest"):
        want = M.links(**args, nearest=method == "nearest") if expected is None else expected[method]
        case(f"vortex {method} {label}", want, run, ["link", dict(args, method=method)])


def detections(k):
    return [(x, y, (-1)**s) for x, y, s in vortex_rng.integers([-12, -12, 0], [13, 13, 2], size=(k, 3)).tolist()]


# Check the binary64 contract separately from the integer model. Squaring a
# rounded reach can move it below the very distance whose root defined it.
origin = [(0, 0, 1)]
for power in (0, -600, 600):
    unit = 2.0**power
    for points, reach in (([(47, 28), (52, 17)], 60), ([(7, 6), (9, 2)], np.sqrt(85))):
        pair = [(x * unit, y * unit, 1) for x, y in points]
        for left, right in ((origin, pair), (pair, origin), (origin, pair[::-1]), (pair[::-1], origin)):
            counts = [len(left), len(right), *([len(right)] * len(left)), *([len(left)] * len(right))]
            check_links(f"tied {points} at 2^{power}", left, right, reach * unit,
                        expected=dict(link=counts, nearest=counts))
for direction in (1, -1):
    point = [(1, 5, 1)]
    left, right = (origin, point) if direction == 1 else (point, origin)
    hit, miss = [1, 1, 1, 1, 0, 0, direction, 5 * direction], [1, 1, 0, 0]
    check_links("rounded boundary", left, right, np.sqrt(26), expected=dict(link=hit, nearest=hit))
    check_links("below rounded boundary", left, right, np.nextafter(np.sqrt(26), 0), expected=dict(link=miss, nearest=miss))
# The roots round to the same value but the squares differ by one binary64 step.
pair = [(1., 2.0**-26, 1), (1., 0., 1)]
check_links("distinct squares", origin, pair, 1, expected=dict(link=[1, 2, 2, 1, 1], nearest=[1, 2, 2, 1, 1, 0, 1, 1, 0]))
check_links("distinct squares reversed", pair, origin, 1, expected=dict(link=[2, 1, 1, 1, 2], nearest=[2, 1, 1, 1, 2, 1, 0, -1, 0]))
# The scaled square alone is one for all three. Keep the range in the rank.
mixed = [(2.0**600, 0, 1), (1., 0, 1), (2.0**-600, 0, 1)]
check_links("mixed scales", origin, mixed, 2.0**600,
            expected=dict(link=[1, 3, 3, 1, 1, 1], nearest=[1, 3, 3, 1, 1, 1, 0, 2, 2.0**-600, 0]))
check_links("mixed scales reversed", mixed, origin, 2.0**600,
            expected=dict(link=[3, 1, 1, 1, 1, 3], nearest=[3, 1, 1, 1, 1, 3, 2, 0, -2.0**-600, 0]))
check_links("equal squared distances", [(0, 0, 1)], [(7, 6, 1), (9, 2, 1)], 10)
check_links("closer after tie", [(1, 0, 1), (-1, 0, 1), (0, 0, 1)], [(0, 0, 1)], 1)
check_links("crowded", [(0, 0, 1), (1, 0, 1), (4, 0, 1)], [(0, 0, 1), (2, 0, 1), (5, 0, 1), (4, 0, -1)], 1)
check_links("across two edges", [(19, -11, 1), (0, 0, -1)], [(1, 0, -1), (-19, 10, 1)], 4, [40, 24])
check_links("coincident rows", [(0, 0, 1), (0, 0, 1)], [(0, 0, 1)], 1)
check_links("coincident columns", [(0, 0, 1)], [(0, 0, 1), (0, 0, 1)], 1)
check_links("half periods", [(0, 0, 1)], [(4, 0, 1), (-4, 0, 1), (0, 5, 1), (0, -5, 1)], 3.5, [8, 10])
check_links("whole periods", [(37, -49, 1), (-33, 51, -1)], [(-2, 22, 1), (38, -20, -1)], 2, [8, 10])
# Move the reach by one binary64 step. The wrapped displacements stay exactly representable.
for side, reach in (("below", np.nextafter(1., 0.)), ("at", 1.), ("above", np.nextafter(1., 2.))):
    check_links(f"reach {side} one", [(0, 0, 1)], [(-15, 0, 1)], reach, [8, 10])
vortex_rng = np.random.default_rng(20261227)
for n in (0, 1, 3, 6, 9):
    check_links(f"n={n}", detections(n), detections(9 - n), 3, [11, 9])


def line_values(r):
    # Keep the path lengths and a nonzero scale even for a cell without crossings.
    paths = r["paths"]
    return [1 + len(paths), len(r["ambiguous"]), len(r["masked"]), *map(len, paths), *(x for path in paths for p in path for x in p), *np.ravel(r["ambiguous"])]


# Join two segments at the middle face in either direction. Six crossings have no unique pairing.
middle = [0] * 4 + [0, 1, -1, 2] + [0] * 4
six = [0, 0, 1, -2, -2, 2, 1, -1]
samples = [vortex_rng.integers(-2, 3, size=n).tolist() for n in (8, 12) * 12]
for k, q in enumerate([six, middle, [-a for a in middle], *samples]):
    args = dict(phases=[a * (2 * np.pi / 5) for a in q], shape=[2, 2, len(q) // 4])
    case(f"vortex faces {k}", line_values(M.fifths(q)), lambda qm: line_values(qm.fluid.worldlines(**args)), ["worldlines", args])

for n, dx, turns in ((8, 0.8, 0), (16, 1.0, 0), (16, 1.0, 2), (32, 0.6, 3)):                 # js/fluid.js, which only the demo has
    dt, every, steps, rate, last = 0.2 * dx * dx, max(turns, 1), 3 * max(turns, 1) + 1, 0.08, 1.4
    wild, V = wave((n, n)) / 2, rng.normal(size=(n, n))
    f = M.Fluid(n, dx, dt)
    psi, U = f.run(wild, V, steps, (lambda k: rate if k < last else 0.0) if turns else None, every)
    case(f"fluid n={n} loop={turns > 0}", np.concatenate([psi.ravel(), U.ravel()]), None,
         ["fluid", dict(n=n, dx=dx, dt=dt, V=V.ravel().tolist(), psi=split(wild), steps=steps, rate=rate if turns else 0, last=last, every=every)], 1e-9)
    rings, whole = f.spectra(wild)
    case(f"spectra n={n}", np.concatenate([*rings, whole]), None, ["spectra", dict(n=n, dx=dx, dt=dt, psi=split(wild))], 1e-9)

mode_rng = np.random.default_rng(201803)
for count in (0, 1, 2, 31, 128):
    for damping in (0, 0.25, 1, 4):
        w, dt = mode_rng.uniform(0.1, 3, 2)
        mode = dict(omega=w, rate=damping * w, q=mode_rng.normal(), p=mode_rng.normal(), dt=dt, steps=count)

        def run(qm):
            end = qm.fluid.damped_mode(**mode)
            return end["q"], end["p"], end["loss"]

        case(f"damped mode steps={count} rate/omega={damping}", M.damped_mode(**mode), run, ["dampedMode", mode])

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

grids = []
for n in (1, 2, 3, 6, 9, 14, 30, 80, 200) * 2:                                                     # the levels of a grid against the true ones
    m, hb, L, count = rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(1, 6), min(n, 6)
    c, waves = hb * hb / (2 * m), [(p, rng.normal() * 30 / p**2) for p in range(1, 6)] if len(grids) % 2 else []
    x = qmkit.Grid.dirichlet(n, -L / 2, L / 2)
    V = sum((A * np.cos(p * np.pi * (x.x / L + .5)) for p, A in waves), np.zeros(n))
    least, hollow = -sum(abs(A) for _, A in waves), sum(abs(A) * (p * np.pi / L) ** 2 for p, A in waves)
    t = c / x.dx**2
    grids.append((len(rows), M.trueLevels(waves, c, L, count), least, hollow, c, x.dx, n))
    want = M.lowest(V + 2 * t, t, count)[0] if waves else M.boxLevel(c, x.dx, n, np.arange(count))[0]
    case(f"grid n={n} {'waves' if waves else 'empty'}", want, lambda qm: qm.solve1d.eigen(V, qm.Grid.dirichlet(n, -L / 2, L / 2), m, hb, count)["energies"],
         ["levels", dict(n=n, end=L / 2, V=V.tolist(), m=m, hbar=hb, count=count)])

jumpy = []
for n in (3, 9, 14, 30, 47, 80, 200) * 3:                                                          # wells with sharp walls: `grid_levels`
    m, hb, L, count = rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(1, 6), min(n, 6)
    c, x = hb * hb / (2 * m), qmkit.Grid.dirichlet(n, -L / 2, L / 2)
    waves = [(p, rng.normal() * 10 / p**2) for p in range(1, 4)] if len(jumpy) % 3 == 2 else []
    right = [(rng.uniform(1, n), rng.uniform(0, 1)) for _ in range(rng.integers(1, 4))]            # some of them right at a point of the grid, which holds any share of them
    jumps = [(rng.normal() * 40, (int(at) if len(jumpy) % 2 else at) * L / (n + 1), share) for at, share in right]
    X = np.arange(1, n + 1) * L / (n + 1)
    V = M.sampled(sum((A * np.cos(p * np.pi * X / L) for p, A in waves), np.zeros(n)), jumps, X)
    least, hollow = -sum(abs(A) for _, A in waves) + sum(min(J, 0) for J, _, _ in jumps), sum(abs(A) * (p * np.pi / L) ** 2 for p, A in waves)
    true, t = M.trueStates(waves, jumps, c, L, count, 900)[0], c / x.dx**2
    jumpy.append((len(rows), [M.gridLevels(E, least, hollow, c, L / (n + 1), jumps) for E in true], true, 1e-6 * (abs(true) - least)))    # what 900 waves leave out
    case(f"levels with {len(jumps)} jumps n={n}", M.lowest(V + 2 * t, t, count)[0], lambda qm: qm.solve1d.eigen(V, qm.Grid.dirichlet(n, -L / 2, L / 2), m, hb, count)["energies"],
         ["levels", dict(n=n, end=L / 2, V=V.tolist(), m=m, hbar=hb, count=count)])

waves_off, numerov_off, turned, near_wave, near_numerov = 0, 0, [], 0.0, 0.0
for n in (6, 12, 25, 50, 100):                                                                       # the states of the grid, and Numerov's rule
    m, hb, L, count = rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(1, 6), 4
    c, h, bumps = hb * hb / (2 * m), L / (n + 1), [(p, rng.normal() * 20 / p**2) for p in range(1, 5)]
    X, fine = np.arange(1, n + 1) * h, np.linspace(0, L, 4001)
    potential = lambda x: sum(A * np.cos(p * np.pi * x / L) for p, A in bumps)
    V, (true, weights) = potential(X), M.trueStates(bumps, [], c, L, count)
    every, levels_too = np.linalg.eigvalsh(np.diag(V + 2 * c / h**2) - c / h**2 * (np.eye(n, k=1) + np.eye(n, k=-1))), np.linalg.eigvalsh(M.numerov(V, c, h))
    numerov_off += int(np.sum(levels_too < every - 1e-9 * (abs(every) + 4 * c / h**2)))             # numerov_ge
    found = {}
    for name, qm in modules.items():
        found[name] = np.array(qm.solve1d.eigen(V, qm.Grid.dirichlet(n, -L / 2, L / 2), m, hb, count)["states"])
    for i in range(count):
        psi, others = M.curved(weights[i], L, X, 0), abs(np.delete(every, i) - true[i]).min()
        if abs(every[i] - true[i]) < others:                                                        # grid_state asks for that
            bound = M.gridState(abs(M.curved(weights[i], L, fine, 2)).max(), others, c, h, L)
            for x in found.values():
                lack = psi - h * (psi @ x[i]) * x[i]
                near_wave = max(near_wave, (h * lack @ lack)**.5 / bound)
        bound = M.numerovNear(abs(M.curved(weights[i], L, fine, 3)).max(), c, h, L) / (h * psi @ psi)**.5
        near_numerov = max(near_numerov, abs(levels_too - true[i]).min() / (bound + 1e-12 * 4 * c / h**2))
        between = levels_too[i] + rng.uniform(.3, .7) * (levels_too[i + 1] - levels_too[i])
        for E in (between, levels_too[i] - 1e-6 * abs(c / L**2), levels_too[i] + 1e-6 * abs(c / L**2)):
            g = h * h * (np.concatenate([V[:1], V, V[-1:]]) - E) / (12 * c)
            if E != between:
                turned.append(len(rows))
            case(f"shoot n={n}", M.shoot(h, g)[1:], lambda qm: (lambda s: np.append(s["psi"], s["mismatch"]))(qm.solve1d.shoot(V, qm.Grid.dirichlet(n, -L / 2, L / 2), E, m, hb)),
                 ["shoot", dict(n=n, end=L / 2, V=V.tolist(), m=m, hbar=hb, E=E)], 1e-9 if E == between else 1e-5)   # at a level what rounding adds can grow behind the last hump

for at in range(24):                                                                                 # steps, wells and barriers in a row
    m, hb, edges = rng.uniform(.5, 2), rng.uniform(.5, 2), np.cumsum(rng.uniform(.1, .8, at % 5 + 1))
    V = rng.uniform(-3, 9, len(edges) + 1)
    V[0] = min(V[0], 2); E = V[0] + rng.uniform(.2, 5)
    if at % 4 == 3 and len(V) > 2:
        V[1] = E                                                                                     # a wave number of 0
    q = np.sqrt(2 * m * (E - V) + 0j) / hb
    far, x = np.diff(edges), np.sort(rng.uniform(edges[0] - 1, edges[-1] + 1, 9))
    r, t = M.across(list(zip(q[1:-1], far)), q[0], q[-1])
    onward = [np.array([1 + r, 1j * q[0] * (1 - r)])]                                                # `matching`: the wave and its slope at each edge
    for a, d in zip(q[1:-1], far):
        onward.append(M.region(a, d) @ onward[-1])
    psi = [np.exp(1j * q[0] * (v - edges[0])) + r * np.exp(-1j * q[0] * (v - edges[0])) if v < edges[0] else t * np.exp(1j * q[-1] * (v - edges[-1])) if v >= edges[-1]
           else (M.region(q[(i := np.searchsorted(edges, v, "right"))], v - edges[i - 1]) @ onward[i - 1])[0] for v in x]
    T = q[-1].real / q[0].real * abs(t)**2
    assert abs(abs(r)**2 + T - 1) < 1e-10                                                            # flux, all_back

    def run(qm):
        s = qm.scatter.piecewise(edges.tolist(), V.tolist(), m, hb).solve(E)
        return [s.r, s.t, s.T, s.R, *s.psi(x)]

    case("scatter", [r, t, T, abs(r)**2, *psi], run, ["scatter", dict(edges=edges.tolist(), V=V.tolist(), m=m, hbar=hb, E=E, x=x.tolist())], 1e-9)

for N in (3, 9, 15, 21, 33, 35, 55, 91, 128, 187):                                                    # Shor's arithmetic, in whole numbers
    a = next(b for b in rng.integers(2, N, 1000).tolist() if np.gcd(b, N) == 1)
    qubits, r = next(t for t in range(1, 40) if 2**t >= N * N), next(e for e in range(1, N) if pow(a, e, N) == 1)
    Q = 2**qubits
    good = [(2 * k * Q + r) // (2 * r) for k in range(1, r + 1) if np.gcd(k, r) == 1][:4]              # next to k Q/r: period_found
    readings = [c for c in good + rng.integers(0, Q, 4).tolist() if c < Q]
    lists = [M.convergents(N, c, Q) for c in readings]
    periods = [next((q for _, q in found if a**q % N == 1), 0) for found in lists]
    assert all(p == r for p, c in zip(periods, readings) if c in good) and all(p % r == 0 for p in periods)     # period_found, period_multiple
    half = a**(r // 2) % N
    if r % 2 == 0 and half != N - 1:                                                                 # factor_found
        assert 1 < np.gcd(half - 1, N) < N
    exponent, one = int(rng.integers(0, 10**6)), [int(v) for v in rng.integers(0, min(r, Q), 2)]
    combs = [M.comb(Q, r, c, s, M.teeth(Q, r, s)) for c in readings for s in one] if Q < 5000 else []
    chances = [sum(M.teeth(Q, r, s) / Q * abs(M.comb(Q, r, c, s, M.teeth(Q, r, s)))**2 for s in range(r)) for c in readings] if Q < 5000 else []

    def run(qm):
        s, register = qm.shor, qm.shor.register(r, qubits)
        return [s.qubits(N), s.order(a, N), s.power(a, exponent, N), *(v for c in readings for e in s.convergents(c, qubits, N) for v in e), *(s.period(c, qubits, a, N) for c in readings),
                *([register.amplitude(c, o) for c in readings for o in one] + [register.probability(c) for c in readings] if Q < 5000 else [])]

    case(f"shor N={N}", [qubits, r, pow(a, exponent, N), *(v for found in lists for e in found for v in e), *periods, *combs, *chances], run,
         ["shor", dict(N=N, a=a, r=r, qubits=qubits, exponent=exponent, readings=readings, offsets=one if Q < 5000 else [])])

step_off = 0.0                                                                                       # the error of a loop, as a share of what is proved
for n in ((4, 4), (8, 4), (4, 8)):                                                                   # evolve2d_error_field with masked_error; the others are parts of it
    for with_A, masked in ((False, False), (True, False), (False, True), (True, True)):
        L = tuple(rng.uniform(3, 8, 2)); gx, gy = M.Grid(n[0], L[0], -L[0] / 2), M.Grid(n[1], L[1], -L[1] / 2)
        m, hb, dt, N, V = rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(.002, .02), 20, rng.normal(size=n) * 3
        A, fade = rng.normal(size=(2, *n)) * with_A, rng.uniform(0, 3, n) * masked
        (Lx, tx), (Ly, ty) = gauge(A[0], gx, 0, hb), gauge(A[1], gy, 1, hb)
        X, Y = M.matrixOf(M.genA(Lx, -tx(m, 1), M.fwdX, M.invX), n), M.matrixOf(M.genA(Ly, -ty(m, 1), M.fwdY, M.invY), n)
        D, phi, r = np.diag((-1j * V / hb - fade).ravel()), wave(n), np.exp(-dt / 2 * fade)
        true = r * (M.exponential(N * dt * (D + X + Y)) @ phi.ravel()).reshape(n)
        most = N * dt**3 * (M.size(X, Y) * with_A + M.size(D, X + Y)) * np.linalg.norm(phi)
        for qm in modules.values():
            got = qm.evolve2d.split_step(qm.Grid2D.periodic(n, L), V, dt, m, hb, r * r if masked else None, tuple(A) if with_A else None).step(r * phi, N)
            step_off = max(step_off, np.linalg.norm(got - true) / most)

line_off = 0.0
for n in (12, 16, 17, 24):                                                                           # evolve1d_continuum, in V = a cos(2 pi x/L) + b sin(4 pi x/L)
    m, hb, L, N, dt, (a, b) = rng.uniform(.5, 2), rng.uniform(.5, 2), rng.uniform(3, 8), 40, rng.uniform(.002, .01), rng.normal(size=2) * 2
    g, k = M.Grid(n, L, 0), np.arange(-40, 41)
    H = np.diag(hb**2 * (k * g.dk)**2 / (2 * m) + 0j) + sum(np.eye(81, k=q) * z for q, z in ((1, a / 2), (-1, a / 2), (2, b / 2j), (-2, -b / 2j))).T
    start, one = np.exp(-np.abs(k) * 1.1) * np.exp(2j * np.pi * rng.uniform(size=81)), M.exponential(-1j * dt / hb * H)
    there, c, lost = lambda c: np.exp(1j * np.outer(g.x, k * g.dk)) @ c, start, 0
    kept = (k >= -(n // 2)) & (k < n - n // 2)
    for i in range(N + 1):
        lost = max(lost, np.sum(k**2 * abs(c) * ~kept))
        c = one @ c if i < N else c
    V = a * np.cos(g.dk * g.x) + b * np.sin(2 * g.dk * g.x)
    B, D = M.matrixOf(lambda f: M.idft(1j * g.kineticAngle(m, hb, 1) * M.dft(f)), (n,)), np.diag(-1j * V / hb)
    most = N * dt**3 * M.size(D, B) * np.linalg.norm(there(start)) + N * dt * n**.5 * hb * g.dk**2 / (2 * m) * lost
    for qm in modules.values():
        got = qm.evolve1d.split_step(qm.Grid.periodic(n, L, L / 2), V, dt, m, hb).step(there(start), N)
        line_off = max(line_off, np.linalg.norm(got - there(c)) / most)

mean_off, (at, weight) = 0.0, np.polynomial.hermite_e.hermegauss(40)
for n, dt in ((2, .1), (2, .03), (3, .05)):                                                          # mean_step and mean_step_error, for one watched jump beside one that is not
    A, L, other, B = (wave((n, n)) for _ in range(4))
    H, L, other, rho = A + A.conj().T, (L - np.trace(L) / n * np.eye(n)) / 2, (other - np.trace(other) / n * np.eye(n)) / 2, B @ B.conj().T
    rho, eta, hb = rho / np.trace(rho).real, rng.uniform(.3, 1), rng.uniform(.6, 1.6)
    whole = M.flow(-1j * H / hb - (L.conj().T @ L + other.conj().T @ other) / 2, [L, other])         # the master equation
    kick = M.flow(np.sqrt(eta) * L, [])
    most_of = lambda S: np.sqrt(n) * M.norm(S)                                                       # no less than the size of S as a map on matrices
    half = kick @ kick / 2
    most = np.exp(dt * (most_of(whole - half) + most_of(half))) * dt**3 * M.size(whole - half, half, most_of) * M.norm(rho)
    true = (M.exponential(dt * whole) @ rho.ravel()).reshape(n, n)
    for qm in modules.values():
        step, mean, whole_of_them = qm.lindblad.monitor(H, [other, L], dt, [0, eta], [], hb), 0, 0
        for w, p in zip(at * dt**.5, weight / np.sqrt(2 * np.pi)):
            chance = p * np.trace(M.raw(H, [(other, 0, 0), (L, eta, w / dt)], dt, hb, rho)).real
            mean, whole_of_them = mean + chance * np.asarray(step.follow(rho, [0, w / dt])), whole_of_them + chance
        mean_off = max(mean_off, M.norm(mean - true) / most, abs(whole_of_them - 1) / (n * most))           # and chances_whole

# --- the labs' own formulas, which only the site's JavaScript has
nodes = lambda n: np.polynomial.legendre.leggauss(n)
(u, wu), (c, wc), f = nodes(8), nodes(8), 2 * np.pi * np.arange(12) / 12
u, wu = (u + 1) / 2, 3 * wu / 2 * ((u + 1) / 2)**2
ball = np.stack([(u[:, None, None] * np.sqrt(1 - c[:, None]**2) * np.cos(f)).ravel(), (u[:, None, None] * np.sqrt(1 - c[:, None]**2) * np.sin(f)).ravel(),
                 np.broadcast_to(u[:, None, None] * c[:, None], (8, 8, 12)).ravel()], 1)      # points and weights that stand for a solid ball of radius 1
heavy = np.broadcast_to(wu[:, None, None] * wc[:, None] / 2 / 12, (8, 8, 12)).ravel()
for radius in (0, .3, 1.1, 2):
    rc, apart = rng.uniform(.5, 2), np.array([.1, .29, .31, 1.3, 4., 9.])
    body = (np.ones(1), np.zeros((1, 3))) if radius == 0 else (heavy, ball * radius)
    want = [M.lossShifted(1., *body, np.array([0, 0, d])) for d in apart]
    case(f"collapse, a ball of {radius}", want, None, ["collapse", dict(apart=(apart * rc).tolist(), radius=radius * rc, rc=rc)], 1e-9)
    case(f"collapse, close together, a ball of {radius}", [M.lossShifted(1., *body, np.array([0, 0, d])) for d in (.01, .03)], None,
         ["collapse", dict(apart=[.01 * rc, .03 * rc], radius=radius * rc, rc=rc)], 1e-9)
    t, wt = nodes(10)
    want = [sum(w / 2 * M.lossShifted(1., *body, np.array([0, 0, d * (s + 1) / 2])) for s, w in zip(t, wt)) for d in apart[:5]]
    case(f"collapse in flight, a ball of {radius}", want, None, ["collapse", dict(apart=(apart[:5] * rc).tolist(), radius=radius * rc, rc=rc, flight=True)], 1e-9)

for open_ in ("both", "upper", "lower", "both"):
    s = dict(open=open_, separation=rng.uniform(3, 9), width=rng.uniform(1, 2.4), wave=rng.uniform(.6, 1.5), distance=rng.uniform(10, 30))
    c = np.array({"both": [-1, 1], "upper": [1], "lower": [-1]}[open_]) * s["separation"] / 2; sigma = s["width"] / 4
    at, share = rng.uniform(-8, 8, 6), rng.uniform(.03, .97, 5); t = rng.uniform(.05, 1)
    time = t * s["distance"] * s["wave"] / (2 * np.pi)
    start = [c[int(v * len(c))] + rng.normal() * sigma for v in share]                           # where a particle may start
    psi = np.array([M.packets(sigma, c, y, time)[0] for y in at])
    psi *= (4 * sigma**2)**.5 / (2 * np.pi * sigma**2)**.25 / np.sqrt(np.exp(-(c[:, None] - c)**2 / (8 * sigma**2)).sum())
    left = [M.shareBelow(sigma, c, y) for y in start]                                            # share_kept: the same at the slits and at the screen
    want = np.concatenate([[M.velocity(sigma, c, y, time) for y in at], left, left, psi])
    case(f"pilot wave, {open_}", want, None, ["slits", {"set": s, "at": at.tolist(), "t": t, "from": start}], 1e-8)

for _ in range(12):
    phi, lost = rng.uniform(-7, 7, 4), 10 ** rng.uniform(-2.5, .3); keep = np.exp(-lost)
    Phi = phi[0] + phi[3] - phi[1] - phi[2]; much = max(0, M.known(Phi, keep))
    case("gravity", [*M.pair(phi, keep).ravel(), much, much, float(much > 0), Phi], None, ["gravity", dict(phases=phi.tolist(), keep=keep, lost=lost)])   # turned_least, entangles_iff

for n in (1, 2, 5, 40):
    a = dict(n=n, upper=rng.uniform(0, 1), lead=rng.uniform(0, 4), squeeze=rng.uniform(.1, 2.5), x=rng.uniform(0, 7), beat=rng.uniform(0, 9), slip=rng.uniform(-2, 2),
             apart=round(10 ** rng.uniform(-1, 1), 3))
    each, turn, d = [M.rates(i) for i in range(n)], 2 * np.pi, Fraction(a["apart"]) * 1000
    up = [Fraction(518295836590863) * M.faster(Fraction(9.81), Fraction(6371000), 6371000 + k * d) / 299792458**2 for k in range(3)]
    want = [np.prod([M.clockPart(a["upper"], turn * r * a["lead"]) for r in each]), *each, M.clouds(a["squeeze"], a["x"]),
            M.ofThree(turn * a["beat"], turn * (2 * a["beat"] + a["slip"])), float(2 * up[1] - up[2]), float(up[1])]
    case(f"clock n={n}", want, None, ["clock", a])

sys.path.insert(0, os.path.join(here, "parts"))                                                      # what is newer: for each group its definitions, its cases and its calls
for name in sorted(f[:-3] for f in os.listdir(os.path.join(here, "parts")) if f.endswith(".py") and not f.endswith("_model.py")):
    own = np.random.default_rng([20261225, zlib.crc32(name.encode())])                               # so that one group does not move the others
    named = lambda label, want, py, js, scale=None, name=name: case(label, want, py, [f"{name}.{js[0]}", js[1]], scale)
    importlib.import_module(name).cases(named, own, qmkit, modules, lambda shape, own=own: own.normal(size=shape) + 1j * own.normal(size=shape), split)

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
        # An empty schedule gives two zero counts. Use absolute error for all-zero answers.
        error = np.max(np.abs(values - want)) / (np.max(np.abs(want)) or 1.0)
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
outside, near, high = 0, 0.0, 0
for at, E, least, hollow, c, h, n in grids:                                                        # grid_error, and box_error where the box is empty
    low, top = M.gridError(E, least, hollow, c, h)
    if not hollow:
        _, _, least_off, most_off = M.boxLevel(c, h, n, np.arange(len(E)))
        low, top = np.maximum(low, E - most_off), np.minimum(top, E - least_off)
    digits = 1e-12 * (4 * c / h**2 + np.max(np.abs(E)) - least)
    for values in rows[at][2].values():
        outside += int(np.sum((values.real < low - digits) | (values.real > top + digits)))
        high += int(np.sum(values.real > E + digits))
        near = max(near, np.max((E - values.real) / (E - low))) if hollow else near
for at, limits, true, digits in jumpy:                                                               # grid_levels
    low, top = np.array(limits).T
    for values in rows[at][2].values():
        outside += int(np.sum((values.real < low - digits) | (values.real > top + digits)))
for a, b in zip(turned[::2], turned[1::2], strict=True):                                              # mismatch_zero: a level of Numerov's matrix is where `mismatch` changes its sign
    numerov_off += sum(rows[a][2][name][-1].real * rows[b][2][name][-1].real >= 0 for name in rows[a][2])
print(f"{len(rows)} cases, {bad} differences. Largest relative error: " + ", ".join(f"{k} {v:.1e}" for k, v in worst.items()))
print(f"Largest cut-off error of the path integral, as a share of the proved bound: {margin:.2f}")
print(f"Levels out of place by more than the proved bound, by a count in fractions: {skipped}")
print(f"Levels further from the true ones than the grid's proved bound: {outside}. The worst comes to {near:.2f} of it, and {high} are too high")
print(f"The grid's states and Numerov's levels come to {near_wave:.2f} and {near_numerov:.2f} of what is proved, and {numerov_off} of the levels are not where the rule turns")
print(f"Of what is proved for it, the error of the 2D loop comes to {step_off:.2f}, that of the 1D loop against the Schrödinger equation to {line_off:.2f}, and that of a watched step's mean to {mean_off:.3f}")
expectation_roundoff.check(root)
unlisted = list(coverage.missing())
print("\n".join(unlisted) or "Every public function is in lean/coverage.md, and every theorem named there and in lean/standard-model.md exists")
sys.exit(1 if unlisted or bad or skipped or outside or numerov_off or max(margin, near_wave, near_numerov, step_off, line_off, mean_off) > 1 else 0)
