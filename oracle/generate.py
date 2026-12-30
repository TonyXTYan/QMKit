"""Golden values for QMKit, computed independently of every implementation.

    python3 oracle/generate.py            # rewrites oracle/oracle.csv

Everything here is evaluated with mpmath at 40 digits, and wherever a closed form is being checked the value comes
from a different route: integrals by quadrature, bound states by root finding on the matching conditions, the
Gaussian packet by integrating its Fourier components, piecewise scattering by matching plane waves at every edge, damped
cat states by a Kraus sum in the number basis, the qubit by matrix exponentials, the eraser by projecting its
two-particle state, ghost imaging by Fourier sums of the two-particle wavefunction or field correlation, the free propagator by
its momentum integral, two-photon interference by sums over both frequencies, frame changes by relabelling basis states, lattice
bands by carrying the wave across one period, Grover's search by matrices on the whole register, the register of Shor's algorithm gate
by gate and its fractions by best approximation, the trapped-ion gate by exponentials in the number basis of the motion, decay into a band by
the matrix exponential of the level and one damped mode, correlated atoms by a Fourier integral over their source, large spins by exponentials of
their matrices, the condensate in a trap by integrals along the line of sight, teleportation by projecting three qubits, four or a register that goes one by one, and Bragg pulses by a Taylor series in time of the
coupled equations, with more states than an implementation keeps. The flat fluid comes from sums over waves written out one by one, and a free field from powers and an exponential of the matrix that couples its points. For small systems see the note at their section. What is defined on a grid (the levels of `solve1d.eigen`, steps in time) comes
from dense matrices, and what follows a parameter (velocities, displacements, mean places) from derivatives and matrix elements, not from its formula.
Each row is `id,func,params,expected,rtol,atol`; `params` is JSON. A test passes when
`|got − expected| ≤ atol + rtol·|expected|`.
"""

import csv
import itertools
import json
import pathlib

import mpmath as mp

mp.mp.dps = 40
pi = mp.pi
rows = []


def add(func, params, value, rtol=1e-12, atol=0.0):
    rows.append({
        "id": f"{func}#{sum(r['func'] == func for r in rows)}",
        "func": func,
        "params": json.dumps(params, separators=(",", ":")),
        "expected": mp.nstr(mp.mpf(value), 20, strip_zeros=False),
        "rtol": repr(rtol),
        "atol": repr(atol),
    })


# --- units (CODATA 2022; h, c, e exact) ---------------------------------------------------------------------------
h = mp.mpf("6.62607015e-34")
c = mp.mpf("299792458")
e = mp.mpf("1.602176634e-19")
me_si = mp.mpf("9.1093837139e-31")
hbar_si = h / (2 * pi)
add("units.SI.hbar", {}, hbar_si, 1e-15)
add("units.SI.m_e", {}, me_si, 1e-15)
hbar_evfs = hbar_si / e * mp.mpf("1e15")              # eV fs
c_nmfs = c * mp.mpf("1e9") / mp.mpf("1e15")            # nm / fs
me_ev = me_si * c**2 / e                                # eV / c²
add("units.EV_NM_FS.hbar", {}, hbar_evfs, 1e-15)
add("units.EV_NM_FS.m_e", {}, me_ev / c_nmfs**2, 1e-12)
add("units.EV_NM_FS.c", {}, c_nmfs, 1e-15)
add("units.EV_NM_FS.h", {}, h / e * mp.mpf("1e15"), 1e-15)

# --- infinite well --------------------------------------------------------------------------------------------------
def isw_psi(L, n, x):
    return mp.sqrt(2 / L) * mp.sin(n * pi * x / L)


for L, m, hb in [(1, 1, 1), (2.5, 0.7, 1.3), (1.0, float(me_ev / c_nmfs**2), float(hbar_evfs))]:
    L, m, hb = mp.mpf(L), mp.mpf(m), mp.mpf(hb)
    p = {"L": float(L), "m": float(m), "hbar": float(hb)}
    for n in (1, 2, 3, 7):
        # The energy from ⟨p²⟩/2m by quadrature, not from the formula.
        kin = mp.quad(lambda x: -isw_psi(L, n, x) * mp.diff(lambda y: isw_psi(L, n, y), x, 2), [0, L]) * hb**2 / (2 * m)
        add("infinite.energy", {**p, "n": n}, kin, 1e-12)
ODD = {"m": 0.7, "hbar": 1.3}       # m and ħ other than 1, for what the rows above take at 1: with these neither can be left out
for L, units in [(1.0, {}), (3.0, {}), (2.5, ODD)]:
    L, hb = mp.mpf(L), mp.mpf(units.get("hbar", 1.0))
    for n in (1, 2, 5):
        mean = mp.quad(lambda x: x * isw_psi(L, n, x) ** 2, [0, L])
        var = mp.quad(lambda x: (x - mean) ** 2 * isw_psi(L, n, x) ** 2, [0, L])
        add("infinite.sigma_x", {"L": float(L), "n": n, **units}, mp.sqrt(var))
        dp2 = mp.quad(lambda x: mp.diff(lambda y: isw_psi(L, n, y), x) ** 2, [0, L])  # ⟨p²⟩/ħ², ⟨p⟩ = 0
        add("infinite.sigma_p", {"L": float(L), "n": n, "hbar": 1.0, **units}, hb * mp.sqrt(dp2))
    for i, j in [(1, 2), (3, 6)] if units else [(1, 1), (1, 2), (2, 1), (1, 3), (2, 3), (3, 6), (4, 7)]:
        add("infinite.x_matrix", {"L": float(L), "i": i, "j": j, **units},
            mp.quad(lambda x: isw_psi(L, i, x) * x * isw_psi(L, j, x), [0, L]), 1e-12, 1e-15)
add("infinite.psi", {"L": 2.0, "n": 3, "x": 0.3}, isw_psi(2, 3, mp.mpf("0.3")))
add("infinite.psi", {"L": 2.0, "n": 3, "x": 2.5}, 0, 0, 0)
add("infinite.psi", {"L": 2.0, "n": 2, "x": 0.7, **ODD}, isw_psi(2, 2, mp.mpf(0.7)))
# The ground-state uncertainty product often quoted as ≈ 0.57ħ.
add("infinite.uncertainty", {"L": 1.0, "n": 1}, mp.sqrt(mp.mpf(1) / 12 - 1 / (2 * pi**2)) * pi)
add("infinite.uncertainty", {"L": 1.0, "n": 1, **ODD}, mp.sqrt(mp.mpf(1) / 12 - 1 / (2 * pi**2)) * pi * mp.mpf(1.3))

# --- finite well: roots of the matching conditions, normalisation by quadrature ----------------------------------------
def fsw_states(V0, a, m, hb):
    """Bound states by matching ψ'/ψ at x = a, root-bracketed in l (not in the γ form the code uses)."""
    V0, a, m, hb = map(mp.mpf, (V0, a, m, hb))
    lmax = mp.sqrt(2 * m * V0) / hb
    states = []
    for parity in ("even", "odd"):
        def match(l):
            kap = mp.sqrt(lmax**2 - l**2)
            # even: −l sin(la)/cos(la) = −κ  →  l sin(la) − κ cos(la) = 0 ; odd: l cos(la) + κ sin(la) = 0
            return l * mp.sin(l * a) - kap * mp.cos(l * a) if parity == "even" else l * mp.cos(l * a) + kap * mp.sin(l * a)
        # Scan for sign changes on a fine grid in l, then polish.
        N = 4000
        ls = [lmax * k / N for k in range(1, N + 1)]
        for l1, l2 in zip(ls, ls[1:]):
            f1, f2 = match(l1), match(l2)
            if f1 == 0 or f1 * f2 < 0:
                l = mp.findroot(match, (l1, l2), solver="anderson")
                E = hb**2 * l**2 / (2 * m) - V0
                if E < 0:
                    states.append((E, parity, l))
    states.sort()
    return states


def fsw_psi_unnorm(V0, a, m, hb, E, parity, l):
    kap = mp.sqrt(-2 * m * E) / hb
    if parity == "even":
        inside = lambda x: mp.cos(l * x)
        outside = lambda x: mp.cos(l * a) * mp.exp(-kap * (abs(x) - a))
    else:
        inside = lambda x: mp.sin(l * x)
        outside = lambda x: mp.sign(x) * mp.sin(l * a) * mp.exp(-kap * (abs(x) - a))
    return lambda x: inside(x) if abs(x) < a else outside(x)


for V0, a, m, hb in [(10.0, 1.0, 1.0, 1.0), (1.0, 0.5, 1.0, 1.0), (50.0, 1.0, 1.0, 1.0), (3.0, 1.2, 0.8, 1.1),
                     (0.01, 1.0, 1.0, 1.0)]:
    states = fsw_states(V0, a, m, hb)
    p = {"V0": V0, "a": a, "m": m, "hbar": hb}
    add("finite.count", p, len(states), 0, 0)
    for n, (E, parity, l) in enumerate(states, 1):
        add("finite.energy", {**p, "n": n}, E, 1e-11, 1e-14)
    E, parity, l = states[-1]
    f = fsw_psi_unnorm(*map(mp.mpf, (V0, a, m, hb)), E, parity, l)
    norm = mp.sqrt(mp.quad(lambda x: f(x) ** 2, [-mp.inf, -a, 0, a, mp.inf]))
    for x in (0.3, -1.7):
        add("finite.psi", {**p, "n": len(states), "x": x}, f(mp.mpf(x)) / norm, 1e-10, 1e-13)

# --- scattering: plane waves matched at every edge, in mpmath -------------------------------------------------------------
def piecewise_T(edges, V, E, m=1, hb=1):
    """Independent transfer matrices in the (A, B) plane-wave basis of each region."""
    edges = [mp.mpf(x) for x in edges]
    V = [mp.mpf(v) for v in V]
    E, m, hb = mp.mpf(E), mp.mpf(m), mp.mpf(hb)
    q = [mp.sqrt(mp.mpc(2 * m * (E - v))) / hb for v in V]
    # Coefficients (A_j, B_j) of e^{iq_j x}, e^{−iq_j x} with absolute x. Start from the right: (t, 0).
    A, B = mp.mpc(1), mp.mpc(0)
    for j in range(len(edges) - 1, -1, -1):
        x0, qr, ql = edges[j], q[j + 1], q[j]
        psi = A * mp.exp(1j * qr * x0) + B * mp.exp(-1j * qr * x0)
        dpsi = 1j * qr * (A * mp.exp(1j * qr * x0) - B * mp.exp(-1j * qr * x0))
        A = (psi + dpsi / (1j * ql)) / 2 * mp.exp(-1j * ql * x0)
        B = (psi - dpsi / (1j * ql)) / 2 * mp.exp(1j * ql * x0)
    t = 1 / A
    if E <= V[-1]:
        return mp.mpf(0)
    return mp.re(q[-1] / q[0]) * abs(t) ** 2


odd = (0.7, 1.3)                    # the same m and ħ
for V0, a, E, *units in [(1.0, 1.0, 0.3), (1.0, 1.0, 0.999), (1.0, 1.0, 1.0), (1.0, 1.0, 1.7), (5.0, 2.0, 1.0), (2.0, 0.5, 6.3),
                         (3.0, 1.2, 1.1, *odd), (3.0, 1.2, 3.0, *odd), (3.0, 1.2, 4.3, *odd)]:
    T = piecewise_T([0, a], [0, V0, 0], E if E != V0 else mp.mpf(E) * (1 + mp.mpf("1e-25")), *units)
    add("barrier.T", {"V0": V0, "a": a, "E": E, **dict(zip(("m", "hbar"), units))}, T, 1e-11)
for V0, a, E, *units in [(10.0, 3.0, 2.0), (1.0, 4.0, 0.5), (6.0, 2.5, 1.7, *odd)]:
    m, hb = map(mp.mpf, units or (1, 1))
    b = mp.sqrt(2 * m * (mp.mpf(V0) - E)) / hb
    add("barrier.T_wide", {"V0": V0, "a": a, "E": E, **dict(zip(("m", "hbar"), units))},
        16 * E * (V0 - E) / V0**2 * mp.exp(-2 * b * a))
for V0, a, E, *units in [(10.0, 1.0, 0.5), (10.0, 1.0, 3.7), (2.0, 0.7, 0.05), (10.0, 1.1, 1.9, *odd)]:
    add("well.T", {"V0": V0, "a": a, "E": E, **dict(zip(("m", "hbar"), units))}, piecewise_T([-a, a], [0, -V0, 0], E, *units), 1e-11)
for V0, E in [(1.0, 1.5), (1.0, 4.0), (-2.0, 0.5)]:
    add("step.T", {"V0": V0, "E": E}, piecewise_T([0], [0, V0], E), 1e-12)
add("step.T", {"V0": 1.0, "E": 0.5}, 0, 0, 0)
add("step.T", {"V0": 1.4, "E": 2.3, **ODD}, piecewise_T([0], [0, 1.4], 2.3, *odd), 1e-12)
for edges, V, E, *units in [([0, 0.5, 1.5, 2.0], [0, 4, 0, 4, 0], 1.0), ([0, 0.5, 1.5, 2.0], [0, 4, 0, 4, 0], 2.0),
                            ([-1, 0, 1], [0, -3, 2, 0.5], 1.2), ([-1, 0, 1], [0, -3, 2, 0.5], 1.2, *odd)]:
    add("piecewise.T", {"edges": edges, "V": V, "E": E, **dict(zip(("m", "hbar"), units))}, piecewise_T(edges, V, E, *units), 1e-11)

# --- free Gaussian packet: Fourier integral, not the closed form ------------------------------------------------------------
def gauss_psi(s0, x0, k0, m, hb, x, t):
    s0, x0, k0, m, hb, x, t = map(mp.mpf, (s0, x0, k0, m, hb, x, t))
    phi = lambda k: (2 * s0**2 / pi) ** mp.mpf(0.25) * mp.exp(-s0**2 * (k - k0) ** 2 - 1j * k * x0)
    w = 12 / s0
    return mp.quad(lambda k: phi(k) * mp.exp(1j * (k * x - hb * k**2 * t / (2 * m))), [k0 - w, k0, k0 + w]) / mp.sqrt(2 * pi)


for s0, m, hb, t in [(1.0, 1.0, 1.0, 0.0), (1.0, 1.0, 1.0, 3.0), (0.3, 2.0, 0.5, 1.1)]:
    add("gaussian.sigma", {"sigma0": s0, "m": m, "hbar": hb, "t": t},
        s0 * mp.sqrt(1 + (mp.mpf(hb) * t / (2 * m * s0**2)) ** 2))
for s0, x0, k0, m, hb, x, t in [(1.0, 0.0, 0.0, 1.0, 1.0, 0.4, 0.0), (1.0, -2.0, 3.0, 1.0, 1.0, 1.3, 0.7),
                                 (0.5, 1.0, -2.0, 2.0, 0.8, 0.2, 1.9)]:
    v = gauss_psi(s0, x0, k0, m, hb, x, t)
    p = {"sigma0": s0, "x0": x0, "k0": k0, "m": m, "hbar": hb, "x": x, "t": t}
    add("gaussian.psi_re", p, mp.re(v), 1e-11, 1e-14)
    add("gaussian.psi_im", p, mp.im(v), 1e-11, 1e-14)
# The mean place from the packet's transform, on which x acts as i d/dk.
s0, x0, k0, m, hb, t = map(mp.mpf, (0.5, 1.0, -2.0, 0.7, 1.3, 0.9))
phi = lambda k: mp.exp(-s0**2 * (k - k0) ** 2 - 1j * (k * x0 + hb * k**2 * t / (2 * m)))
cuts = [k0 - 12 / s0, k0, k0 + 12 / s0]
add("gaussian.mean_x", {"sigma0": 0.5, "x0": 1.0, "k0": -2.0, **ODD, "t": 0.9},
    mp.re(mp.quad(lambda k: mp.conj(phi(k)) * 1j * mp.diff(phi, k), cuts) / mp.quad(lambda k: abs(phi(k)) ** 2, cuts)), 1e-12)
for s0, x0, k0, k in [(1.0, 0.5, 2.0, 1.7), (0.4, -1.0, 0.0, 0.9)]:
    s0_, x0_, k0_, k_ = map(mp.mpf, (s0, x0, k0, k))
    psi0 = lambda x: (2 * pi * s0_**2) ** mp.mpf(-0.25) * mp.exp(-(x - x0_) ** 2 / (4 * s0_**2) + 1j * k0_ * (x - x0_))
    w = 12 * s0_
    v = mp.quad(lambda x: psi0(x) * mp.exp(-1j * k_ * x), [x0_ - w, x0_, x0_ + w]) / mp.sqrt(2 * pi)
    p = {"sigma0": s0, "x0": x0, "k0": k0, "k": k}
    for later in ({}, {**ODD, "t": 0.9}) if x0 == -1.0 else ({},):
        if later:           # each plane wave turns at its own energy over ħ
            v *= mp.expj(-(mp.mpf(1.3) * k_) ** 2 / (2 * mp.mpf(0.7)) * mp.mpf(0.9) / mp.mpf(1.3))
        add("gaussian.phi_re", {**p, **later}, mp.re(v), 1e-11, 1e-14)
        add("gaussian.phi_im", {**p, **later}, mp.im(v), 1e-11, 1e-14)

# --- box (top hat) and its Fourier series ----------------------------------------------------------------------------------
for a, k in [(1.0, 0.0), (1.0, 2.3), (0.5, -7.1)]:
    a_, k_ = mp.mpf(a), mp.mpf(k)
    v = mp.quad(lambda x: mp.cos(k_ * x), [-a_, a_]) / mp.sqrt(2 * a_) / mp.sqrt(2 * pi)  # odd part vanishes
    add("box.phi", {"a": a, "k": k}, v, 1e-12, 1e-15)
for a, n, L in [(1.0, 0, 4.0), (1.0, 3, 4.0), (0.5, -2, 1.0)]:
    a_, L_ = mp.mpf(a), mp.mpf(L)
    v = mp.quad(lambda x: mp.cos(2 * pi * n * x / L_), [-a_, a_]) / mp.sqrt(2 * a_) / mp.sqrt(L_)
    add("box.series_coeff", {"a": a, "n": n, "L": L}, v, 1e-12, 1e-15)

# --- superpositions in the infinite well -------------------------------------------------------------------------------------
for coeffs, L, units in ([1, 2 ** 0.5], 1.0, {}), ([1, 1, 1], 1.0, {}), ([0.6, 0, 0.8], 1.0, {}), ([1, 0.5, 0.25], 2.5, ODD):   # the first is a 1/3 + 2/3 mix
    cs = [mp.mpf(x) for x in coeffs]
    nrm = mp.sqrt(sum(x**2 for x in cs))
    cs = [x / nrm for x in cs]
    p = {"L": L, "coeffs": coeffs, **units}
    L, m, hb = mp.mpf(L), mp.mpf(units.get("m", 1)), mp.mpf(units.get("hbar", 1))
    En = [(n * pi * hb / L) ** 2 / (2 * m) for n in range(1, len(cs) + 1)]
    add("superpose.mean_energy", p, sum(x**2 * en for x, en in zip(cs, En)))
    mE = sum(x**2 * en for x, en in zip(cs, En))
    add("superpose.delta_energy", p, mp.sqrt(sum(x**2 * (en - mE) ** 2 for x, en in zip(cs, En))), 1e-12, 1e-14)
    for t in (0.0, 0.137):
        def Psi(x):
            return sum(cn * isw_psi(L, n, x) * mp.exp(-1j * En[n - 1] * t / hb) for n, cn in enumerate(cs, 1))
        add("superpose.mean_x", {**p, "t": t}, mp.quad(lambda x: x * abs(Psi(x)) ** 2, [0, L]), 1e-12)

    if units:
        # The time after which the phase between two of the states has gone round once.
        add("superpose.beat_period", {**p, "i": 1, "j": 3},
            mp.findroot(lambda t: mp.sin((En[2] - En[0]) * t / hb), [turns * pi * hb / (En[2] - En[0]) for turns in (1.7, 2.2)], solver="anderson"))
        # A point of a map over places and times, one row for each time.
        add("superpose.psi_map_re", {**p, "x": [0.4, 1.1, 2.0], "t": [0.0, 0.31], "at": [1, 2]}, mp.re(sum(
            cn * isw_psi(L, n, mp.mpf(2)) * mp.expj(-en * mp.mpf(0.31) / hb) for n, (cn, en) in enumerate(zip(cs, En), 1))))
        add("superpose.psi_map_im", {**p, "x": [0.4, 1.1, 2.0], "t": [0.0, 0.31], "at": [1, 2]}, mp.im(sum(
            cn * isw_psi(L, n, mp.mpf(2)) * mp.expj(-en * mp.mpf(0.31) / hb) for n, (cn, en) in enumerate(zip(cs, En), 1))))

# --- harmonic oscillator: Hermite functions from mpmath, moments and energies by quadrature ----------------------------------
def ho_psi(omega, m, hb, n, x):
    x0 = mp.sqrt(hb / (m * omega))
    xi = x / x0
    return (pi * x0**2) ** mp.mpf(-0.25) / mp.sqrt(2**n * mp.factorial(n)) * mp.hermite(n, xi) * mp.exp(-xi**2 / 2)


for omega, m, hb in [(1, 1, 1), (2.5, 0.7, 1.3)]:
    omega, m, hb = mp.mpf(omega), mp.mpf(m), mp.mpf(hb)
    p = {"omega": float(omega), "m": float(m), "hbar": float(hb)}
    x0 = mp.sqrt(hb / (m * omega))
    lim = [-14 * x0, 0, 14 * x0]
    for n in (0, 1, 2, 5, 12):
        f = lambda x: ho_psi(omega, m, hb, n, x)
        H = mp.quad(lambda x: f(x) * (-hb**2 / (2 * m) * mp.diff(f, x, 2) + m * omega**2 * x**2 / 2 * f(x)), lim)
        add("harmonic.energy", {**p, "n": n}, H, 1e-12)
        add("harmonic.sigma_x", {**p, "n": n}, mp.sqrt(mp.quad(lambda x: x**2 * f(x) ** 2, lim)))
        add("harmonic.psi", {**p, "n": n, "x": 0.37}, f(mp.mpf("0.37")), 1e-12, 1e-15)
    for i, j in [(0, 1), (1, 0), (3, 4), (2, 4), (5, 5)]:
        add("harmonic.x_matrix", {**p, "i": i, "j": j},
            mp.quad(lambda x: ho_psi(omega, m, hb, i, x) * x * ho_psi(omega, m, hb, j, x), lim), 1e-12, 1e-15)
# (ψ0 + ψ1)/√2 in the oscillator: ⟨x⟩ swings at ω.
for omega, t, units in (1.0, 0.0, {}), (1.0, 0.7, {}), (2.5, 0.3, ODD):
    w, m, hb = mp.mpf(omega), mp.mpf(units.get("m", 1)), mp.mpf(units.get("hbar", 1))
    Psi = lambda x: (ho_psi(w, m, hb, 0, x) * mp.exp(-0.5j * omega * t) + ho_psi(w, m, hb, 1, x) * mp.exp(-1.5j * omega * t)) / mp.sqrt(2)
    add("superpose_harmonic.mean_x", {"omega": omega, "coeffs": [1, 1], "t": t, **units},
        mp.quad(lambda x: x * abs(Psi(x)) ** 2, [-14, 0, 14]), 1e-12, 1e-15)

# --- a potential on a grid: the matrix of the three-point stencil, and Numerov's recursion solved for a flat potential ---------------------
V, (lo, hi) = [2.0, 0.5, -1.0, 0.3, 1.7, 0.2, -0.6, 1.1], (-1.0, 2.6)
m, hb, dx = mp.mpf(ODD["m"]), mp.mpf(ODD["hbar"]), (mp.mpf(hi) - mp.mpf(lo)) / (len(V) + 1)
H = mp.matrix(len(V))
for i, v in enumerate(V):
    H[i, i] = hb**2 / (m * dx**2) + mp.mpf(v)
    if i:
        H[i, i - 1] = H[i - 1, i] = -hb**2 / (2 * m * dx**2)
levels = mp.eigsy(H, eigvals_only=True)
for level in (0, 3):
    add("solve1d.eigen", {"V": V, "x_min": lo, "x_max": hi, **ODD, "level": level}, levels[level], 1e-11)
flat, E = 0.4, 2.9
g = 2 * m * (mp.mpf(flat) - mp.mpf(E)) / hb**2 * dx**2 / 12          # ψ_j = dx sin(jθ)/sin θ, with the θ that the recursion turns by
turn = mp.acos((1 + 5 * g) / (1 - g))
add("solve1d.shoot", {"V": [flat] * len(V), "x_min": lo, "x_max": hi, "E": E, **ODD}, dx * mp.sin((len(V) + 1) * turn) / mp.sin(turn), 1e-11)


# --- the same on a plane: the matrix of the five-point stencil, with walls between its points ------------------------------------------------
def plane(V, region, length, m, hb):
    """The levels where `region` is positive. It is linear between two points, which puts the wall where it is 0, and the first point of
    each axis, on which the grid closes, is a wall too."""
    (nx, ny), steps = (len(V), len(V[0])), [mp.mpf(length[0]) / len(V), mp.mpf(length[1]) / len(V[0])]
    inside = [(i, j) for i in range(1, nx) for j in range(1, ny) if region is None or region[i][j] > 0]
    H = mp.matrix(len(inside))
    for p, (i, j) in enumerate(inside):
        H[p, p] = mp.mpf(V[i][j])
        for di, dj, d in (1, 0, steps[0]), (-1, 0, steps[0]), (0, 1, steps[1]), (0, -1, steps[1]):
            to, bond = ((i + di) % nx, (j + dj) % ny), hb**2 / (2 * m * d**2)
            here, there = (1, 0) if region is None or region[to[0]][to[1]] > 0 else (mp.mpf(region[i][j]), mp.mpf(region[to[0]][to[1]]))
            H[p, p] += bond * (here - there) / here
            if to in inside:
                H[p, inside.index(to)] = -bond
    return sorted(mp.eigsy(H, eigvals_only=True))


V2 = [[((3 * i + 7 * j) % 11 - 5) / 4 for j in range(5)] for i in range(7)]
ROOM = [[-0.5, -0.4, -0.3, -0.4, -0.2], [-0.4, 0.3, 0.8, 0.5, 0.1], [0.2, 0.9, 1.0, 0.7, -0.3], [-0.1, -0.6, -0.2, -0.9, -0.4],
        [-0.3, 0.6, 0.4, -0.1, -0.5], [0.1, 0.7, 1.2, 0.9, 0.2], [-0.2, 0.4, 0.5, 0.3, 0.6]]   # two rooms, one of which reaches the edges
for region, length, units, wanted in (None, (3.5, 2.0), ODD, (0, 5, 23)), (ROOM, (3.5, 2.5), {}, (0, 1, 7)), (ROOM, (2.8, 3.1), ODD, (0, 4, 16)):
    levels = plane(V2, region, length, mp.mpf(units.get("m", 1)), mp.mpf(units.get("hbar", 1)))
    for level in wanted:
        add("solve2d.eigen", {"V": V2, **({"region": region} if region else {}), "length": list(length), **units, "level": level}, levels[level], 1e-11)


# --- steps in time: every factor of a step as a matrix, the momenta as a double sum over plane waves -------------------------------------
def kinetic(n, length, link, dt, m, hb):
    """e^{−i dt (p − A)²/2mħ} on n points round a ring. link[j] is ∫A dx from point j to the next."""
    mean = mp.fsum(link) / length
    lam = [mp.fsum(link[:j]) - mean * j * length / n for j in range(n)]
    p = [hb * 2 * pi * (k - n // 2) / length - mean for k in range(n)]
    return mp.matrix([[mp.expj((lam[a] - lam[b]) / hb) / n * mp.fsum(
        mp.expj(2 * pi * mp.mpf((k - n // 2) * (a - b)) / n - p[k] ** 2 * dt / (2 * m * hb)) for k in range(n)) for b in range(n)] for a in range(n)])


start, V, length, dt, steps = [0.2, 0.5, 1.0, 0.7, 0.3, -0.4, -0.1, 0.0], [1.5, 0.0, -0.8, 0.6, 2.0, 0.1, -1.2, 0.4], 6.0, 0.35, 3
half = mp.diag([mp.expj(-mp.mpf(v) * mp.mpf(dt) / (2 * hb)) for v in V])
step = half * kinetic(8, mp.mpf(length), [mp.mpf(0)] * 8, mp.mpf(dt), m, hb) * half
v = (step**steps * mp.matrix(start))[3]
p = {"length": length, "V": V, "dt": dt, "steps": steps, **ODD, "start": start, "at": 3}
add("evolve1d.step_re", p, mp.re(v), 1e-11, 1e-14)
add("evolve1d.step_im", p, mp.im(v), 1e-11, 1e-14)

start = [[0.1, 0.4, 0.2, -0.3], [0.5, 1.0, 0.6, 0.0], [0.2, 0.7, -0.5, 0.1], [0.0, -0.2, 0.3, 0.1]]
V = [[0.0, 1.0, -0.5, 0.3], [0.8, -1.1, 0.2, 0.0], [1.4, 0.6, -0.7, 0.9], [0.1, 0.0, 0.5, -0.4]]
A = [[[0.0, 0.6, 1.1, -0.2], [0.3, -0.5, 0.4, 0.9], [0.7, 0.2, 0.0, -0.8], [-0.1, 0.4, 0.5, 0.6]],
     [[0.5, -0.3, 0.8, 0.1], [0.0, 0.7, -0.6, 0.2], [0.9, 0.1, 0.4, -0.2], [0.3, 0.6, 0.0, -0.7]]]
lengths, dt, steps = [5.0, 4.0], 0.3, 2


def along(axis, a, dt):
    """The kinetic factor of one axis on all 16 points, a line at a time."""
    out, at = mp.zeros(16), (lambda j, other: 4 * j + other) if axis == 0 else (lambda j, other: 4 * other + j)
    for other in range(4):
        on = [mp.mpf(a[j][other] if axis == 0 else a[other][j]) for j in range(4)]
        d = mp.mpf(lengths[axis]) / 4
        link = [d * (13 * (on[j] + on[(j + 1) % 4]) - on[j - 1] - on[(j + 2) % 4]) / 24 for j in range(4)]
        line = kinetic(4, mp.mpf(lengths[axis]), link, dt, m, hb)
        for i in range(4):
            for j in range(4):
                out[at(i, other), at(j, other)] = line[i, j]
    return out


half = mp.diag([mp.expj(-mp.mpf(v) * mp.mpf(dt) / (2 * hb)) for row in V for v in row])
for vector in (None, A):
    x, y = (along(axis, vector[axis] if vector else [[0] * 4] * 4, mp.mpf(dt) / (2 - axis)) for axis in (0, 1))
    v = ((half * x * y * x * half) ** steps * mp.matrix([value for row in start for value in row]))[6]
    p = {"length": lengths, "V": V, **({"A": A} if vector else {}), "dt": dt, "steps": steps, **ODD, "start": start, "at": [1, 2]}
    add("evolve2d.step_re", p, mp.re(v), 1e-11, 1e-14)
    add("evolve2d.step_im", p, mp.im(v), 1e-11, 1e-14)

# A tube of flux: round a circle, A times the way round is the flux inside it, summed here ring by ring.
flux, radius, center, length = 0.8, 1.6, [0.5, -0.3], [8.0, 6.0]
for at in ([5, 3], [2, 6]):                      # inside the tube, and outside
    x, y = (mp.mpf(s) / 8 * i - mp.mpf(s) / 2 - mp.mpf(c) for s, i, c in zip(length, at, center))
    r, R = mp.hypot(x, y), mp.mpf(radius)
    field = 2 * pi * hb * mp.mpf(flux) / (pi * R**2)              # h·flux/q over the tube's area, times q
    round_ = mp.quad(lambda s: field * s, [0, min(r, R)]) / r
    p = {"n": 8, "length": length, "flux": flux, "radius": radius, "center": center, "hbar": ODD["hbar"], "at": at}
    add("evolve2d.flux_tube", {**p, "axis": "x"}, -round_ * y / r, 1e-12)
    add("evolve2d.flux_tube", {**p, "axis": "y"}, round_ * x / r, 1e-12)

# --- a flat quantum fluid -----------------------------------------------------------------------------------------------------------
# On 8 × 4 points, with every transform written out as a sum over waves, one axis at a time, and every derivative, blur and step as a dense matrix.
NX, NY, fluid_length = 8, 4, [9.0, 4.2]
fluid_units = {"g": 0.9, "density": 0.8, **ODD}
g_, n0 = mp.mpf(0.9), mp.mpf(0.8)
psi_ = {"re": [[0.6, -0.4, -0.9, 0.1], [1.1, -0.4, -0.8, 0.6], [1.1, -0.6, -0.7, 1.0], [0.5, -0.9, -0.5, 1.0], [-0.2, -1.2, -0.5, 0.6], [-0.7, -1.3, -0.5, 0.1], [-0.6, -1.0, -0.7, -0.3], [-0.1, -0.7, -0.8, -0.2]],
        "im": [[-0.8, 0.1, -0.5, -1.3], [-0.7, 0.4, 0.0, -1.1], [-0.7, 0.5, 0.8, -0.4], [-0.6, 0.3, 1.3, 0.4], [-0.6, 0.0, 1.3, 0.8], [-0.6, -0.4, 0.8, 0.6], [-0.7, -0.5, 0.1, -0.1], [-0.8, -0.3, -0.4, -0.9]]}
V_ = [[0.3, -0.2, 0.5, 0.1], [0.0, 0.4, -0.3, 0.2], [0.6, 0.1, 0.2, -0.4], [-0.1, 0.3, 0.0, 0.5], [0.2, -0.5, 0.4, 0.1], [0.3, 0.2, -0.2, 0.0], [-0.4, 0.1, 0.3, 0.6], [0.1, 0.0, -0.1, 0.2]]
U_ = [[0.1, 0.2, -0.1, 0.0], [0.05, -0.2, 0.1, 0.15], [-0.1, 0.0, 0.2, 0.1], [0.2, 0.1, -0.05, -0.2], [0.0, 0.15, 0.1, -0.1], [-0.2, 0.05, 0.0, 0.1], [0.1, -0.15, 0.2, 0.0], [0.0, 0.1, -0.1, 0.05]]
inside_ = [[1.0 if 0 < i < 7 else 0.0] * 4 for i in range(8)]
lx, ly = map(mp.mpf, fluid_length)
dA = lx * ly / (NX * NY)
places = [(i, j) for i in range(NX) for j in range(NY)]
PSI = {(i, j): mp.mpc(psi_["re"][i][j], psi_["im"][i][j]) for i, j in places}
of = lambda table: {(i, j): mp.mpf(table[i][j]) for i, j in places}
kx_, ky_ = ([2 * pi * (j if j < n // 2 else j - n) / side for j in range(n)] for n, side in ((NX, lx), (NY, ly)))


def filtered(weight, k, n):
    """The matrix that gives each wave along one axis this weight."""
    return [[mp.fsum(weight(b, k[b]) * mp.expj(2 * pi * mp.mpf(b * (p - q)) / n) for b in range(n)) / n for q in range(n)] for p in range(n)]


def apply(X, Y, f):
    mid = f if X is None else {(i, j): mp.fsum(X[i][a] * f[a, j] for a in range(NX)) for i, j in places}
    return mid if Y is None else {(i, j): mp.fsum(Y[j][b] * mid[i, b] for b in range(NY)) for i, j in places}


Dx, Dy = filtered(lambda b, k: 0 if b == NX // 2 else 1j * k, kx_, NX), filtered(lambda b, k: 0 if b == NY // 2 else 1j * k, ky_, NY)
Dxx, Dyy = filtered(lambda b, k: -k * k, kx_, NX), filtered(lambda b, k: -k * k, ky_, NY)
slope = lambda f: (apply(Dx, None, f), apply(None, Dy, f))
wave = lambda f, a, b: mp.fsum(f[i, j] * mp.expj(-2 * pi * (mp.mpf(a * i) / NX + mp.mpf(b * j) / NY)) for i, j in places) / (NX * NY)
dens = {q: abs(PSI[q]) ** 2 for q in places}
px, py = slope(PSI)
bare = {"length": fluid_length, **fluid_units}
given = {**bare, "psi": psi_}

start = [[0.1, 0.4, 0.2, -0.3], [0.5, 1.0, 0.6, 0.0], [0.2, 0.7, -0.5, 0.1], [0.0, -0.2, 0.3, 0.1]]
for push, vector in ((1.7, None), (-0.6, A)):
    x, y = (along(axis, vector[axis] if vector else [[0] * 4] * 4, mp.mpf(dt) / (2 - axis)) for axis in (0, 1))
    v = mp.matrix([value for row in start for value in row])
    kick = lambda v: mp.matrix([z * mp.expj(-(mp.mpf(u) + mp.mpf(push) * abs(z) ** 2) * mp.mpf(dt) / (2 * hb)) for z, u in zip(v, [u for row in V for u in row])])
    for _ in range(steps):
        v = kick(x * (y * (x * kick(v))))
    p = {"length": lengths, "V": V, **({"A": A} if vector else {}), "dt": dt, "steps": steps, "g": push, **ODD, "start": start, "at": [1, 2]}
    add("evolve2d.step_re", p, mp.re(v[6]), 1e-11, 1e-14)
    add("evolve2d.step_im", p, mp.im(v[6]), 1e-11, 1e-14)

# μ from the uniform solution; ω from the two coupled equations of a small wave, as the root of their determinant.
mu = g_ * n0
add("fluid.mu", bare, mu)
add("fluid.healing", bare, mp.sqrt(hb**2 / (m * mu)))
add("fluid.speed", bare, mp.diff(lambda k: mp.sqrt((hb * k) ** 2 / (2 * m) * ((hb * k) ** 2 / (2 * m) + 2 * mu)) / hb, mp.mpf("1e-12"), h=mp.mpf("1e-14")), 1e-12)
for k in (0.3, 2.5):
    e_ = (hb * mp.mpf(k)) ** 2 / (2 * m)
    det = lambda w: mp.det(mp.matrix([[e_ + mu - hb * w, mu], [mu, e_ + mu + hb * w]]))
    add("fluid.frequency", {**bare, "k": k}, mp.findroot(det, mp.sqrt(e_ * e_ + 2 * e_ * mu) / hb * mp.mpf("1.01")), 1e-12)
# The positive-frequency eigenvector is (u, −v). Normalise it by the difference of squares.
for k in (1e-5, 0.3, 2.5, 1e9):
    e_ = (hb * mp.mpf(k)) ** 2 / (2 * m)
    energies, modes = mp.eig(mp.matrix([[e_ + mu, mu], [-mu, -e_ - mu]]))
    mode = modes[:, energies.index(max(energies))]
    u, v = (abs(a) / mp.sqrt(mode[0] ** 2 - mode[1] ** 2) for a in mode)
    for name, value in (("u", u), ("v", v), ("structure", (u - v) ** 2)):
        add("fluid.bogoliubov." + name, {**bare, "k": k}, value)
# The longest step: in one step the shortest wave turns by its kinetic energy and is sheared by the push, and where the trace of that is −2 it begins to grow.
top = hb * (kx_[NX // 2] ** 2 + ky_[NY // 2] ** 2) / (2 * m)
trace_of = lambda dt: mp.re((mp.matrix([[mp.cos(top * dt), mp.sin(top * dt)], [-mp.sin(top * dt), mp.cos(top * dt)]]) * mp.matrix([[1, 0], [-2 * mu * dt / hb, 1]]))[0, 0]) + mp.cos(top * dt)
add("fluid.longest_step", bare, mp.findroot(lambda dt: trace_of(dt) + 2, (mp.mpf("0.5") * pi / top, mp.mpf("0.999") * pi / top), solver="anderson"), 1e-12)

# The induced velocity is perpendicular to the separation, so the distance
# stays fixed. Exponentiate the coupled equations of both points at once.
def vortex_orbit(x1, y1, x2, y2, circulation, t):
    params = dict(x1=x1, y1=y1, x2=x2, y2=y2, circulation=circulation, t=t)
    initial = mp.matrix([x1, y1, x2, y2])
    distance = mp.norm(initial[:2] - initial[2:])
    induced = circulation / (2 * pi * distance**2)
    generator = induced * mp.matrix([[0, -1, 0, 1], [1, 0, -1, 0], [0, 1, 0, -1], [-1, 0, 1, 0]])
    final = mp.expm(t * generator) * initial
    for field, value in zip(("x1", "y1", "x2", "y2", "distance", "omega"), (*final, distance, 2 * induced)):
        add("fluid.vortex_pair." + field, params, value, 1e-12, 1e-14)


vortex_orbit(2, 1, -1, 5, 3.75, 4.5)
vortex_orbit(-0.75, 1, 0.25, -0.5, -4.25, 1.75)
vortex_orbit(1.5, -1, 2, -1.5, 1, -2.25)

# Solve the two midpoint equations together at high precision. Recover the loss from the endpoints.
for frequency, rate, dt, steps in ((1.25, 0.0, 0.2, 13), (2.0, 0.3, 0.06, 47), (1.5, 1.5, 0.4, 5), (0.7, 3.0, 1.1, 4), (0.0, 0.25, 0.125, 9)):
    mode = dict(omega=frequency, rate=rate, q=0.75, p=-0.125, dt=dt, steps=steps)
    half = mp.matrix([[0, frequency], [-frequency, -2 * rate]]) * (mp.mpf(dt) / 2)
    start_mode = mp.matrix([mode["q"], mode["p"]])
    final_mode = ((mp.eye(2) - half)**-1 * (mp.eye(2) + half))**steps * start_mode
    removed = (mp.fdot(start_mode, start_mode) - mp.fdot(final_mode, final_mode)) / 2
    for component, value in zip(("q", "p", "loss"), (*final_mode, removed)):
        add("fluid.damped_mode." + component, mode, value, 1e-12, 1e-14)

# The fastest fading: one look to the next of x″ = −ω²x − 2Γ·(the change between the last two looks)/τ, which begins to grow where an eigenvalue has the size 1.
for k, tau in ((0.9, 0.25), (1.3, 0.6)):
    e_ = (hb * mp.mpf(k)) ** 2 / (2 * m)
    w, tau_ = mp.sqrt(e_ * e_ + 2 * e_ * mu) / hb, mp.mpf(tau)
    C, S = mp.cos(w * tau_), mp.sin(w * tau_)

    def largest(rate):
        F = 2 * rate / tau_
        return max(abs(v) for v in mp.eig(mp.matrix([[C - F * (1 - C) / w**2, S / w, F * (1 - C) / w**2], [-w * S - F * S / w, C, F * S / w], [1, 0, 0]]), left=False, right=False)) - 1

    lo, hi = 1 / tau_ / 100, 2 / tau_
    for _ in range(120):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if largest(mid) < 0 else (lo, mid)
    add("fluid.fastest_fading", {**bare, "k": k, "time": tau}, lo, 1e-11)
add("fluid.fastest_fading", {**bare, "k": 2.5, "time": 0.4}, 0, 0, 1e-15)
lap = apply(Dxx, None, PSI), apply(None, Dyy, PSI)
for potential in (None, V_):
    total = mp.fsum(-hb**2 / (2 * m) * mp.re(mp.conj(PSI[q]) * (lap[0][q] + lap[1][q])) + g_ / 2 * (dens[q] - n0) ** 2 + (of(potential)[q] * dens[q] if potential else 0) for q in places)
    add("fluid.energy", {**given, **({"V": potential} if potential else {})}, total * dA, 1e-12)

# Momentum from the current in position space, kinetic energy from the Laplacian.
mass_ = m * dA * mp.fsum(dens.values())
px_, py_ = (hb * dA * mp.fsum(mp.im(mp.conj(PSI[q]) * f[q]) for q in places) for f in (px, py))
kinetic_ = -hb**2 / (2 * m) * dA * mp.fsum(mp.re(mp.conj(PSI[q]) * (lap[0][q] + lap[1][q])) for q in places)
bulk_ = (px_**2 + py_**2) / (2 * mass_)
for name, value in (("mass", mass_), ("px", px_), ("py", py_), ("vx", px_ / mass_), ("vy", py_ / mass_),
                    ("kinetic", kinetic_), ("bulk", bulk_), ("internal", kinetic_ - bulk_)):
    add(f"fluid.motion.{name}", given, value)

flow = [{q: mp.im(mp.conj(PSI[q]) * f[q]) / abs(PSI[q]) for q in places} for f in (px, py)]
press = [{q: mp.re(mp.conj(PSI[q]) * f[q]) / abs(PSI[q]) for q in places} for f in (px, py)]
dk_ = 2 * pi / min(lx, ly)
for ring in (0, 1):
    sums = {"vortical": mp.mpf(0), "sound": mp.mpf(0), "pressure": mp.mpf(0), "squeezed": mp.mpf(0)}
    for a, b in places:
        q2 = kx_[a] ** 2 + ky_[b] ** 2
        if int(mp.floor(mp.sqrt(q2) / dk_ + mp.mpf(0.5))) != ring:
            continue
        ux, uy = (wave(f, a, b) for f in flow)
        # The flow across k is that of vortices, and along k that of sound.
        across = abs(kx_[a] * uy - ky_[b] * ux) ** 2 / q2 if q2 else abs(ux) ** 2 + abs(uy) ** 2
        sums["vortical"] += hb**2 / (2 * m) * across
        sums["sound"] += hb**2 / (2 * m) * (abs(ux) ** 2 + abs(uy) ** 2 - across)
        sums["pressure"] += hb**2 / (2 * m) * sum(abs(wave(f, a, b)) ** 2 for f in press)
        sums["squeezed"] += g_ / 2 * abs(wave({q: (dens[q] - n0) * mp.mpf(inside_[q[0]][q[1]]) for q in places}, a, b)) ** 2
    for name, value in sums.items():
        add(f"fluid.spectra.{name}", {**given, "inside": inside_, "ring": ring}, value * lx * ly / dk_, 1e-11, 1e-13)
# At any one k, for fields with nothing outside the grid: a sum over directions, which for waves of finite width is as good as the integral.
for k in (0.8, 2.9):
    around = 60
    sums = dict.fromkeys(("vortical", "sound", "pressure", "squeezed"), mp.mpf(0))
    for turn in range(around):
        ex, ey = mp.cos(2 * pi * turn / around), mp.sin(2 * pi * turn / around)
        far = lambda f: mp.fsum(f[i, j] * mp.expj(-k * (ex * i * lx / NX + ey * j * ly / NY)) for i, j in places) * dA
        ux, uy = map(far, flow)
        sums["vortical"] += hb**2 / (2 * m) * abs(ex * uy - ey * ux) ** 2
        sums["sound"] += hb**2 / (2 * m) * abs(ex * ux + ey * uy) ** 2
        sums["pressure"] += hb**2 / (2 * m) * sum(abs(far(f)) ** 2 for f in press)
        sums["squeezed"] += g_ / 2 * abs(far({q: (dens[q] - n0) * mp.mpf(inside_[q[0]][q[1]]) for q in places})) ** 2
    for name, value in sums.items():
        add(f"fluid.spectra_at.{name}", {**given, "inside": inside_, "k": k}, value * k / (2 * pi * around), 1e-9, 1e-12)

U, W = of(V_), of(U_)
force = [[{q: -dens[q] * mp.re(f[q]) for q in places} for f in slope(field)] for field in (U, W)]
for K in (0.8, 1.9):
    Sx, Sy = (filtered(lambda b, k: mp.exp(-k * k / (2 * mp.mpf(K) ** 2)), k, n) for k, n in ((kx_, NX), (ky_, NY)))
    soft = lambda f: {q: mp.re(v) for q, v in apply(Sx, Sy, f).items()}
    mass = {q: m * v for q, v in soft(dens).items()}
    assert min(mass.values()) > m * n0 / 1000                                       # so that the least density does not come in
    v = [{q: s[q] / mass[q] for q in places} for s in (soft({q: hb * mp.im(mp.conj(PSI[q]) * f[q]) for q in places}) for f in (px, py))]
    bend = {(0, 0): apply(Dxx, None, dens), (0, 1): apply(Dx, Dy, dens), (1, 1): apply(None, Dyy, dens)}
    R = {}
    for a, b in ((0, 0), (0, 1), (1, 1)):
        T = {q: hb**2 / m * (mp.re(mp.conj((px, py)[a][q]) * (px, py)[b][q]) - mp.re(bend[a, b][q]) / 4) + (g_ * dens[q] ** 2 / 2 if a == b else 0) for q in places}
        smooth = soft(T)
        R[a, b] = R[b, a] = {q: smooth[q] - mass[q] * v[a][q] * v[b][q] for q in places}
    dv = [[{q: mp.re(x) for q, x in f.items()} for f in slope(c)] for c in v]
    trace = {q: (R[0, 0][q] + R[1, 1][q]) / 2 for q in places}
    values = {"held": mp.fsum(mass[q] * (v[0][q] ** 2 + v[1][q] ** 2) for q in places) / 2,
              "up": mp.fsum((R[a, b][q] - (trace[q] if a == b else 0)) * dv[a][b][q] for a in (0, 1) for b in (0, 1) for q in places),
              "pressure": mp.fsum(trace[q] * (dv[0][0][q] + dv[1][1][q]) for q in places)}
    for name, pair_ in zip(("beams", "loop"), force):
        values[name] = mp.fsum(v[a][q] * f[q] for a, f in enumerate(map(soft, pair_)) for q in places)
    for name, value in values.items():
        add(f"fluid.flux.{name}", {**given, "V": V_, "loop": U_, "scale": K}, value * dA, 1e-10, 1e-12)

# The phase once around every square of four points, by the argument of the ratios of neighbours, and where the plane through them is zero.
found = []
for i, j in places:
    a, b, c, d = (PSI[at] for at in ((i, j), ((i + 1) % NX, j), ((i + 1) % NX, (j + 1) % NY), (i, (j + 1) % NY)))
    round_ = mp.arg(b / a) + mp.arg(c / b) + mp.arg(d / c) + mp.arg(a / d)
    if abs(round_) > 1:
        level, east, north = (a + b + c + d) / 4, (b + c - a - d) / 2, (c + d - a - b) / 2
        u = mp.lu_solve(mp.matrix([[mp.re(east), mp.re(north)], [mp.im(east), mp.im(north)]]), -mp.matrix([mp.re(level), mp.im(level)]))
        u = [min(max(v, mp.mpf(-0.5)), mp.mpf(0.5)) + 0.5 for v in u]
        found.append({"x": -lx / 2 + (i + u[0]) * lx / NX, "y": -ly / 2 + (j + u[1]) * ly / NY, "sign": mp.sign(round_)})
assert len(found) >= 2 and sum(v["sign"] for v in found) == 0
add("fluid.vortices.count", given, len(found))
for at in range(2):
    for name, value in found[at].items():
        add(f"fluid.vortices.{name}", {**given, "at": at}, value, 1e-11, 1e-13)

# The loop: 2mΓ(k)/(n₀k²) times how fast each wave changes between two looks. Here Γ(k) = rate·e^{−k²}.
rate, time = 0.4, 0.05                       # no wave of these is asked to fade faster than half of what the loop can do
now = {q: dens[q] + W[q] for q in places}
for most, at in ((50.0, [2, 1]), (50.0, [5, 3]), (0.1, [2, 1])):
    push = mp.fsum(2 * m * mp.mpf(rate) * mp.exp(-(kx_[a] ** 2 + ky_[b] ** 2)) / (n0 * (kx_[a] ** 2 + ky_[b] ** 2)) * mp.re(
        wave({q: W[q] / mp.mpf(time) for q in places}, a, b) * mp.expj(2 * pi * (mp.mpf(a * at[0]) / NX + mp.mpf(b * at[1]) / NY))) for a, b in places if (a, b) != (0, 0))
    add("fluid.loop", {**given, "change": U_, "rate": rate, "time": time, "most": most, "at": at}, min(max(push, -mp.mpf(most)), mp.mpf(most)), 1e-11, 1e-13)

# Vortices between four walls: θ₁ of a square lattice by its infinite product, on a cell twice as wide as the box.
def theta_1(z, wide):
    q = mp.exp(-pi)
    z = pi * z / wide
    return mp.sin(z) * mp.nprod(lambda r: 1 - 2 * q ** (2 * r) * mp.cos(2 * z) + q ** (4 * r), [1, 30])


ones = {"re": [[1.0] * 8] * 8, "im": [[0.0] * 8] * 8}
vortex_list, side = [{"x": -0.7, "y": 0.4, "sign": 1}, {"x": 1.2, "y": -0.9, "sign": -1}], 5.0
for at in ([3, 5], [6, 2], [0, 7]):
    X, Y = (min(max(-4 + mp.mpf(i), -mp.mpf(2.5)), mp.mpf(2.5)) for i in at)
    z = mp.mpc(1)
    for vortex in vortex_list:
        x0, y0, way = mp.mpf(vortex["x"]), mp.mpf(vortex["y"]), vortex["sign"]
        for u, v, turn in ((x0, y0, way), (-5 - x0, y0, -way), (x0, -5 - y0, -way), (-5 - x0, -5 - y0, way)):
            f = theta_1(mp.mpc(X - u, Y - v), 10)
            z *= mp.expj(turn * mp.arg(f))
        r2 = (X - x0) ** 2 + (Y - y0) ** 2
        z *= mp.sqrt(r2 / (r2 + hb**2 / (m * mu) / mp.mpf("0.8249") ** 2))
    p = {"length": [8.0, 8.0], **fluid_units, "psi": ones, "vortices": vortex_list, "side": side, "at": at}
    add("fluid.imprint_re", p, mp.re(z), 1e-11, 1e-13)
    add("fluid.imprint_im", p, mp.im(z), 1e-11, 1e-13)

# Coming to rest: steps of e^{−(H − μ)τ/ħ}, here two of them.
time = 0.8
count = max(int(mp.floor(mp.mpf(time) * mu / (hb / 5) + mp.mpf(0.5))), 1)
tau = mp.mpf(time) / count / hb
Fx, Fy = (filtered(lambda b, k: mp.exp(-tau * hb**2 * k * k / (2 * m)), k, n) for k, n in ((kx_, NX), (ky_, NY)))
press_ = lambda f: {q: f[q] * mp.exp(-tau / 2 * (U[q] + g_ * abs(f[q]) ** 2 - mu)) for q in places}
rest = PSI
for _ in range(count):
    rest = press_(apply(Fx, Fy, press_(rest)))
add("fluid.settle_re", {**given, "V": V_, "time": time, "at": [3, 1]}, mp.re(rest[3, 1]), 1e-11, 1e-13)
add("fluid.settle_im", {**given, "V": V_, "time": time, "at": [3, 1]}, mp.im(rest[3, 1]), 1e-11, 1e-13)

# Squeezed flat: g is the push in space, 4πħ²a/m, times the mean of the squared density of the ground state across the plane.
a_, omega_ = 0.05, 1.9
ell = mp.sqrt(hb / (m * mp.mpf(omega_)))
across = mp.quad(lambda z: (mp.exp(-(z / ell) ** 2) / (mp.sqrt(pi) * ell)) ** 2, [-mp.inf, 0, mp.inf])
for name, value in (("thickness", ell), ("g", 4 * pi * hb**2 * mp.mpf(a_) / m * across), ("strength", 4 * pi * mp.mpf(a_) * across)):
    add(f"fluid.flat.{name}", {"a": a_, "omega": omega_, **ODD}, value)
for at in ([1, 3], [4, 4], [6, 7]):
    X, Y = (abs(-mp.mpf(6) + mp.mpf(12) * i / 8) for i in at)
    add("fluid.box", {"n": 8, "length": 12.0, "side": 7.0, "height": 5.0, "edge": 0.8, "at": at}, 5 / (1 + mp.exp(-2 * (max(X, Y) - mp.mpf(3.5)) / mp.mpf(0.8))), 1e-12, 1e-15)

# List all nine images explicitly. Two negative vortices could both lead to the first one in the second picture.
def vortex_links():
    before = [dict(x=4.75, y=-2.75, sign=1), dict(x=0, y=0, sign=-1), dict(x=0.5, y=0, sign=-1)]
    after = [dict(x=0, y=0, sign=-1), dict(x=-4.75, y=2.5, sign=1)]
    p = dict(before=before, after=after, period=[10, 6], reach=1)
    candidates = []
    for i, a in enumerate(before):
        for j, b in enumerate(after):
            for u, v in itertools.product((-10, 0, 10), (-6, 0, 6)):
                d = mp.mpc(b["x"] + u - a["x"], b["y"] + v - a["y"])
                if abs(d) <= p["reach"] and a["sign"] == b["sign"]:
                    candidates.append((i, j, d))
    links = [d for i, j, d in candidates if sum(k == i or l == j for k, l, _ in candidates) == 1]
    add("fluid.link.count", p, len(links))
    add("fluid.link.dx", p, links[0].real)
    add("fluid.link.dy", p, links[0].imag)
    # Compare each edge with every other edge incident to either end.
    nearest = [d for i, j, d in candidates
               if all(abs(d) < abs(e) for k, l, e in candidates if (k == i) != (l == j))]
    add("fluid.nearest.count", p, len(nearest))
    add("fluid.nearest.dx", p, nearest[0].real)
    add("fluid.nearest.dy", p, nearest[0].imag)


vortex_links()

# Enumerate all feasible orders and find one with the preferred gap first.
def sampling_gaps():
    for short, long in [(0, 0), (0, 2), (2, 0), (1, 2)]:
        for prefer_long in (False, True):
            orders = itertools.permutations([1] * short + [2] * long)
            order = min(orders, key=lambda xs: bool(xs) and xs[0] != 1 + prefer_long)
            p = dict(short=short, long=long, prefer_long=prefer_long)
            add("fluid.next_gap.gap", p, order[0] if order else 0, 0, 0)
            add("fluid.next_gap.short", p, order[1:].count(1), 0, 0)
            add("fluid.next_gap.long", p, order[1:].count(2), 0, 0)


sampling_gaps()

# The roots of x²+t²−0.4+i y lie on a circle in the x,t plane. Only the middle
# sample cuts the circle, giving four crossings and a repeated starting point.
# A straight unit vortex on three planes meets all three at the same position.
def vortex_histories():
    straight = [0, 1.4, -1.4, 3]
    circle = [float(mp.arg(mp.mpc(x*x+t*t-mp.mpf("0.4"), y)))
              for t in (-1, 0, 1) for y in (-.5, .5) for x in (-1, 0, 1)]
    for shape, phases, n, points, dt, ambiguous in [
        ([2, 2, 3], straight * 3, 1, 3, 2, 0),
        ([2, 2, 3], [-v for v in straight] * 3, 1, 3, -2, 0),
        ([3, 2, 3], circle, 1, 5, 0, 0),
        # Reversing the sign on the second plane forces additional side crossings.
        ([2, 2, 2], straight + [-v for v in straight], 0, 0, 0, 1),
    ]:
        p = dict(phases=phases, shape=shape, periodic=False)
        for key, value in (("paths", n), ("points", points), ("dt", dt), ("ambiguous", ambiguous), ("masked", 0)):
            add("fluid.worldlines." + key, p, value, 0, 0)


vortex_histories()

# --- damped cat states: amplitude damping applied to the density matrix in the number basis, not the closed form -------------
def cat_rho(alpha, phase, kappa, omega, t, size=36):
    """ρ_mn(t) of N(|α⟩ + e^{iφ}|−α⟩), from the Kraus sum of a zero-temperature loss channel."""
    alpha, phase = mp.mpc(alpha), mp.mpf(phase)
    c = [mp.exp(-abs(alpha) ** 2 / 2) * alpha**n / mp.sqrt(mp.factorial(n)) * (1 + mp.exp(1j * phase) * (-1) ** n)
         for n in range(2 * size)]
    nrm = mp.sqrt(sum(abs(v) ** 2 for v in c))
    c = [v / nrm * mp.exp(-1j * omega * n * t) for n, v in enumerate(c)]
    eta = mp.exp(-mp.mpf(kappa) * t)
    w = [[mp.sqrt(mp.binomial(n + k, k) * (1 - eta) ** k * eta**n) for k in range(size)] for n in range(size)]
    return [[sum(w[a][k] * w[b][k] * c[a + k] * mp.conj(c[b + k]) for k in range(size)) for b in range(size)] for a in range(size)]


def oscillator_row(size, xi):
    """ψ_0 … ψ_{size−1} at ξ = x/x₀, in units of 1/√x₀."""
    row = [pi ** mp.mpf(-0.25) * mp.exp(-xi**2 / 2), 0]
    row[1] = mp.sqrt(2) * xi * row[0]
    for n in range(1, size - 1):
        row.append(mp.sqrt(mp.mpf(2) / (n + 1)) * xi * row[n] - mp.sqrt(mp.mpf(n) / (n + 1)) * row[n - 1])
    return row


for alpha, phase, kappa, omega, m, hb, t, x, p_ in [
        ([1.3, 0.0], 0.0, 0.0, 1.0, 1.0, 1.0, 0.0, 0.2, 0.5), ([1.3, 0.4], 0.9, 0.35, 1.0, 1.0, 1.0, 0.8, 0.3, -0.6),
        ([1.1, -0.5], 3.141592653589793, 0.2, 1.7, 0.6, 1.3, 1.9, -0.4, 0.7)]:
    size = 36
    rho = cat_rho(mp.mpc(*alpha), phase, kappa, mp.mpf(omega), mp.mpf(t), size)
    x0 = mp.sqrt(mp.mpf(hb) / (mp.mpf(m) * omega))
    xi, eta = x / x0, p_ * x0 / hb

    def between(a, b):
        ra, rb = oscillator_row(size, a), oscillator_row(size, b)
        return sum(ra[i] * sum(rho[i][j] * rb[j] for j in range(size)) for i in range(size))

    # The integrand is entire and dies like a Gaussian, so the trapezoid rule converges faster than any power of the step.
    h_, reach = mp.mpf(1) / 12, 108
    W = sum(mp.re(between(xi - s * h_, xi + s * h_) * mp.exp(2j * eta * s * h_)) for s in range(-reach, reach + 1)) * h_ / (pi * hb)
    p = {"alpha": alpha, "phase": phase, "kappa": kappa, "omega": omega, "m": m, "hbar": hb, "t": t}
    add("cat.wigner", {**p, "x": x, "p": p_}, W, 1e-11, 1e-14)
    add("cat.density", {**p, "x": x}, mp.re(between(xi, xi)) / x0, 1e-11, 1e-14)
    add("cat.mean_n", p, mp.re(sum(n * rho[n][n] for n in range(size))), 1e-11)
    add("cat.purity", p, sum(abs(v) ** 2 for row in rho for v in row), 1e-11)

# The Wigner function of a wave on a grid: the integral that defines it, over a packet that dies well before the grid ends.
s0, x0, k0, x, p_ = (mp.mpf(v) for v in (0.9, 0.5, 1.2, 1.25, 1.1))
hb = mp.mpf(ODD["hbar"])
psi = lambda x: (2 * pi * s0**2) ** mp.mpf(-0.25) * mp.exp(-(x - x0) ** 2 / (4 * s0**2) + 1j * k0 * x)
W = mp.quad(lambda y: mp.re(mp.conj(psi(x + y)) * psi(x - y) * mp.exp(2j * p_ * y / hb)), [-16, 0, 16]) / (pi * hb)
add("phase_space.wigner", {"n": 128, "length": 32.0, "sigma0": 0.9, "x0": 0.5, "k0": 1.2, "hbar": ODD["hbar"], "at": 69, "p": 1.1}, W, 1e-11)

# --- hydrogen: mpmath's Laguerre and Legendre functions, moments by quadrature -------------------------------------------------
def hyd_R(n, l, r, a=1):
    rho = 2 * r / (n * mp.mpf(a))
    c = mp.sqrt((2 / (n * mp.mpf(a))) ** 3 * mp.factorial(n - l - 1) / (2 * n * mp.factorial(n + l)))
    return c * mp.exp(-rho / 2) * rho**l * mp.laguerre(n - l - 1, 2 * l + 1, rho)


def hyd_Y(l, m, u):
    """The θ part of Y_lm by Rodrigues' formula, with the Condon–Shortley sign."""
    q = abs(m)
    poly = mp.taylor(lambda v: (v * v - 1) ** l, 0, 2 * l)
    for _ in range(l + q):
        poly = [k * c for k, c in enumerate(poly)][1:]
    P = (-1) ** q * (1 - u * u) ** (mp.mpf(q) / 2) * mp.polyval(poly[::-1], u) / (2**l * mp.factorial(l))
    v = mp.sqrt((2 * l + 1) / (4 * pi) * mp.factorial(l - q) / mp.factorial(l + q)) * P
    return v * (-1) ** q if m < 0 else v


for Z, m, k, hb in [(1.0, 1.0, 1.0, 1.0), (2.0, 0.9, 1.4, 1.1)]:
    a = mp.mpf(hb) ** 2 / (mp.mpf(m) * k * Z)
    p = {"Z": Z, "m": m, "k": k, "hbar": hb}
    for n, l in [(1, 0), (2, 1), (3, 1), (4, 0)]:
        cuts = [0, 2 * a, 8 * a, 20 * a, 60 * a, 160 * a]
        f = lambda r: r * hyd_R(n, l, r, a)
        H = mp.quad(lambda r: mp.mpf(hb) ** 2 / (2 * mp.mpf(m)) * mp.diff(f, r) ** 2
                    + (mp.mpf(hb) ** 2 * l * (l + 1) / (2 * mp.mpf(m) * r**2) - mp.mpf(Z) * k / r) * f(r) ** 2, cuts)
        add("hydrogen.energy", {**p, "n": n}, H, 1e-12)
        add("hydrogen.mean_r", {**p, "n": n, "l": l}, mp.quad(lambda r: r * f(r) ** 2, cuts), 1e-12)
        add("hydrogen.radial", {**p, "n": n, "l": l, "r": 1.7}, hyd_R(n, l, mp.mpf(1.7), a), 1e-12, 1e-15)
for l, m, u in [(0, 0, 0.3), (1, 1, 0.3), (2, -1, -0.8), (3, 0, 0.45), (4, 3, 0.1), (5, -5, 0.6)]:
    add("hydrogen.polar", {"l": l, "m": m, "u": u}, hyd_Y(l, m, mp.mpf(u)), 1e-12, 1e-15)
ion = {"Z": 2.0, "m": 0.9, "k": 1.4, "hbar": 1.1}
for s1, s2, units in [([2, 1, 0], [1, 0, 0], {}), ([1, 0, 0], [2, 1, 1], {}), ([3, 2, 1], [2, 1, 0], {}), ([3, 0, 0], [2, 1, -1], {}),
                      ([4, 3, -2], [3, 2, -1], {}), ([2, 1, 0], [2, 0, 0], {}), ([3, 2, 0], [1, 0, 0], {}),
                      ([4, 3, 2], [3, 2, 2], {}), ([4, 3, -3], [5, 4, -3], {}), ([3, 2, 1], [2, 1, 1], ion), ([3, 2, 2], [2, 1, 1], ion)]:
    (n1, l1, m1), (n2, l2, m2) = s1, s2
    cuts = [0, 5, 20, 60, 160]
    a = mp.mpf(units["hbar"]) ** 2 / (mp.mpf(units["m"]) * mp.mpf(units["k"]) * mp.mpf(units["Z"])) if units else 1
    R = mp.quad(lambda r: hyd_R(n1, l1, r, a) * r**3 * hyd_R(n2, l2, r, a), cuts)
    if m1 == m2:
        ang = 2 * pi * mp.quad(lambda u: hyd_Y(l1, m1, u) * u * hyd_Y(l2, m2, u), [-1, 0, 1])
        x, z = mp.mpf(0), R * ang
    else:   # cos φ joins m to m ± 1 with ∫ e^{−im₁φ} cos φ e^{im₂φ} dφ = π; θ = arccos u keeps the integrand smooth
        ang = pi * mp.quad(lambda th: hyd_Y(l1, m1, mp.cos(th)) * mp.sin(th) ** 2 * hyd_Y(l2, m2, mp.cos(th)), [0, pi / 2, pi])
        x, z = R * ang, mp.mpf(0)
    add("hydrogen.x_matrix", {"s1": s1, "s2": s2, **units}, x, 1e-12, 1e-14)
    add("hydrogen.z_matrix", {"s1": s1, "s2": s2, **units}, z, 1e-12, 1e-14)

# --- a driven qubit: matrix exponentials of the 2 × 2 Hamiltonian ---------------------------------------------------------------
def qubit_u(omega, delta, phase, t):
    omega, delta, phase, t = map(mp.mpf, (omega, delta, phase, t))
    H = mp.matrix([[delta, omega * mp.exp(-1j * phase)], [omega * mp.exp(1j * phase), -delta]]) / 2
    return mp.expm(-1j * H * t)


for omega, delta, t in [(1.0, 0.0, 3.141592653589793), (1.0, 0.7, 2.2), (2.5, -4.0, 1.3)]:
    add("qubit.rabi", {"omega": omega, "delta": delta, "t": t}, abs((qubit_u(omega, delta, 0, t) * mp.matrix([1, 0]))[1]) ** 2, 1e-12, 1e-15)
for omega, delta, wait in [(5.0, 0.0, 2.0), (5.0, 0.6, 3.0), (2.0, -1.5, 1.2)]:
    half = pi / (2 * mp.mpf(omega))
    out = qubit_u(omega, delta, 0, half) * qubit_u(0, delta, 0, wait) * qubit_u(omega, delta, 0, half) * mp.matrix([1, 0])
    add("qubit.ramsey", {"omega": omega, "delta": delta, "wait": wait}, abs(out[1]) ** 2, 1e-12, 1e-15)
for v, omega, delta, phase, t in [((0.6, 0.0, 0.8), 1.3, 0.4, 0.9, 1.7), ((0.0, -1.0, 0.0), 0.5, -2.0, 4.0, 2.1)]:
    out = qubit_u(omega, delta, phase, t)
    rho = (mp.eye(2) + mp.matrix([[v[2], v[0] - 1j * v[1]], [v[0] + 1j * v[1], -v[2]]])) / 2
    rho = out * rho * out.H
    p = {"v": list(v), "omega": omega, "delta": delta, "phase": phase, "t": t}
    for axis, value in (("x", 2 * mp.re(rho[1, 0])), ("y", 2 * mp.im(rho[1, 0])), ("z", mp.re(rho[0, 0] - rho[1, 1]))):
        add("qubit.rotate", {**p, "axis": axis}, value, 1e-12, 1e-14)

# --- the singlet: projectors on the 4 × 4 state, and the local model by integrating over its hidden direction --------------------
def spin_up(angle):
    """Projector on spin up along `angle` from z, in the x–z plane."""
    c, s = mp.cos(angle), mp.sin(angle)
    return mp.matrix([[1 + c, s], [s, 1 - c]]) / 2


for a, b, v in [(0.0, 0.0, 1.0), (0.3, 1.9, 1.0), (1.5707963267948966, 0.7853981633974483, 0.8)]:
    psi = [0, 1 / mp.sqrt(2), -1 / mp.sqrt(2), 0]
    A, B = spin_up(mp.mpf(a)), spin_up(mp.mpf(b))
    pure = sum(psi[2 * i + j] * A[i, k] * B[j, l] * psi[2 * k + l] for i in range(2) for j in range(2) for k in range(2) for l in range(2))
    add("bell.pp", {"a": a, "b": b, "visibility": v}, v * pure + (1 - mp.mpf(v)) / 4, 1e-12, 1e-15)
for a, b in [(0.0, 0.785), (0.4, 3.9), (-1.0, 5.0)]:
    # −sign cos(a − λ) sign cos(b − λ) changes only where a cosine vanishes, so each piece between those is constant.
    cuts = sorted([mp.mpf(0), 2 * pi] + [(mp.mpf(s) + pi / 2 + k * pi) % (2 * pi) for s in (a, b) for k in (0, 1)])
    E = -sum((hi - lo) * mp.sign(mp.cos(a - (lo + hi) / 2)) * mp.sign(mp.cos(b - (lo + hi) / 2)) for lo, hi in zip(cuts, cuts[1:]))
    add("bell.local_correlation", {"a": a, "b": b}, E / (2 * pi), 1e-12, 1e-15)

# --- the quantum eraser: light from each slit by quadrature over its opening, then the partner's state projected at x ----------------------
for d, a, wave, L, x, theta, phase, coh in [(1.0, 0.25, 1.0, 1.0, 0.37, 1.2, 0.8, 1.0), (0.4, 0.1, 0.00081, 1000.0, 1.3, 1.5707963267948966, 4.0, 0.7),
                                            (0.5, 0.5, 2.0, 3.0, -4.4, 0.0, 0.3, 1.0), (3.0, 1.0, 1.0, 1.0, 0.0, 2.6, 3.0, 0.25)]:
    d_, a_, x_, lam = mp.mpf(d), mp.mpf(a), mp.mpf(x), mp.mpf(wave) * mp.mpf(L)
    light = lambda at: mp.quad(lambda q: mp.expj(-2 * pi * x_ * q / lam), [at - a_ / 2, at + a_ / 2]) / mp.sqrt(a_ * lam)
    A, B = light(d_ / 2), light(-d_ / 2)
    rho = mp.matrix([[abs(A) ** 2, coh * A * mp.conj(B)], [coh * B * mp.conj(A), abs(B) ** 2]]) / 2
    up = mp.matrix([mp.cos(mp.mpf(theta) / 2), mp.expj(phase) * mp.sin(mp.mpf(theta) / 2)])
    down = mp.matrix([mp.sin(mp.mpf(theta) / 2), -mp.expj(phase) * mp.cos(mp.mpf(theta) / 2)])
    p = {"separation": d, "width": a, "wavelength": wave, "distance": L, "x": x, "theta": theta, "phase": phase, "coherence": coh}
    for name, v in (("plus", up), ("minus", down)):
        add(f"eraser.{name}", p, mp.re((v.H * rho * v)[0]), 1e-12, 1e-14)

# --- ghost imaging: each source from its own definition along one axis, far plane by Fourier sums ------------------------------------------
def fourier_sum(f, k, reach, n=120):
    """(1/√2π) ∫ f(x) e^{−ikx} dx by the trapezoid rule, which converges faster than any power for these Gaussians."""
    h = mp.mpf(reach) / n
    return h / mp.sqrt(2 * pi) * mp.fsum(f(j * h) * mp.expj(-k * j * h) for j in range(-n, n + 1))


def normal(x, v):
    return mp.exp(-x * x / (2 * v)) / mp.sqrt(2 * pi * v)


def ghost_axis(kind, plane, delta, spread):
    """Along one axis: the parts of the joint density, as functions of the two particles' places or momenta."""
    d, s = mp.mpf(delta), mp.mpf(spread)
    if kind == "entangled":
        psi = lambda a, b: mp.sqrt(normal(a - b, d * d) * normal((a + b) / 2, s * s))
        if plane == "position":
            return [lambda a, b: psi(a, b) ** 2]
        # ψ factorises in u = x₁ − x₂ and v = (x₁ + x₂)/2, whose momenta are (k₁ − k₂)/2 and k₁ + k₂.
        return [lambda a, b: abs(fourier_sum(lambda u: mp.sqrt(normal(u, d * d)), (a - b) / 2, 20 * d)
                                 * fourier_sum(lambda v: mp.sqrt(normal(v, s * s)), a + b, 20 * s)) ** 2]
    if kind == "classical":
        packet, centre = d * d / 2, s * s - d * d / 4      # two packets round one centre, and the centre's variance
        if plane == "position":
            return [lambda a, b: mp.quad(lambda c: normal(c, centre) * normal(a - c, packet) * normal(b - c, packet), mp.linspace(-9 * s, 9 * s, 25))]
        one = lambda k: abs(fourier_sum(lambda x: mp.sqrt(normal(x, packet)), k, 20 * mp.sqrt(packet))) ** 2
        return [lambda a, b: one(a) * one(b)]
    G = lambda a, b: mp.sqrt(normal(a, s * s) * normal(b, s * s)) * mp.exp(-((a - b) / d) ** 2 / 4)   # ⟨E*(a)E(b)⟩
    if plane == "momentum":
        near = G
        def G(p, q):
            h, n = s / 12, 150
            first = [mp.expj(p * j * h) for j in range(-n, n + 1)]
            second = [mp.expj(-q * j * h) for j in range(-n, n + 1)]
            return h * h / (2 * pi) * mp.fsum(near(i * h, j * h) * first[i + n] * second[j + n]
                                              for i in range(-n, n + 1) for j in range(max(-n, i - 90), min(n, i + 90) + 1))
    return [lambda a, b: mp.re(G(a, a)) * mp.re(G(b, b)), lambda a, b: abs(G(a, b)) ** 2]


mp.mp.dps = 25
for kind, delta, spread in [("entangled", 0.3, 1.1), ("classical", 0.6, 0.9), ("thermal", 0.8, 1.0)]:
    for plane, first, second in [("position", (0.4, -0.7), (0.55, -0.3)), ("momentum", (0.4, -0.7), (0.1, 0.9))]:
        parts = ghost_axis(kind, plane, delta, spread)
        along = [[f(mp.mpf(p), mp.mpf(q)) for f in parts] for p, q in zip(first, second)]
        bunched = 0
        if kind == "thermal":        # what the bunched part adds up to, by its sum over both places; the same in either plane
            G2 = ghost_axis(kind, "position", delta, spread)[1]
            bunched = mp.fsum(G2(i * mp.mpf("0.1"), j * mp.mpf("0.1")) for i in range(-70, 71) for j in range(-70, 71)) / 100
        value = mp.fsum(x * y for x, y in zip(*along)) / (1 + bunched**2)
        add("ghost.joint", {"kind": kind, "delta": delta, "spread": spread, "plane": plane, "first": first, "second": second}, value, 1e-11, 1e-14)
        if plane == "position" and kind != "classical":
            rects = [[-0.7, -0.2, -1.0, 0.8], [0.3, 0.9, -1.0, 0.1]]
            image = lambda q: [[mp.quad(lambda a: f(a, mp.mpf(q)), mp.linspace(lo, hi, 5)) for f in parts] for lo, hi in ((-0.7, -0.2), (-1.0, 0.8), (0.3, 0.9), (-1.0, 0.1))]
            xs, ys = image(0.45), image(-0.35)
            value = mp.fsum(xs[2 * r][i] * ys[2 * r + 1][i] for r in (0, 1) for i in range(len(parts))) / (1 + bunched**2)
            add("ghost.image", {"kind": kind, "delta": delta, "spread": spread, "plane": plane, "rects": rects, "x": 0.45, "y": -0.35}, value, 1e-11, 1e-14)
mp.mp.dps = 40

# --- paths: the propagator from its momentum integral, openings by quadrature over the kink, random paths mode by mode ----------------------
def free_kernel(t, m, hb, a, b):
    """(1/2π) ∫ e^{ik(b−a) − iħk²t/2m} dk along k = e^{−iπ/4}s, where the integrand is a Gaussian."""
    t, m, hb, d = mp.mpf(t), mp.mpf(m), mp.mpf(hb), mp.mpf(b) - mp.mpf(a)
    turn = mp.expj(-pi / 4)
    w = 14 * mp.sqrt(m / (hb * t)) + abs(d) * m / (hb * t)
    return turn / (2 * pi) * mp.quad(lambda s: mp.exp(1j * turn * s * d - hb * t * s * s / (2 * m)), mp.linspace(-w, w, 9))


for t, m, hb, a, b in [(1.0, 1.0, 1.0, 0.0, 0.0), (0.7, 1.3, 0.8, -0.4, 1.1)]:
    v = free_kernel(t, m, hb, a, b)
    for part, f in (("re", mp.re), ("im", mp.im)):
        add(f"paths.kernel_{part}", {"t": t, "m": m, "hbar": hb, "a": a, "b": b}, f(v), 1e-12, 1e-15)
for t1, t2, m, hb, a, b, y0, y1 in [(1.0, 1.0, 1.0, 1.0, 0.0, 0.5, -0.4, 1.0), (0.7, 1.3, 1.1, 0.3, 0.2, 1.1, 0.9, 3.5), (0.5, 2.0, 1.0, 0.1, -1.0, 1.0, -4.0, -1.5)]:
    arrow = lambda y: mp.mpf(m) / (2 * pi * mp.mpf(hb) * mp.sqrt(mp.mpf(t1) * t2)) * mp.expj(
        mp.mpf(m) / (2 * mp.mpf(hb)) * ((y - a) ** 2 / mp.mpf(t1) + (mp.mpf(b) - y) ** 2 / mp.mpf(t2)) - pi / 2)
    v = mp.quad(arrow, mp.linspace(y0, y1, 41))
    p = {"t1": t1, "t2": t2, "m": m, "hbar": hb, "a": a, "b": b, "y0": y0, "y1": y1}
    add("paths.opening_re", p, mp.re(v), 1e-11, 1e-14)
    add("paths.opening_im", p, mp.im(v), 1e-11, 1e-14)
for kinks, spread in [(1, 0.5), (4, 0.8), (7, 3.0)]:
    # Each of the path's independent wiggles is normal, and its share of (S − S_straight)/ħ is spread/2 times its square.
    one = mp.quad(lambda u: mp.exp(-u * u / 2) * mp.expj(mp.mpf(spread) * u * u / 2), mp.linspace(-14, 14, 57)) / mp.sqrt(2 * pi)
    add("paths.mean_arrow_re", {"kinks": kinks, "spread": spread}, mp.re(one**kinks), 1e-12, 1e-15)
    add("paths.mean_arrow_im", {"kinks": kinks, "spread": spread}, mp.im(one**kinks), 1e-12, 1e-15)

# --- two particles at a beam splitter: the two-particle amplitude summed over both frequencies ------------------------------------------------
def spectrum_sum(f, sigma):
    """Trapezoid rule over a plane of two frequencies, exact to rounding for these Gaussians."""
    h_ = mp.mpf(sigma) / 4
    return h_ * h_ * mp.fsum(f(i * h_, j * h_) for i in range(-60, 61) for j in range(-60, 61))


mp.mp.dps = 22
for sigma, detuning, delay, angle, R, sign in [(1.0, 0.0, 0.0, 0.0, 0.5, 1), (1.3, 0.8, 0.6, 0.5, 0.35, 1), (0.7, 0.4, -0.9, 0.0, 0.5, -1)]:
    s, D, tau, R_, T_ = mp.mpf(sigma), mp.mpf(detuning), mp.mpf(delay), mp.mpf(R), 1 - mp.mpf(R)
    lobe = lambda w, at: mp.exp(-((w - at) ** 2) / (4 * s * s)) / (2 * pi * s * s) ** mp.mpf(0.25)
    one, two = (lambda w: lobe(w, D / 2)), (lambda w: lobe(w, -D / 2) * mp.expj(w * tau))
    same, cross = mp.cos(mp.mpf(angle)), mp.sin(mp.mpf(angle))        # the second one's polarisation along the first's, and across
    # Out of different ports: both went straight on (T), or both were reflected (i² R = −R), summed before squaring where they match.
    both = lambda u, v: abs(same * (T_ * one(u) * two(v) - sign * R_ * one(v) * two(u))) ** 2 + (cross * T_ * abs(one(u) * two(v))) ** 2 + (cross * R_ * abs(one(v) * two(u))) ** 2
    p = {"sigma": sigma, "detuning": detuning, "delay": delay, "angle": angle, "reflectivity": R, "statistics": "bosons" if sign > 0 else "fermions"}
    add("hom.coincidence", p, spectrum_sum(both, sigma), 1e-12, 1e-15)
for sigma, detuning, delay, purity in [(1.0, 0.0, 0.7, 0.6), (0.8, 0.5, 0.0, 0.3), (1.2, 0.9, -0.8, 0.85)]:
    s, D, tau, P = mp.mpf(sigma), mp.mpf(detuning), mp.mpf(delay), mp.mpf(purity)
    # A mixed photon with the same spectrum: coherence between frequencies cut by a Gaussian, so that Tr ρ² = P.
    cut = (1 / P**2 - 1) / (8 * s * s)
    rho = lambda u, v, at: mp.exp(-((u - at) ** 2 + (v - at) ** 2) / (4 * s * s) - cut * (u - v) ** 2) / mp.sqrt(2 * pi * s * s)
    v = mp.re(spectrum_sum(lambda u, v: rho(u, v, D / 2) * rho(v, u, -D / 2) * mp.expj((u - v) * tau), sigma))
    add("hom.overlap", {"sigma": sigma, "detuning": detuning, "delay": delay, "purity": purity}, v, 1e-12, 1e-15)
for overlap, R in [(1.0, 0.5), (0.4, 0.3)]:
    # Two pulses of one mean energy and a random phase between them: the product of the two outputs' energies, averaged over the phase.
    r, t = mp.mpf(R), 1 - mp.mpf(R)
    swing = lambda f: 2 * mp.sqrt(r * t * mp.mpf(overlap)) * mp.cos(f)
    add("hom.classical", {"overlap": overlap, "reflectivity": R}, mp.quad(lambda f: (1 + swing(f)) * (1 - swing(f)), [0, pi, 2 * pi]) / (2 * pi), 1e-12)
mp.mp.dps = 40

# --- quantum reference frames: every basis state |x_a, x_b⟩ relabelled by hand, then a partial trace ------------------------------------------
for re, im in [([[1, 0, 2, 0], [0, 1, 0, 0], [3, 0, 0, 1], [0, 0, 1, 2]], [[0, 1, 0, 0], [2, 0, 0, 1], [0, 0, 1, 0], [1, 0, 0, 0]]),
               ([[0, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0], [0, 0, 1, 0]], [[0] * 4] * 4)]:
    n = 4
    wrap = lambda x: (x + n // 2) % n - n // 2                        # positions −2, −1, 0, 1 on a ring
    seen = {}
    for i in range(n):
        for j in range(n):
            a, b = i - n // 2, j - n // 2
            seen[wrap(b - a), wrap(-a)] = mp.mpc(re[i][j], im[i][j])
    places = range(-(n // 2), n // 2)
    total = mp.fsum(abs(v) ** 2 for v in seen.values())
    reduced = [[mp.fsum(seen[p, c] * mp.conj(seen[q, c]) for c in places) / total for q in places] for p in places]
    add("frames.purity", {"re": re, "im": im}, mp.fsum(abs(v) ** 2 for row in reduced for v in row), 1e-13)
    for b, c in [(-1, 1), (0, -1), (1, 0), (1, 1)]:
        add("frames.change", {"re": re, "im": im, "at": [b + n // 2, c + n // 2]}, mp.re(seen[b, c]), 0, 0)

# --- lattice bands: the wave equation carried across one period by its power series, and Bloch's condition 2 cos kd = trace -----------------
def lattice_trace(depth, d, m, hb, steps=8, order=34):
    """A function of the energy: the trace of the matrix that carries (ψ, ψ′) from −d/2 to d/2 in V = depth·sin²(πx/d)."""
    size, G, scale = d / steps, 2 * pi / d, 2 * m / hb**2
    # ψ″ = (2m/ħ²)(V − E)ψ, with V(x + u) = depth/2 − (depth/2) cos(G(x + u)) expanded in u about the start of each step.
    waves = [[-scale * depth / 2 * G**n * mp.cos(G * (-d / 2 + s * size) + n * pi / 2) / mp.factorial(n) for n in range(order)] for s in range(steps)]

    def trace(E):
        total = mp.eye(2)
        for wave in waves:
            pull = [wave[0] + scale * (depth / 2 - E), *wave[1:]]
            across = mp.matrix(2, 2)
            for i in (0, 1):
                c = [mp.mpf(1 - i), mp.mpf(i)]
                for n in range(order):
                    c.append(mp.fsum(pull[j] * c[n - j] for j in range(n + 1)) / ((n + 1) * (n + 2)))
                across[0, i], across[1, i] = mp.polyval(c[::-1], size), mp.polyval([n * v for n, v in enumerate(c)][:0:-1], size)
            total = across * total
        return total[0, 0] + total[1, 1]
    return trace


mp.mp.dps = 24
for depth, d, m, hb, k, bands in [(4.934802200544679, 1.0, 1.0, 1.0, 0.0, 1), (14.804406601634037, 1.0, 1.0, 1.0, 1.1, 3), (8.0, 1.4, 0.7, 1.2, -0.9, 3)]:
    trace, want = lattice_trace(*(mp.mpf(v) for v in (depth, d, m, hb))), 2 * mp.cos(mp.mpf(k) * mp.mpf(d))
    # The trace runs one way from ±2 to ∓2 across each band, so the crossings come in order, one to a band.
    step, lo, was = (pi * mp.mpf(hb) / mp.mpf(d)) ** 2 / (2 * mp.mpf(m)) / 5, mp.mpf("0.01"), None
    band = 0
    while band < bands:
        now = trace(lo) - want
        if was is not None and was * now < 0:
            E = mp.findroot(lambda E: trace(E) - want, (lo - step, lo), solver="anderson")
            add("lattice.energy", {"depth": depth, "d": d, "m": m, "hbar": hb, "k": k, "band": band}, E, 1e-11)
            if hb != 1:
                # dE/dk from the same condition, both sides of which are differentiated.
                add("lattice.velocity", {"depth": depth, "d": d, "m": m, "hbar": hb, "k": k, "band": band},
                    -2 * mp.mpf(d) * mp.sin(mp.mpf(k) * mp.mpf(d)) / mp.diff(trace, E) / mp.mpf(hb), 1e-10)
            band += 1
        was, lo = now, lo + step
# What a force makes of the last of them. At k = 0 the trace is 2 and at the edge of the zone −2, first reached at the top of the lowest band.
edges = []
for want in (2, -2, -2):
    was, lo = None, edges[-1] + mp.mpf("1e-9") if edges else mp.mpf("0.01")
    while was is None or was * now > 0:
        was, lo, now = trace(lo) - want, lo + step / 3, trace(lo + step / 3) - want
    edges.append(mp.findroot(lambda E: trace(E) - want, (lo - step / 3, lo), solver="anderson"))
bottom, top, above = edges
m, d, hb = mp.mpf(m), mp.mpf(d), mp.mpf(hb)
p, force = {"depth": 8.0, "d": 1.4, "m": 0.7, "hbar": 1.2}, 0.6
add("lattice.width", p, top - bottom, 1e-10)
add("lattice.gap", p, above - top, 1e-10)
# k grows by force/ħ in each unit of time, and goes from one edge of the zone to the other.
add("lattice.bloch_period", {**p, "force": force}, 2 * pi / d * hb / force, 1e-12)
add("lattice.swing", {**p, "force": force}, (top - bottom) / force, 1e-10)
# Landau–Zener: e^{−π gap²/(2ħ·rate)}, where the two free parabolas part at the rate 2·(ħ·π/d)/m · force.
add("lattice.zener", {**p, "force": force}, mp.exp(-pi * (above - top) ** 2 / (2 * hb * (2 * hb * pi / (d * m) * force))), 1e-10)
mp.mp.dps = 40

# --- the Zeno effect: the state itself, projected at every look -----------------------------------------------------------------------------------
for n, angle in [(1, 1.0), (4, 3.141592653589793), (9, 2.5)]:
    turn = mp.expm(-1j * mp.mpf(angle) / n * mp.matrix([[0, 1], [1, 0]]) / 2)
    kept, rho = mp.matrix([1, 0]), mp.matrix([[1, 0], [0, 0]])
    for _ in range(n):
        kept = turn * kept
        kept[1] = 0
        rho = turn * rho * turn.H
        rho[0, 1] = rho[1, 0] = 0
    add("zeno.driven", {"n": n, "angle": angle}, abs(kept[0]) ** 2, 1e-12, 1e-15)
    add("zeno.population", {"n": n, "angle": angle}, mp.re(rho[0, 0]), 1e-12, 1e-15)
for rate, width, detuning, t, n in [(1.0, 5.0, 0.0, 0.8, 1), (1.0, 0.4, 0.0, 6.0, 3), (1.0, 1.0, 6.0, 2.0, 5), (0.5, 1.0, 0.0, 3.0, 1),
                                    # Decays so slow that their rate is lost beside the width.
                                    (1e-12, 1.0, 0.0, 1e12, 1), (1e-9, 1.0, 1e3, 2e15, 1),
                                    # Looks so close together that the decay has hardly begun.
                                    (1.0, 5.0, 0.0, 1e-3, 1), (2.0, 3.0, 1.5, 0.5, 400)]:
    g = mp.sqrt(mp.mpf(rate) * width / 2)
    M = mp.matrix([[0, -1j * g], [-1j * g, -mp.mpc(width, -detuning)]])     # the level, and the damped mode that stands for a Lorentz-shaped band
    step = mp.expm(M * mp.mpf(t) / n)
    add("zeno.watched", {"rate": rate, "width": width, "detuning": detuning, "t": t, "n": n}, abs(step[0, 0]) ** (2 * n), 1e-13 if t < 0.6 else 1e-10, 1e-14)
    if t == 2.0:
        add("zeno.amplitude_re", {"rate": rate, "width": width, "detuning": detuning, "t": t / n}, mp.re(step[0, 0]), 1e-11, 1e-14)
        add("zeno.amplitude_im", {"rate": rate, "width": width, "detuning": detuning, "t": t / n}, mp.im(step[0, 0]), 1e-11, 1e-14)

# --- Grover: the oracle and the reflection as matrices on every place, both cut short by a fraction of a step ------------------------------------
for items, places, steps in [(8, [5], 2), (16, [3], 3), (16, [0, 7, 9], 1), (8, [2], 1.3), (6, [1, 4], 2.85), (4, [2], 1)]:
    even = mp.matrix([1 / mp.sqrt(items)] * items)
    away = mp.eye(items) - even * even.T
    psi = even
    for k in range(int(mp.ceil(steps))):
        part = min(mp.mpf(steps) - k, 1)
        turn = 2 * pi * min(part, mp.mpf(1) / 2)
        for i in places:
            psi[i] *= mp.expj(turn)
        if part > mp.mpf(1) / 2:
            psi = mp.expm(-2j * pi * (part - mp.mpf(1) / 2) * away) * psi
    p = {"items": items, "marked": len(places), "steps": steps}
    other = next(i for i in range(items) if i not in places)
    add("grover.success", p, mp.fsum(abs(psi[i]) ** 2 for i in places), 1e-12, 1e-14)
    for name, v in (("marked", psi[places[0]]), ("rest", psi[other])):
        add(f"grover.{name}_re", p, mp.re(v), 1e-12, 1e-14)
        add(f"grover.{name}_im", p, mp.im(v), 1e-12, 1e-14)
for items, marked, looks in [(10, 1, 4), (12, 3, 5), (6, 4, 3)]:
    drawn = list(itertools.combinations(range(items), looks))
    add("grover.classical", {"items": items, "marked": marked, "looks": looks}, mp.mpf(sum(min(d) < marked for d in drawn)) / len(drawn), 1e-12)


# --- Shor: the Fourier transform by its own gates, and the period by trying every denominator ----------------------------------------------------
mp.mp.dps = 20


def transform(psi, t):
    """Hadamards and controlled phases, the highest qubit first, and the order of the qubits turned round at the end."""
    psi = list(psi)
    for q in reversed(range(t)):
        bit = 1 << q
        for i in range(1 << t):
            if not i & bit:
                a, b = psi[i], psi[i | bit]
                psi[i], psi[i | bit] = (a + b) / mp.sqrt(2), (a - b) / mp.sqrt(2)
        for low in range(q):
            turn = mp.expj(pi / (1 << (q - low)))
            for i in range(1 << t):
                if i & bit and i & (1 << low):
                    psi[i] *= turn
    return [psi[int(format(c, f"0{t}b")[::-1], 2)] for c in range(1 << t)]


for a, N, t, readings in [(7, 15, 8, (0, 64, 3)), (2, 21, 9, (85, 427, 84, 300)), (4, 21, 5, (11, 21, 1))]:
    size, beside = 1 << t, {}
    for x in range(size):
        beside.setdefault(a**x % N, []).append(x)
    chances, seen = [mp.mpf(0)] * size, {}
    for i, (value, xs) in enumerate(beside.items()):
        for n in (len(xs), 3) if i in (1, 2) else (len(xs),):
            seen[value, n] = transform([1 / mp.sqrt(n) if x in xs[:n] else mp.mpf(0) for x in range(size)], t)
        for c, v in enumerate(seen[value, len(xs)]):
            chances[c] += mp.mpf(len(xs)) / size * abs(v) ** 2
    r = len(beside)
    for c in readings:
        add("shor.probability", {"period": r, "qubits": t, "reading": c}, chances[c], 1e-11, 1e-15)
        for value, xs in list(beside.items())[1:3]:
            for n in (len(xs), 3):
                p = {"period": r, "qubits": t, "reading": c, "offset": xs[0], "teeth": n}
                add("shor.amplitude_re", p, mp.re(seen[value, n][c]), 1e-11, 1e-14)
                add("shor.amplitude_im", p, mp.im(seen[value, n][c]), 1e-11, 1e-14)
    good = mp.mpf(0)
    for c in range(size):
        # Denominators of convergents are those that come nearer to a whole number of turns than every smaller one does.
        nearest, found = size, 0
        for q in range(1, N):
            off = min(q * c % size, -q * c % size)
            if off < nearest:
                nearest = off
                if a**q % N == 1:
                    found = q
                    break
        if found and any((a ** (found // 2) + s) % f == 0 and N % f == 0 for s in (1, -1) for f in range(2, N) if (a ** (found // 2) + s) % N) and found % 2 == 0:
            good += chances[c]
    add("shor.chance", {"base": a, "modulus": N, "qubits": t}, good, 1e-11, 1e-15)

# --- the trapped-ion gate: each J pushes the mode, whose number states are followed one by one ------------------------------------------------------
mp.mp.dps = 25
LEVELS = 34
for g, delta, nbar, t in [(0.5, 1.0, 0.0, 6.283185307179586), (0.5, 1.0, 0.0, 2.2), (0.4, 1.3, 0.35, 3.1), (0.3, -0.7, 0.2, 5.0)]:
    ladder = mp.zeros(LEVELS)
    for n in range(1, LEVELS):
        ladder[n - 1, n] = mp.sqrt(n)
    number = mp.diag(range(LEVELS))
    # In the frame that turns with δ the push stands still: U = e^{iδnt} e^{−it(g·m·(a + a†) + δn)}.
    back = mp.diag([mp.expj(mp.mpf(delta) * n * t) for n in range(LEVELS)])
    U = {m: back * mp.expm(-1j * mp.mpf(t) * (m * mp.mpf(g) * (ladder + ladder.T) + mp.mpf(delta) * number)) for m in (1, 0, -1)}
    weight = [(mp.mpf(nbar) / (nbar + 1)) ** n / (nbar + 1) for n in range(12)]
    # The two ions along x: ++, +−, −+, −−, all with amplitude ½ at the start.
    J = (1, 0, 0, -1)
    rho = [[mp.fsum(w * U[a][k, n] * mp.conj(U[b][k, n]) for n, w in enumerate(weight) for k in range(LEVELS)) / 4 for b in J] for a in J]
    ket = {"both0": [1, 1, 1, 1], "both1": [1, -1, -1, 1], "odd": [1, -1, 1, -1]}
    chance = {name: mp.re(mp.fsum(v[i] * v[j] * rho[i][j] for i in range(4) for j in range(4))) / 4 for name, v in ket.items()}
    chance["odd"] *= 2                                  # 01 and 10 are as likely as each other
    goal = [(x + mp.sign(delta) * 1j * y) / (2 * mp.sqrt(2)) for x, y in zip(ket["both0"], ket["both1"])]
    p = {"coupling": g, "detuning": delta, "nbar": nbar, "t": t}
    for name, v in chance.items():
        add(f"ions.{name}", p, v, 1e-6, 1e-7)
    add("ions.fidelity", p, mp.re(mp.fsum(mp.conj(goal[i]) * goal[j] * rho[i][j] for i in range(4) for j in range(4))), 1e-6, 1e-7)
    if t in (2.2, 5.0):
        # Where the push takes a mode that starts empty, and the phase of what is left in its lowest state.
        p = {"coupling": g, "detuning": delta, "t": t}
        moved = [U[1][n, 0] for n in range(LEVELS)]
        place = mp.fsum(mp.conj(moved[n - 1]) * mp.sqrt(n) * moved[n] for n in range(1, LEVELS))
        add("ions.displacement_re", p, mp.re(place), 1e-10, 1e-12)
        add("ions.displacement_im", p, mp.im(place), 1e-10, 1e-12)
        add("ions.phase", p, mp.arg(moved[0]), 1e-10)
mp.mp.dps = 40

# --- atoms together or apart: the correlation as a Fourier integral over the source, smeared by a second integral ---------------------------------
for statistics, size, t, m, hb, distance, blur, axes in [("bosons", 1.0, 1.0, 1.0, 1.0, 0.6, 0.0, 1), ("fermions", 0.7, 2.0, 1.3, 0.9, 1.1, 0.0, 2),
                                                         ("bosons", 0.7, 2.0, 1.3, 0.9, 1.1, 0.4, 1), ("fermions", 1.2, 3.0, 0.8, 1.0, 0.5, 0.8, 2)]:
    s, d, b = mp.mpf(size), mp.mpf(distance), mp.mpf(blur)
    k = mp.mpf(m) / (mp.mpf(hb) * t)
    wave = lambda x: 2 * mp.quad(lambda r: mp.exp(-r * r / (2 * s * s)) * mp.cos(k * x * r), mp.linspace(0, 12 * s, 7)) / (s * mp.sqrt(2 * pi))
    # Each of the two positions is off by a normal error, so their distance is off by one √2 as wide.
    smeared = (lambda x: mp.quad(lambda u: mp.exp(-u * u / (4 * b * b)) * wave(x + u) ** 2, mp.linspace(-14 * b, 14 * b, 9)) / (2 * b * mp.sqrt(pi))) if blur else (lambda x: wave(x) ** 2)
    mp.mp.dps = 20
    extra = smeared(d) * (smeared(mp.mpf(0)) if axes == 2 else 1)
    mp.mp.dps = 40
    add("hbt.g2", {"statistics": statistics, "size": size, "t": t, "m": m, "hbar": hb, "distance": distance, "blur": blur, "axes": axes},
        1 + (1 if statistics == "bosons" else -1) * extra, 1e-12)

# How full the lowest state of a wide even gas is: the density times the correlation between two places, summed over all distances.
for density, size, t, m, hb, axes in [(0.3, 0.7, 2.0, 1.3, 0.9, 1), (0.001, 1.2, 3.0, 0.8, 1.1, 3)]:
    s, k = mp.mpf(size), mp.mpf(m) / (mp.mpf(hb) * t)
    # The coherence of two places x apart, which is the Fourier transform of the source.
    wave = lambda x: mp.quad(lambda r: 2 * mp.exp(-r * r / (2 * s * s)) * mp.cos(k * x * r), mp.linspace(0, 12 * s, 7)) / (s * mp.sqrt(2 * pi))
    mp.mp.dps = 20
    around = 2 * mp.quad(wave, mp.linspace(0, 12 / (k * s), 7))
    mp.mp.dps = 40
    add("hbt.filling", {"density": density, "size": size, "t": t, "m": m, "hbar": hb, "axes": axes}, mp.mpf(density) * around**axes, 1e-12)

# --- spins: matrices of the angular momentum, their exponentials, and Clebsch–Gordan coefficients from Racah's sum ---------------------------------
def spin_matrices(n):
    j = mp.mpf(n) / 2
    up = mp.zeros(n + 1)
    for i in range(n):
        m = j - 1 - i
        up[i, i + 1] = mp.sqrt(j * (j + 1) - m * (m + 1))
    return (up + up.T) / 2, (up - up.T) / mp.mpc(0, 2), mp.diag([j - i for i in range(n + 1)])


for n, angle, cells in [(1, 0.7, [(0, 1), (1, 0)]), (2, 2.1, [(0, 0), (0, 1), (2, 0)]), (7, -1.3, [(1, 5), (6, 2)]), (24, 1.9, [(3, 17), (12, 12)])]:
    d = mp.expm(-1j * mp.mpf(angle) * spin_matrices(n)[1])
    for at in cells:
        add("spin.rotation", {"j": n / 2, "angle": angle, "at": list(at)}, mp.re(d[at]), 1e-11, 1e-14)


def clebsch(j, m, k):
    """⟨j m; k 0 | j m⟩ for j and m that may be half-integers."""
    f = mp.factorial
    front = mp.sqrt((2 * j + 1) * f(k) * f(k) * f(2 * j - k) / f(2 * j + k + 1)) * f(j + m) * f(j - m) * f(k)
    total = mp.mpf(0)
    for s in range(0, int(2 * j) + k + 1):
        parts = [mp.mpf(s), k - mp.mpf(s), j - m - s, k - mp.mpf(s), j + m - k + s, mp.mpf(s)]
        if min(parts) < 0:
            continue
        total += (-1) ** s / mp.fprod(f(p) for p in parts)
    return front * total


for n in (1, 6, 15):
    j = mp.mpf(n) / 2
    for i in (0, 1, n // 2):
        value = sum(mp.mpf(2 * k + 1) / (n + 1) * clebsch(j, j - i, k) for k in range(n + 1))
        add("spin.kernel", {"j": n / 2, "at": i}, value, 1e-11, 1e-13)
for n, angle in [(2, 0.4), (2, 1.5707963167948966), (3, 1.5707), (9, 0.25), (30, 0.11), (30, 0.9)]:
    x, y, z = spin_matrices(n)
    j = mp.mpf(n) / 2
    state = mp.expm(-1j * (pi / 2) * y) * mp.matrix([1] + [0] * n)          # every spin along x
    state = mp.matrix([mp.exp(-1j * mp.mpf(angle) * (j - i) ** 2) * state[i] for i in range(n + 1)])
    mean = lambda op: mp.re((state.H * op * state)[0])
    vyy, vzz, vyz = mean(y * y), mean(z * z), mean((y * z + z * y) / 2)
    half = mp.sqrt((vyy - vzz) ** 2 / 4 + vyz**2)
    least = ((vyy + vzz) / 2 - half) * 4 / n
    p = {"n": n, "angle": angle}
    add("spin.twist.mean", p, mean(x) / j, 1e-11, 1e-14)
    add("spin.twist.least", p, least, 1e-11, 1e-13)
    add("spin.twist.most", p, ((vyy + vzz) / 2 + half) * 4 / n, 1e-11)
    add("spin.twist.tilt", p, mp.atan2(2 * vyz, vyy - vzz) / 2, 1e-11, 1e-14)
    add("spin.twist.wineland", p, least / (mean(x) / j) ** 2, 1e-11, 1e-13)
# The other pictures on the sphere: each multipole over the power s of what a sharp arrow has of it.
for n, s in [(1, 0.5), (6, 1.0), (7, -1.0), (7, 0.35), (24, 0.8), (24, -0.6)]:
    j = mp.mpf(n) / 2
    for i in (0, 2, n // 2, n) if n > 1 else (0, 1):
        value = sum(mp.mpf(2 * k + 1) / (n + 1) * clebsch(j, j - i, k) * clebsch(j, j, k) ** -mp.mpf(s) for k in range(n + 1))
        add("spin.kernel", {"j": n / 2, "at": i, "s": s}, value, 1e-11, 1e-13)
# Any field and any twist, on spins that all point along x, by the exponential of the whole matrix.
for n, t, field, twist in [
    (1, 0.9, [0.3, -1.1, 0.7], [[0.2, 0.1, 0.4], [0.1, -0.5, 0.3], [0.4, 0.3, 0.8]]),
    (8, 0.35, [0.0, 0.0, 0.0], [[0.0, 0.0, 0.0], [0.0, 0.0, 1.0], [0.0, 1.0, 0.0]]),
    (9, 0.6, [4.5, 0.0, 0.0], [[0.0, 0.0, 0.0], [0.0, 0.0, 0.0], [0.0, 0.0, 1.0]]),
    (12, -0.4, [0.5, 1.5, -0.8], [[0.3, -0.2, 0.1], [-0.2, 0.7, 0.25], [0.1, 0.25, -0.6]]),
]:
    ops = spin_matrices(n)
    j = mp.mpf(n) / 2
    energy = mp.zeros(n + 1)
    for a in range(3):
        energy += mp.mpf(field[a]) * ops[a]
        for b in range(3):
            energy += mp.mpf(twist[a][b]) * ops[a] * ops[b]
    state = mp.expm(-1j * mp.mpf(t) * energy) * mp.expm(-1j * (pi / 2) * ops[1]) * mp.matrix([1] + [0] * n)
    p = {"n": n, "t": t, "field": field, "twist": twist}
    for at in (0, n // 2, n):
        add("spin.evolve_re", {**p, "at": at}, mp.re(state[at]), 1e-10, 1e-13)
        add("spin.evolve_im", {**p, "at": at}, mp.im(state[at]), 1e-10, 1e-13)
    mean = lambda op: mp.re((state.H * op * state)[0])
    arrow = mp.matrix([mean(op) for op in ops])
    spread = mp.matrix(3, 3)
    for a in range(3):
        for b in range(3):
            spread[a, b] = (mean((ops[a] * ops[b] + ops[b] * ops[a]) / 2) - arrow[a] * arrow[b]) * 4 / n
    add("spin.moments.arrow", {**p, "at": [1]}, arrow[1] / j, 1e-10, 1e-13)
    for at in ([0, 0], [1, 2]):
        add("spin.moments.spread", {**p, "at": at}, spread[at[0], at[1]], 1e-10, 1e-12)
    # The variance along every direction across the arrow, and the least and the most of them by looking for where it stands still.
    size = mp.norm(arrow)
    u = arrow / size
    across = mp.matrix([-u[1], u[0], 0]) / mp.sqrt(u[0] ** 2 + u[1] ** 2)
    other = mp.matrix([u[1] * across[2] - u[2] * across[1], u[2] * across[0] - u[0] * across[2], u[0] * across[1] - u[1] * across[0]])
    def along(angle):
        v = mp.cos(angle) * across + mp.sin(angle) * other
        return (v.T * spread * v)[0]
    if n > 1:
        start = max((k * pi / 60 for k in range(-29, 31)), key=along)
        tilt = mp.findroot(lambda angle: along(angle + pi / 4) - along(angle - pi / 4), start)
        for name, value in (("least", along(tilt + pi / 2)), ("most", along(tilt)), ("tilt", tilt), ("wineland", along(tilt + pi / 2) / (size / j) ** 2)):
            add(f"spin.squeezing.{name}", p, value, 1e-9, 1e-11)
    add("spin.squeezing.mean", p, size / j, 1e-10)
    add("spin.squeezing.fisher", p, max(mp.eigsy(spread, eigvals_only=True)), 1e-9)

# --- a condensate: polylogarithms, the cloud summed along the line of sight, and the growth of the core by a Taylor series solver ------------------
for order in (2, 3, 4):
    for zz in (0.0, 0.03, 0.4999, 0.5, 0.9, 0.99999, 1.0):
        add("condensate.polylog", {"order": order, "z": zz}, mp.re(mp.polylog(order, mp.mpf(zz))) if zz else 0, 1e-13)
gas = {"atoms": 5000.0, "axial": 0.4, "radial": 1.1, "a": 0.004, "m": 0.9, "hbar": 1.2}
A, wa, wr, sa, gm, gh = (mp.mpf(gas[key]) for key in ("atoms", "axial", "radial", "a", "m", "hbar"))
wm = mp.cbrt(wa * wr * wr)
ktc = gh * wm * mp.cbrt(A / mp.zeta(3))
coupling = 4 * pi * gh**2 * sa / gm
for t in (0.3, 0.8, 0.97):
    # μ is what holds the core's atoms in the trap: ∫ (μ − V)/g over where that is positive, 8π/15 · (2/m)^{3/2} μ^{5/2}/(ω̄³ g).
    size = lambda share: (share * A * 15 * wm**3 * coupling / (8 * pi) * (gm / 2) ** mp.mpf(1.5)) ** mp.mpf(0.4)
    left = lambda f: 1 - mp.mpf(t) ** 3 * (1 + mp.zeta(2) / mp.zeta(3) * size(f) / (t * ktc)) - f
    f = mp.findroot(left, (mp.mpf(10) ** -12, 1 - mp.mpf(t) ** 3), solver="anderson")
    add("condensate.fraction", {**gas, "t": t}, f, 1e-11)
    if t == 0.3:
        mu = size(f)
        x0, y0 = mp.mpf("0.7"), mp.mpf("-0.4")
        room = mu - gm * (wa**2 * x0**2 + wr**2 * y0**2) / 2
        edge = mp.sqrt(2 * room / gm) / wr
        add("condensate.core", {**gas, "t": t, "x": 0.7, "y": -0.4}, mp.quad(lambda s: (room - gm * wr**2 * s * s / 2) / coupling, [-edge, 0, edge]), 1e-10)
for t in (0.8, 1.4):
    T = t * ktc
    wave = mp.sqrt(2 * pi * gh**2 / (gm * T))
    z = mp.mpf(1) if t < 1 else mp.findroot(lambda q: mp.polylog(3, q) - mp.zeta(3) / mp.mpf(t) ** 3, 0.4)
    here = lambda s: mp.re(mp.polylog(mp.mpf(3) / 2, z * mp.exp(-gm * (wa**2 * mp.mpf("0.49") + wr**2 * (mp.mpf("0.16") + s * s)) / (2 * T)))) / wave**3
    reach = 14 * mp.sqrt(T / gm) / wr
    mp.mp.dps = 18
    add("condensate.thermal", {**gas, "a": 0.0, "t": t, "x": 0.7, "y": -0.4}, 2 * mp.quad(here, mp.linspace(0, reach, 6)), 1e-10)
    mp.mp.dps = 40
for axial, radial, flight in [(0.3, 1.0, 5.0), (1.0, 0.4, 12.0), (0.05, 1.0, 2.0)]:
    mp.mp.dps = 18
    solve = mp.odefun(lambda s, v: [v[1], mp.mpf(axial) ** 2 / (v[0] ** 2 * v[2] ** 2), v[3], mp.mpf(radial) ** 2 / (v[0] * v[2] ** 3)], 0, [1, 0, 1, 0])
    end = solve(flight)
    mp.mp.dps = 40
    for i, name in ((0, "axial"), (2, "radial")):
        add("condensate.scales", {**gas, "axial": axial, "radial": radial, "flight": flight, "along": name}, end[i], 1e-7)

# --- a Fermi gas: integrals over its occupied levels, whose number below E in a trap is (E/ħω̄)³/6, and over its density along the line of sight ----------
mp.mp.dps = 25
def filled(order, u):
    """∫ x^{s−1}/(e^{x−u} + 1) dx / (s − 1)!, by quadrature with a break where the occupation falls."""
    u, top = mp.mpf(u), max(mp.mpf(u), 0)
    return mp.quad(lambda x: x ** (order - 1) / (mp.exp(x - u) + 1), sorted({mp.mpf(0), top / 2, top, top + 2, top + 8, top + 20, top + 70})) / mp.gamma(order)


for order in (2, 3, 4):
    for u in (-30.0, -2.0, -0.6931, 0.0, 0.3, 0.7, 5.0, 40.0):
        add("fermi.integral", {"order": order, "u": u}, filled(order, u), 1e-13)
sea = {"atoms": 5000.0, "axial": 0.4, "radial": 1.1, "m": 0.9, "hbar": 1.2}
A, wa, wr, gm, gh = (mp.mpf(sea[key]) for key in ("atoms", "axial", "radial", "m", "hbar"))
wm = mp.cbrt(wa * wr * wr)
EF = gh * wm * mp.cbrt(6 * A)
for t in (0.02, 0.3, 1.0, 2.5):
    T = mp.mpf(t) * EF
    # The levels up to the energy E: (E/ħω̄)³/6 of them, so E²/2(ħω̄)³ to a unit of energy.
    mu = T * mp.findroot(lambda u: (T / (gh * wm)) ** 3 * filled(3, u) / A - 1, {0.02: 50, 0.3: 2.4, 1.0: -1.8, 2.5: -4.5}[t])
    add("fermi.chemical", {**sea, "t": t}, mu, 1e-11, 1e-11 * float(EF))
    energy = 3 * T * (T / (gh * wm)) ** 3 * filled(4, mu / T) / A
    add("fermi.energy", {**sea, "t": t}, energy, 1e-12)
    add("fermi.occupation", {**sea, "t": t, "E": 0.8 * float(EF)}, 1 / (mp.exp((mp.mpf(0.8 * float(EF)) - mu) / T) + 1), 1e-10)
    # Half of the energy is in the trap, a third of that half along each axis, and a flight adds the speeds.
    add("fermi.cloud", {**sea, "t": t, "flight": 1.5, "along": "axial"}, mp.sqrt(energy / (3 * gm)) * mp.sqrt(1 / wa**2 + mp.mpf(1.5) ** 2), 1e-12)
    # The density from the momenta that are filled at each place: ∫ 4πp²/(2πħ)³ of the occupation, then along the line of sight.
    x0, y0 = mp.mpf("0.7"), mp.mpf("-0.4")
    there = lambda s: (mu - gm * (wa**2 * x0**2 + wr**2 * (y0**2 + s * s)) / 2) / T
    thick = lambda u: (2 * gm * T) ** mp.mpf(1.5) / (4 * pi**2 * gh**3) * mp.gamma(mp.mpf(3) / 2) * -mp.re(mp.polylog(mp.mpf(3) / 2, -mp.exp(u)))
    edge = mp.sqrt(max(2 * (mu - gm * (wa**2 * x0**2 + wr**2 * y0**2) / 2) / gm, 0)) / wr
    width = mp.sqrt(T / gm) / wr
    mp.mp.dps = 16
    if t >= 0.3:
        add("fermi.column", {**sea, "t": t, "x": 0.7, "y": -0.4}, 2 * mp.quad(lambda s: thick(there(s)), sorted({mp.mpf(0), edge / 2, edge, edge + 2 * width, edge + 5 * width, edge + 12 * width})), 1e-9)
    mp.mp.dps = 25
# At absolute zero every momentum up to the local Fermi momentum is filled.
room = lambda s: EF - gm * (wa**2 * mp.mpf("0.7") ** 2 + wr**2 * (mp.mpf("0.4") ** 2 + s * s)) / 2
edge = mp.sqrt(2 * room(0) / gm) / wr
add("fermi.column", {**sea, "t": 0.0, "x": 0.7, "y": -0.4}, 2 * mp.quad(lambda s: mp.re(2 * gm * room(s)) ** mp.mpf(1.5) / (6 * pi**2 * gh**3), [0, edge * (1 - mp.mpf(10) ** -22)]), 1e-11)
add("fermi.energy", {**sea, "t": 0.0}, 3 * EF / 4, 1e-14)
mp.mp.dps = 40

# --- teleportation: three qubits as a density matrix, projected on each of Alice's four answers ------------------------------------------------------
def kron(*ms):
    out = mp.matrix([[1]])
    for b in ms:
        out = mp.matrix([[out[i // b.rows, k // b.cols] * b[i % b.rows, k % b.cols]
                                                                                          for k in range(out.cols * b.cols)] for i in range(out.rows * b.rows)])
    return out


one, px, py, pz = mp.eye(2), mp.matrix([[0, 1], [1, 0]]), mp.matrix([[0, -1j], [1j, 0]]), mp.matrix([[1, 0], [0, -1]])
r2 = 1 / mp.sqrt(2)
answers = [mp.matrix([r2, 0, 0, r2]), mp.matrix([r2, 0, 0, -r2]), mp.matrix([0, r2, r2, 0]), mp.matrix([0, r2, -r2, 0])]
for v, quality in [([0.36, 0.48, 0.8], 1.0), ([-0.6, 0.3, 0.2], 0.7)]:
    unknown = (one + v[0] * px + v[1] * py + v[2] * pz) / 2
    pair = quality * answers[0] * answers[0].H + (1 - mp.mpf(quality)) * mp.eye(4) / 4
    rho = kron(unknown, pair)
    for answer, bell in enumerate(answers):
        look = kron(bell * bell.H, one)
        seen = look * rho * look
        chance = mp.re(sum(seen[i, i] for i in range(8)))
        assert abs(chance - mp.mpf(1) / 4) < 1e-30
        bob = [sum(seen[2 * a + i, 2 * a + k] for a in range(4)) / chance for i in range(2) for k in range(2)]
        for axis, value in (("x", bob[1] + bob[2]), ("y", 1j * (bob[1] - bob[2])), ("z", bob[0] - bob[3])):
            add("teleport.arrow", {"v": v, "quality": quality, "answer": answer, "axis": axis}, mp.re(value), 1e-12, 1e-15)


def worn(quality):
    return quality * answers[0] * answers[0].H + (1 - mp.mpf(quality)) * mp.eye(4) / 4


# Two pairs, the middle two qubits projected on each answer: how the outer two then come out along x, y and z.
for first, second in ((1.0, 1.0), (0.9, 0.7)):
    both = kron(worn(first), worn(second))
    for answer, bell in enumerate(answers):
        look = kron(one, bell * bell.H, one)
        seen = look * both * look
        chance = mp.re(sum(seen[i, i] for i in range(16)))
        assert abs(chance - mp.mpf(1) / 4) < 1e-30
        for axis, p in (("x", px), ("y", py), ("z", pz)):
            product = seen * kron(p, one, one, p)
            add("teleport.swap", {"first": first, "second": second, "answer": answer, "axis": axis}, mp.re(sum(product[i, i] for i in range(16))) / chance, 1e-12, 1e-15)

# A register of two qubits, each entangled with one that stays at home, sent with two worn pairs: how much of the four-qubit state arrives.
for quality in (1.0, 0.8, 0.0):
    pairs = kron(worn(quality), worn(quality))
    whole = kron(answers[0], answers[0])
    add("teleport.intact", {"quality": quality, "qubits": 2}, mp.re((whole.H * pairs * whole)[0]), 1e-12, 1e-15)
add("teleport.intact", {"quality": 0.9, "qubits": 12}, mp.re((answers[0].H * worn(0.9) * answers[0])[0]) ** 12, 1e-12)

# Three qubits in an entangled state, sent one by one. Bob's state is fixed up to a phase, so what is kept is an entry of its density matrix.
start = [mp.mpc(a, b) for a, b in ((0.1, 0.2), (0.5, 0), (0, -0.3), (0.2, 0.4), (-0.3, 0.1), (0.1, 0), (0.2, -0.2), (0.35, 0.05))]
size = mp.sqrt(sum(abs(z) ** 2 for z in start))
start = [z / size for z in start]
for told in ([0, 1, 2], [3, 0, 1], [2, 3, 3]):
    now = start
    for answer in told:                                        # the first qubit goes, and Bob's copy joins at the end
        bell, half = answers[answer], answers[0]
        now = [sum(mp.conj(bell[2 * s + a]) * now[4 * s + rest] * half[2 * a + b] for s in range(2) for a in range(2)) for rest in range(4) for b in range(2)]
    chance = sum(abs(z) ** 2 for z in now)
    assert abs(chance - mp.mpf(1) / 64) < 1e-30
    for i, j in ((0, 0), (1, 6), (5, 2)):
        value = now[i] * mp.conj(now[j]) / chance
        for part, number in (("re", value.real), ("im", value.imag)):
            add("teleport.register", {"re": [float(z.real) for z in start], "im": [float(z.imag) for z in start], "answers": told, "at": [i, j], "part": part}, number, 1e-12, 1e-15)

# --- Bragg pulses: the coupled equations by Taylor series in time, or for a square pulse by one matrix exponential ---------------------------------
mp.mp.dps = 20


BURP = [0.48, -1.03, 1.09, -1.59, 0.86, -0.44, 0.27, -0.17, 0.10, -0.08, 0.04, -0.04, 0.01, -0.02, 0.00, -0.02]  # as arXiv:2411.09284 prints it


def bragg(order, rabi, width, shape, q, reach, zeros=3, tones=((1, 0, 0),)):
    m = [2 * i - order for i in range(-reach, order + reach + 1)]
    n = len(m)
    energy = [(mp.mpf(v) + q) ** 2 - (order - mp.mpf(q)) ** 2 for v in m]
    if shape == "square" and len(tones) == 1:
        H = mp.matrix(n, n)
        for i in range(n):
            H[i, i] = energy[i]
            if i:
                H[i, i - 1] = H[i - 1, i] = mp.mpf(rabi) / 2
        psi = mp.expm(-1j * H * width)[:, reach]
        return {v: psi[i] for i, v in enumerate(m)}
    width = mp.mpf(width)
    half = 5 * width if shape == "gaussian" else width / 2
    rise = {
        "gaussian": lambda t: mp.exp(-t * t / (2 * width**2)),
        "sine": lambda t: mp.cos(pi * t / width) ** 2,
        "sinc": lambda t: mp.sincpi(2 * mp.mpf(zeros) * t / width),
        "reburp": lambda t: mp.fsum(mp.mpf(str(a)) * mp.cospi(2 * j * (t / width + mp.mpf(1) / 2)) for j, a in enumerate(BURP)) / mp.mpf("6.24"),
    }[shape]
    tones = [[mp.mpf(v) for v in it] for it in tones]

    def slope(t, y):
        light = rabi * rise(t) / 2
        up = light * mp.fsum(share * mp.expj(-(rate * t + phase)) for share, rate, phase in tones)
        psi = [mp.mpc(y[i], y[n + i]) for i in range(n)]
        out = []
        for i in range(n):
            v = energy[i] * psi[i]
            if i:
                v += up * psi[i - 1]
            if i < n - 1:
                v += mp.conj(up) * psi[i + 1]
            out.append(-1j * v)
        return [v.real for v in out] + [v.imag for v in out]

    y = mp.odefun(slope, -half, [mp.mpf(i == reach) for i in range(2 * n)], tol=mp.mpf("1e-14"))(half)
    return {v: mp.mpc(y[i], y[n + i]) for i, v in enumerate(m)}


for order, rabi, width, shape, q, reach in [(1, 3.0, 0.35, "gaussian", 0.3, 5), (1, 8.0, 0.2, "gaussian", 0.0, 6), (2, 6.0, 0.3, "gaussian", -0.1, 5), (3, 14.0, 0.8, "sine", 0.05, 6),
                                             (1, 2.0, 1.7, "square", 0.2, 6), (4, 20.0, 1.1, "square", -0.1, 7)]:
    psi = bragg(order, rabi, width, shape, q, reach)
    assert abs(mp.fsum(abs(v) ** 2 for v in psi.values()) - 1) < 1e-12
    p = {"order": order, "rabi": rabi, "width": width, "shape": shape, "offset": q}
    for m in (-order, order, order - 2, order + 2):
        add("bragg.share", {**p, "m": m}, abs(psi[m]) ** 2, 1e-8, 1e-9)
    turn = psi[order] / psi[-order]
    add("bragg.turn", p, mp.arg(turn), 1e-8, 1e-8)
# Two resonances from one pulse, by a cosine and with unequal shares, and the shapes that go through zero.
for order, rabi, width, shape, q, reach, zeros, tones in [
    (1, 5.0, 0.5, "gaussian", 0.25, 5, 3, [[0.5, 1.5, 0.7], [0.5, -1.5, -0.7]]), (1, 3.0, 4.0, "sinc", -0.2, 5, 2.5, [[0.7, 1.0, 0.3], [0.3, -2.0, 1.1]]),
    (1, 6.0, 3.0, "reburp", 0.05, 5, 3, [[1.0, 0.0, 0.0]]), (2, 7.0, 0.5, "gaussian", 0.1, 5, 3, [[0.6, 0.5, 0.2], [0.4, -0.5, 0.0]])]:
    psi = bragg(order, rabi, width, shape, q, reach, zeros, tones)
    assert abs(mp.fsum(abs(v) ** 2 for v in psi.values()) - 1) < 1e-12
    p = {"order": order, "rabi": rabi, "width": width, "shape": shape, "offset": q, "zeros": zeros, "tones": tones}
    for m in (-order, order, order + 2):
        add("bragg.share", {**p, "m": m}, abs(psi[m]) ** 2, 1e-8, 1e-9)
    add("bragg.turn", p, mp.arg(psi[order] / psi[-order]), 1e-8, 1e-8)

# --- small systems: eigenvectors from mpmath's own solver, everything that evolves from one matrix exponential, density matrices on the space of
# --- pairs of indices, steady states from a linear solve, clicks from a root of the norm, and beams that mix by expanding (a₁†)ⁿ(a₂†)ᵐ -----------
mp.mp.dps = 40


def table(re, im=None):
    im = im or [[0] * len(re[0]) for _ in re]
    return {"re": re, "im": im}, mp.matrix([[mp.mpc(mp.mpf(x), mp.mpf(y)) for x, y in zip(a, b)] for a, b in zip(re, im)])


def parts(func, params, value, rtol=1e-11, atol=1e-13):
    value = mp.mpc(value)
    add(f"{func}_re", params, value.real, rtol, atol)
    add(f"{func}_im", params, value.imag, rtol, atol)


drive, drive_m = table([[0.5, 0.35], [0.35, -0.5]], [[0.0, -0.2], [0.2, 0.0]])
four, four_m = table([[1.0, 0.3, -0.2, 0.5], [0.3, -0.7, 0.4, 0.1], [-0.2, 0.4, 0.2, 0.0], [0.5, 0.1, 0.0, 2.5]],
                     [[0.0, 0.6, 0.0, -0.1], [-0.6, 0.0, 0.25, 0.0], [0.0, -0.25, 0.0, 0.8], [0.1, 0.0, -0.8, 0.0]])
for H, M in ((drive, drive_m), (four, four_m)):
    w, v = mp.eighe(M)
    for level in range(M.rows):
        add("matrix.eigh.value", {"H": H, "level": level}, w[level], 1e-12, 1e-14)
        column = [v[i, level] for i in range(M.rows)]
        lead = max(column, key=abs)
        for at in (0, M.rows - 1):
            parts("matrix.eigh.vector", {"H": H, "level": level, "at": at}, column[at] * mp.conj(lead) / abs(lead))
psi = [[0.5, 0.0], [0.0, -0.5], [0.1, 0.7], [0.0, 0.0]]
end = mp.expm(-1j * four_m * mp.mpf(2.3) / mp.mpf(1.3)) * mp.matrix([mp.mpc(*a) for a in psi])
for at in range(4):
    parts("matrix.evolve", {"H": four, "psi": psi, "t": 2.3, "hbar": 1.3, "at": at}, end[at])

six = [[0.25, 0.0], [0.5, 0.0], [0.0, 0.75], [0.25, 0.0], [0.0, 0.0], [0.1, -0.2], [0.3, 0.0], [0.0, 0.1], [0.2, 0.0], [0.0, 0.0], [-0.4, 0.0], [0.0, 0.6]]
amplitude = [mp.mpc(*a) for a in six]
dims = [2, 3, 2]
every = list(itertools.product(*map(range, dims)))
for keep in ([0], [1], [2, 0]):
    kept = list(itertools.product(*(range(dims[k]) for k in keep)))
    for at in ((0, 1), (len(kept) - 1, 0), (1, 1)):
        a, b = kept[at[0]], kept[at[1]]
        value = mp.fsum(amplitude[i] * mp.conj(amplitude[j]) for i, p in enumerate(every) for j, q in enumerate(every)
                        if all(p[k] == q[k] for k in range(3) if k not in keep) and tuple(p[k] for k in keep) == a and tuple(q[k] for k in keep) == b)
        parts("density.reduce", {"psi": six, "dims": dims, "keep": keep, "at": list(at)}, value)
mixed, mixed_m = table([[0.5, 0.1, 0.0], [0.1, 0.3, -0.05], [0.0, -0.05, 0.2]], [[0.0, 0.2, 0.05], [-0.2, 0.0, 0.0], [-0.05, 0.0, 0.0]])
add("density.purity", {"rho": mixed}, mp.re(sum((mixed_m * mixed_m)[i, i] for i in range(3))), 1e-13)
for base in (2, 3):
    add("density.entropy", {"rho": mixed, "base": base}, -mp.fsum(p * mp.log(p, base) for p in mp.eighe(mixed_m, eigvals_only=True)), 1e-12)
pair = [[0.6, 0.0], [0.0, 0.3], [0.2, 0.1], [-0.5, 0.0]]          # not normalised, and its half's purity is 1 − C²/2
a, b, c, d = (mp.mpc(*z) for z in pair)
half = mp.matrix([[a, b], [c, d]]) * mp.matrix([[a, b], [c, d]]).H
half /= half[0, 0] + half[1, 1]
add("density.concurrence", {"psi": pair}, mp.sqrt(2 * (1 - mp.re((half * half)[0, 0] + (half * half)[1, 1]))), 1e-12)


def generator(H, jumps, hbar=1):
    """𝓛 on the entries of ρ, row by row."""
    n = H.rows
    out = mp.matrix(n * n, n * n)
    loss = sum((L.H * L for L in jumps), mp.zeros(n))
    for i, j, k, l in itertools.product(range(n), repeat=4):
        out[i * n + j, k * n + l] = (-1j / mp.mpf(hbar) * (H[i, k] * (j == l) - (i == k) * H[l, j]) + mp.fsum(L[i, k] * mp.conj(L[j, l]) for L in jumps)
                                     - (loss[i, k] * (j == l) + (i == k) * loss[l, j]) / 2)
    return out


s = lambda x: float(mp.sqrt(mp.mpf(x)))
decay = table([[0.0, 1.0], [0.0, 0.0]])
warm = [table([[0.0, s(1.4)], [0.0, 0.0]]), table([[0.0, 0.0], [s(0.4), 0.0]]), table([[0.3, 0.0], [0.0, -0.3]])]
lambda3 = table([[0.5, 0.0, 0.05], [0.0, 0.0, 0.5], [0.05, 0.5, 0.0]])
apart = [table([[0.0, 0.0, s(0.5)], [0.0] * 3, [0.0] * 3]), table([[0.0] * 3, [0.0, 0.0, s(0.5)], [0.0] * 3])]
rough = [table([[0.3, 0.1, 0.0, 0.2], [0.0, -0.4, 0.5, 0.0], [0.1, 0.0, 0.2, 0.6], [0.0, 0.3, 0.0, 0.1]], [[0.0, 0.2, 0.0, 0.0], [0.1, 0.0, 0.0, -0.3], [0.0, 0.0, 0.5, 0.0], [0.0, 0.0, 0.2, 0.0]])]
ground, quarter = table([[1.0, 0.0], [0.0, 0.0]]), table([[0.4, 0.1], [0.1, 0.6]], [[0.0, 0.3], [-0.3, 0.0]])
for H, jumps, rho, t, hbar in [(drive, [decay], ground, 2.0, 1.0), (drive, warm, quarter, 0.7, 1.3), (lambda3[0], apart, table([[0.2, 0.0, 0.1], [0.0, 0.7, 0.0], [0.1, 0.0, 0.1]]), 5.0, 1.0),
                               (four, rough, table([[0.25] * 4] * 4), 1.5, 0.8)]:
    H_m = {id(drive): drive_m, id(four): four_m}.get(id(H), lambda3[1])
    n = H_m.rows
    L = generator(H_m, [m for _, m in jumps], hbar)
    p = {"H": H, "jumps": [j for j, _ in jumps], "hbar": hbar}
    end = mp.expm(L * mp.mpf(t)) * mp.matrix([rho[1][i, j] for i in range(n) for j in range(n)])
    assert abs(mp.fsum(end[i * (n + 1)] for i in range(n)) - mp.fsum(rho[1][i, i] for i in range(n))) < 1e-30
    rest = L.copy()                                                # the first equation gives way to: the trace is 1
    for q in range(n * n):
        rest[0, q] = mp.mpf(q % (n + 1) == 0)
    rest = mp.lu_solve(rest, mp.matrix([1] + [0] * (n * n - 1)))
    for at in ((0, 0), (0, 1), (n - 1, n - 1), (n - 1, 0)):
        parts("lindblad.evolve", {**p, "rho": rho[0], "t": t, "at": list(at)}, end[at[0] * n + at[1]])
        parts("lindblad.steady", {**p, "at": list(at)}, rest[at[0] * n + at[1]], 1e-9, 1e-11)

# One run of a warm, driven atom with its random numbers given: the first says when it clicks, the next which jump that is, and so on.
draws, psi = [0.62, 0.2, 0.35, 0.93, 0.81, 0.71, 0.5, 0.05, 0.02], mp.matrix([0.6, 0.8j])
jumps = [m for _, m in warm]
fall = -1j * drive_m - sum((L.H * L for L in jumps), mp.zeros(2)) / 2
weight = lambda v: mp.fsum(abs(z) ** 2 for z in v)
now, p = mp.mpf(0), {"H": drive, "jumps": [j for j, _ in warm], "psi": [[0.6, 0.0], [0.0, 0.8]], "draws": draws}
for click in range(4):
    lo, hi = mp.mpf(0), mp.mpf(50)
    gone = lambda t: weight(mp.expm(fall * t) * psi) - mp.mpf(draws[2 * click])
    t = mp.findroot(gone, (lo, hi), solver="anderson", tol=1e-30)
    now, psi = now + t, mp.expm(fall * t) * psi
    after = [L * psi for L in jumps]
    pick, which = mp.mpf(draws[2 * click + 1]) * mp.fsum(map(weight, after)), 0
    while pick >= weight(after[which]):
        pick, which = pick - weight(after[which]), which + 1
    psi = after[which] / mp.sqrt(weight(after[which]))
    add("lindblad.click.t", {**p, "click": click}, now, 1e-11, 1e-13)
    add("lindblad.click.jump", {**p, "click": click}, which, 0.0)

# One step of a system that is watched all the time. Everything is a matrix on the entries of ρ: 𝓑ρ = √η(Lρ + ρL†) for each jump, 𝓛 with the drives in H, and
# D = 𝓛 − ½Σ𝓑². The record is (𝓑(1 + ½𝓛 dt)ρ plus noise, whose spread has the first correction in dt), and the step e^(D dt/2) e^(𝓑Y) e^(D dt/2),
# where 𝓑 and the record are without 2√η Re tr L/n, which tells nothing about the state.
tilt, tilt_m = table([[0.0, 0.4], [0.4, 0.0]], [[0.0, 0.3], [-0.3, 0.0]])
pull, pull_m = table([[1.0, 0.0, 0.2, 0.0], [0.0, 0.5, 0.0, 0.0], [0.2, 0.0, 0.0, -0.4], [0.0, 0.0, -0.4, -1.0]])


def one_step(H, H_m, jumps, eta, drives, drive_u, start, dt, noise, hbar):
    n, step = H_m.rows, mp.mpf(dt)
    pure = isinstance(start, list)
    amps = mp.matrix([mp.mpc(*z) for z in start]) if pure else None
    rho = amps * amps.H if pure else start[1]
    rho = mp.matrix([rho[i, j] for i in range(n) for j in range(n)])
    trace = lambda v: mp.re(mp.fsum(v[i * (n + 1)] for i in range(n)))
    rho /= trace(rho)
    whole = generator(sum((mp.mpf(u) * F for u, (_, F) in zip(drive_u, drives)), H_m), [m for _, m in jumps], hbar)
    one = mp.eye(n)
    lift = lambda A: mp.matrix([[A[i, k] * one[j, l] + one[i, k] * mp.conj(A[j, l]) for k in range(n) for l in range(n)] for i in range(n) for j in range(n)])
    seen = [mp.sqrt(mp.mpf(e)) * lift(L) for e, (_, L) in zip(eta, jumps)]
    now = [trace(B * rho) for B in seen]
    record = []
    for j, B in enumerate(seen):
        beside = [trace((B * A + A * B) * rho) / 2 - now[j] * now[k] for k, A in enumerate(seen)]
        off = mp.mpf(noise[j]) + step / 2 * mp.fsum(b * mp.mpf(x) for b, x, e in zip(beside, noise, eta) if e)
        record.append(trace(B * (rho + step / 2 * (whole * rho))) + off / mp.sqrt(step) if eta[j] else mp.mpf(0))
    idle = [2 * mp.sqrt(mp.mpf(e)) * mp.re(mp.fsum(L[i, i] for i in range(n))) / n for e, (_, L) in zip(eta, jumps)]
    bare = [B - c * mp.eye(n * n) for B, c in zip(seen, idle)]
    half = mp.expm((whole - sum((B * B for B in bare), mp.zeros(n * n)) / 2) * step / 2)
    kicks = [B * (y - c) * step for B, y, c, e in zip(bare, record, idle, eta) if e]
    kicks = [K / 2 for K in kicks[:-1]] + kicks[-1:] + [K / 2 for K in reversed(kicks[:-1])]
    end = half * rho
    for K in kicks:
        end = mp.expm(K) * end
    end = half * end
    end /= trace(end)
    p = {"H": H, "jumps": [j for j, _ in jumps], "hbar": hbar, "dt": dt, "efficiency": eta, "drives": [F for F, _ in drives], "drive": drive_u,
         "noise": noise, "psi" if pure else "rho": start if pure else start[0]}
    for j in range(len(jumps)):
        add("lindblad.monitor.record", {**p, "at": j}, record[j], 1e-11, 1e-13)
    for at in ((0, 0), (0, 1), (n - 1, n - 1), (n - 1, 0)):
        parts("lindblad.monitor", {**p, "at": list(at)}, end[at[0] * n + at[1]])


for case in [
        (drive, drive_m, [decay], [1.0], [], [], [[0.6, 0.0], [0.0, 0.8]], 0.05, [0.7], 1.0),
        (drive, drive_m, warm, [0.6, 0.0, 1.0], [(tilt, tilt_m)], [0.9], quarter, 0.1, [-1.2, 5.0, 0.4], 1.3),
        (four, four_m, rough, [0.45], [(pull, pull_m)], [-0.7], table([[0.25] * 4] * 4), 0.02, [1.6], 0.8),
        (four, four_m, rough, [1.0], [(pull, pull_m)], [1.5], [[0.5, 0.0], [0.0, -0.5], [0.1, 0.7], [0.0, 0.0]], 0.02, [-0.3], 1.0)]:
    one_step(*case)

# An oscillator that is watched and steered. Where the filter settles comes from the eigenvectors of its Riccati equation's Hamiltonian matrix, so does the best
# force, how far the means wander from a linear equation, and a step from one matrix exponential (Van Loan's) and the textbook Kalman filter.


def settled(A, C, Q, R):
    """The positive V with AV + VAᵀ + Q − VCᵀCV/R = 0."""
    n = A.rows
    big = mp.zeros(2 * n)
    for i in range(n):
        for j in range(n):
            big[i, j], big[i, n + j], big[n + i, j], big[n + i, n + j] = A.T[i, j], -(C.T * C)[i, j] / R, -Q[i, j], -A[i, j]
    values, vectors = mp.eig(big)
    kept = [k for k in range(2 * n) if mp.re(values[k]) < 0]
    top, low = (mp.matrix([[vectors[o + i, k] for k in kept] for i in range(n)]) for o in (0, n))
    return (low * top**-1).apply(mp.re)


def steered(strength, efficiency, heating, omega, m, hbar):
    k, eta, h, w, M, hb = map(mp.mpf, (strength, efficiency, heating, omega, m, hbar))
    A, C = mp.matrix([[0, 1 / M], [-M * w**2, 0]]), mp.matrix([[1, 0]])
    Q, R = mp.matrix([[0, 0], [0, hb**2 * (k + h)]]), 1 / (4 * eta * k)
    V = settled(A, C, Q, R)
    p = {"strength": strength, "efficiency": efficiency, "heating": heating, "omega": omega, "m": m, "hbar": hbar}
    names = {"xx": (0, 0), "pp": (1, 1), "xp": (0, 1)}
    for name, at in names.items():
        add("feedback.variances", {**p, "of": name}, V[at], 1e-12)
    add("feedback.purity", p, hb / 2 / mp.sqrt(mp.det(V)), 1e-12)
    energy = lambda S: S[1, 1] / (2 * M) + M * w**2 * S[0, 0] / 2

    def held(gain, stiffness):
        """The variances over many runs, V and those of the means."""
        F = mp.matrix([[0, 1 / M], [-M * (w**2 + stiffness), -gain]])
        b = V * C.T / mp.sqrt(R)
        out = mp.lu_solve(mp.matrix([[2 * F[0, 0], 2 * F[0, 1], 0], [F[1, 0], F[0, 0] + F[1, 1], F[0, 1]], [0, 2 * F[1, 0], 2 * F[1, 1]]]), -mp.matrix([b[0] ** 2, b[0] * b[1], b[1] ** 2]))
        return mp.matrix([[out[0], out[1]], [out[1], out[2]]]) + V

    for gain, stiffness in [(0.4, None), (6.0, None), (1.0, 0.0), (0.7, -0.1)]:
        g = mp.mpf(gain)
        if stiffness is None:                                      # the price on force² for which the best gain is this one, by bisection
            best = lambda price: settled(A.T, mp.matrix([[0, 1]]), mp.matrix([[M * w**2 / 2, 0], [0, 1 / (2 * M)]]), price)[:, 1] / price
            price = mp.e ** mp.findroot(lambda q: best(mp.e**q)[1] - g, mp.mpf(1) if gain < 1 else mp.mpf(-3), tol=1e-28)
            assert abs(best(price)[1] - g) < 1e-25
            stiff = best(price)[0] / M
        else:
            stiff = mp.mpf(stiffness)
        S = held(g, stiff)
        q = {**p, "gain": gain, "stiffness": stiffness}
        add("feedback.control.stiffness", q, stiff, 1e-12, 1e-15)
        add("feedback.control.energy", q, energy(S), 1e-12)
        for name, at in names.items():
            add("feedback.control.spread", {**q, "of": name}, S[at], 1e-12, 1e-14)
    strong = mp.mpf(10) ** 30                                      # so strong a gain is as good as none stronger
    add("feedback.floor", p, energy(held(strong, w * (mp.sqrt(4 * w**2 + strong**2) - 2 * w))), 1e-12)
    for dt, state, noise, force in [(0.01, (0.3, -0.2, 2.0, 1.5, 0.4), 0.8, 0.6), (1.5, (-1.0, 0.5, 0.9, 3.0, -0.7), -1.3, -0.4)]:
        wide = [hb * v for v in state[2:]]                         # no state is narrower than ħ allows
        F = mp.zeros(3)                                            # of x, p and the area ∫x dt
        F[0, 1], F[1, 0], F[2, 0] = A[0, 1], A[1, 0], 1
        big = mp.zeros(6)
        for i in range(3):
            for j in range(3):
                big[i, j], big[3 + i, 3 + j] = -F[i, j], F[j, i]
        big[1, 4] = Q[1, 1]
        out = mp.expm(big * mp.mpf(dt))
        turn = mp.matrix([[out[3 + j, 3 + i] for j in range(3)] for i in range(3)])
        stir = turn * mp.matrix([[out[i, 3 + j] for j in range(3)] for i in range(3)])
        before = mp.matrix([[wide[0], wide[2], 0], [wide[2], wide[1], 0], [0, 0, 0]])
        spread = turn * before * turn.T + stir
        spread[2, 2] += R * dt
        pushed = mp.zeros(4)
        for i in range(3):
            for j in range(3):
                pushed[i, j] = F[i, j]
        pushed[1, 3] = force
        mean = mp.expm(pushed * mp.mpf(dt)) * mp.matrix([mp.mpf(state[0]), mp.mpf(state[1]), 0, 1])
        off = mp.mpf(noise) * mp.sqrt(spread[2, 2])
        after = {"x": mean[0] + spread[0, 2] / spread[2, 2] * off, "p": mean[1] + spread[1, 2] / spread[2, 2] * off,
                 **{name: spread[at] - spread[at[0], 2] * spread[at[1], 2] / spread[2, 2] for name, at in names.items()}}
        q = {**p, "dt": dt, "state": [state[0], state[1], *map(float, wide)], "noise": noise, "force": force}
        for name, value in after.items():
            add("feedback.step", {**q, "of": name}, value, 1e-11, 1e-13)
        add("feedback.step.record", q, (mean[2] + off) / dt, 1e-11, 1e-13)


for case in [(0.3, 0.6, 0.05, 1.3, 0.7, 1.4), (1.0, 1.0, 0.0, 1.0, 1.0, 1.0), (0.01, 0.2, 0.5, 2.0, 3.0, 1.0), (50.0, 0.9, 1.0, 0.5, 1.0, 1.0)]:
    steered(*case)

# Two commuting modes. Each ladder has a spare level above the occupied
# states so that a creation followed by annihilation still acts at the top.
def beat_moments(populations):
    def ladder(size):
        a = mp.zeros(size)
        for i in range(1, size):
            a[i-1, i] = mp.sqrt(i)
        return a

    m, n = (max(pair[i] for pair in populations) + 2 for i in (0, 1))
    a, b = kron(ladder(m), mp.eye(n)), kron(mp.eye(m), ladder(n))
    beat = a.T * b
    noise = (beat.T * beat + beat * beat.T) / 2
    intensity = (a.T * a + a * a.T) * (b.T * b + b * b.T) / 4

    def average(observable):
        return mp.fsum(observable(i, j) * count for (i, j), count in populations.items()) / sum(populations.values())

    params = dict(mean_a=float(average(lambda i, j: i)), mean_b=float(average(lambda i, j: j)),
                  joint=float(average(lambda i, j: i*j)))
    for name, op in (("weight", noise), ("intensity", intensity), ("offset", intensity - noise)):
        add("fock.beat_weight." + name, params, average(lambda i, j: op[i*n+j, i*n+j]))


beat_moments({(0, 0): 1})
beat_moments({(2, 0): 1})
beat_moments({(0, 0): 1, (1, 1): 1})
beat_moments({(0, 1): 1, (1, 0): 1})
beat_moments({(2, 3): 1, (1, 1): 2, (0, 2): 1})

for mean, n in [(4.0, 4), (100.0, 100), (100.0, 60), (0.0, 0), (0.3, 7), (2500.0, 2400)]:
    add("fock.poisson", {"mean": mean, "n": n}, mp.exp(-mp.mpf(mean)) * mp.mpf(mean) ** n / mp.factorial(n), 1e-11)
for alpha, size in [((2.0, 0.0), 10), ((0.6, -0.3), 8), ((3.0, 1.0), 6)]:
    z = mp.mpc(*alpha)
    for at in (1, size - 1):
        parts("fock.coherent", {"alpha": list(alpha), "size": size, "at": at}, mp.exp(-abs(z) ** 2 / 2) * z**at / mp.sqrt(mp.factorial(at)), 1e-12, 1e-15)
    add("fock.coherent.lost", {"alpha": list(alpha), "size": size}, mp.nsum(lambda n: mp.exp(-abs(z) ** 2) * abs(z) ** (2 * n) / mp.factorial(n), [size, mp.inf]), 1e-11)
for sizes, given, theta, phase in [((4, 4), {(1, 1): (0.6, 0.0), (3, 0): (0.0, 0.8)}, 0.6, 0.7), ((7, 7), {(3, 3): (1.0, 0.0)}, float(pi / 4), 0.0), ((3, 4), {(2, 3): (0.8, 0.0), (0, 2): (0.3, 0.2)}, -1.1, 2.0)]:
    # a₁† turns into cos θ a₁† − i e^{−iφ} sin θ a₂†, and a₂† into cos θ a₂† − i e^{iφ} sin θ a₁†.
    c, up, down = mp.cos(mp.mpf(theta)), -1j * mp.expj(-mp.mpf(phase)) * mp.sin(mp.mpf(theta)), -1j * mp.expj(mp.mpf(phase)) * mp.sin(mp.mpf(theta))
    out = {}
    for (n, m), z in given.items():
        for i, j in itertools.product(range(n + 1), range(m + 1)):     # so many of each go over to the other
            a, b = n - i + j, m - j + i
            term = mp.mpc(*z) * mp.binomial(n, i) * mp.binomial(m, j) * c ** (n - i + m - j) * up**i * down**j
            out[a, b] = out.get((a, b), 0) + term * mp.sqrt(mp.factorial(a) * mp.factorial(b) / (mp.factorial(n) * mp.factorial(m)))
    state = [list(map(float, given.get((n, m), (0.0, 0.0)))) for n in range(sizes[0]) for m in range(sizes[1])]
    p = {"psi": state, "sizes": list(sizes), "theta": theta, "phase": phase}
    fits = {k: v for k, v in out.items() if k[0] < sizes[0] and k[1] < sizes[1]}
    for at in sorted(fits, key=lambda k: -abs(fits[k]))[:3]:
        parts("fock.beam_splitter", {**p, "at": list(at)}, fits[at])
    add("fock.beam_splitter.lost", p, weight(out.values()) - weight(fits.values()), 1e-11, 1e-14)

for g, delta, hbar, alpha, size, t in [(1.0, 0.0, 1.0, 4.0, 50, 8.0), (0.7, 1.3, 1.2, 1.5, 12, 3.0)]:
    p = {"g": g, "delta": delta, "hbar": hbar}
    pair = lambda n: mp.mpf(hbar) / 2 * mp.matrix([[delta, 2 * mp.mpf(g) * mp.sqrt(n + 1)], [2 * mp.mpf(g) * mp.sqrt(n + 1), -mp.mpf(delta)]])
    for n in (0, 5):
        w = mp.eigsy(pair(n), eigvals_only=True)
        for upper in (0, 1):
            add("cavity.level", {**p, "n": n, "upper": upper}, w[upper], 1e-13)
    chance = mp.fsum(mp.exp(-mp.mpf(alpha) ** 2) * mp.mpf(alpha) ** (2 * n) / mp.factorial(n) * abs(mp.expm(-1j * pair(n) * t / hbar)[1, 1]) ** 2 for n in range(size))
    add("cavity.excited", {**p, "alpha": alpha, "size": size, "t": t}, chance, 1e-11)

# --- atoms in six beams of light: each beam as a vector that turns, split along the field by scalar products with the three polarisations, and what belongs to
# --- slow atoms from numerical derivatives of the force and from the two sides of the balance of kicks and friction ----------------------------------------
def pushed(p, position, velocity):
    """What an atom takes from the beams that push along +x, −x, +y, −y, +z and −z."""
    get = lambda name, usual: mp.mpf(p.get(name, usual))
    gamma, k, hb, s0 = get("gamma", 1), get("k", 1), get("hbar", 1), get("saturation", 0)
    r, v = [mp.mpf(a) for a in position], [mp.mpf(a) for a in velocity]
    b = [get("moment", 1) * get("gradient", 0) / hb * a * w for a, w in zip(r, (mp.mpf(-1) / 2, mp.mpf(-1) / 2, 1))]
    size = mp.sqrt(mp.fsum(a * a for a in b))
    n = [a / size for a in b] if size else [mp.mpf(0), mp.mpf(0), mp.mpf(1)]
    cross = lambda a, c: [a[1] * c[2] - a[2] * c[1], a[2] * c[0] - a[0] * c[2], a[0] * c[1] - a[1] * c[0]]
    unit = lambda a: [c / mp.sqrt(mp.fsum(abs(d) ** 2 for d in a)) for c in a]
    def turning(way):                                                    # (e₁ + i e₂)/√2 with e₁ × e₂ along `way`: light of helicity +1 along it
        first = unit(cross(way, [1, 0, 0] if abs(way[0]) < 0.9 else [0, 1, 0]))
        return [(a + 1j * c) / mp.sqrt(2) for a, c in zip(first, cross(way, first))]
    up = turning(n)
    lines = [(1, up), (0, n), (-1, [mp.conj(a) for a in up])]
    parts = []
    for axis in range(3):
        for sign in (1, -1):
            way = [mp.mpf(sign * (i == axis)) for i in range(3)]
            light = turning(way) if axis == 2 else [mp.conj(a) for a in turning(way)]
            off = mp.fsum(a * a for i, a in enumerate(r) if i != axis)
            bright = s0 * (mp.exp(-2 * off / mp.mpf(p["waist"]) ** 2) if "waist" in p else 1)
            for q, line in lines:
                share = abs(mp.fsum(mp.conj(a) * c for a, c in zip(line, light))) ** 2
                parts.append((2 * axis + (sign < 0), bright * share, get("detuning", 0) - k * mp.fsum(a * c for a, c in zip(way, v)) - q * size))
    wide = 1 + mp.fsum(part[1] for part in parts) / 2
    out = [mp.mpf(0)] * 6
    for beam, s, d in parts:
        full = mp.fsum(t / (1 + (2 * (d - e) / gamma) ** 2 / wide) for _, t, e in parts)
        out[beam] += gamma / 2 * s / (1 + full + (2 * d / gamma) ** 2)
    return out


for p, position, velocity in [({"detuning": -1.2, "saturation": 0.7, "gradient": 0.3, "waist": 9.0}, [1.0, -2.0, 0.5], [0.3, 0.1, -0.4]),
                              ({"detuning": -3.0, "saturation": 4.0, "gradient": 0.8, "waist": 6.0, "moment": 1.3, "gamma": 0.8, "k": 2.1, "hbar": 1.2}, [-3.0, 0.4, 1.1], [1.6, -0.2, 0.3]),
                              ({"detuning": -0.5, "saturation": 0.02}, [0.0, 0.0, 0.0], [0.1, 0.0, 0.0]),
                              ({"detuning": 0.8, "saturation": 1.5, "gradient": 0.5}, [0.0, 0.0, -2.0], [0.0, 0.0, 0.6])]:
    out = pushed(p, position, velocity)
    for beam in range(6):
        add("cooling.rates", {**p, "position": position, "velocity": velocity, "beam": beam}, out[beam], 1e-12)
    for axis in range(3):
        add("cooling.force", {**p, "position": position, "velocity": velocity, "axis": axis}, mp.mpf(p.get("hbar", 1)) * mp.mpf(p.get("k", 1)) * (out[2 * axis] - out[2 * axis + 1]), 1e-11, 1e-14)
for p in [{"detuning": -1.2, "saturation": 0.7, "gradient": 0.3}, {"detuning": -0.4, "saturation": 0.05, "gradient": 0.02, "moment": 1.3, "gamma": 0.8, "k": 2.1, "hbar": 1.2}, {"detuning": 0.6, "saturation": 1.0, "gradient": 0.1}]:
    hb, k = mp.mpf(p.get("hbar", 1)), mp.mpf(p.get("k", 1))
    push = lambda axis, x, v: (lambda r: hb * k * (r[2 * axis] - r[2 * axis + 1]))(pushed(p, [x * (i == axis) for i in range(3)], [v * (i == axis) for i in range(3)]))
    near = mp.mpf("1e-13")
    damping = -(push(0, 0, near) - push(0, 0, -near)) / (2 * near)
    add("cooling.damping", p, damping, 1e-11)
    add("cooling.stiffness", p, -(push(2, near, 0) - push(2, -near, 0)) / (2 * near), 1e-11)
    if p["detuning"] < 0:
        # Each photon that comes from a beam along an axis is a kick ħk there, and one that goes out has a third of ħ²k² along each. D = α kT.
        each = pushed(p, [0, 0, 0], [0, 0, 0])
        add("cooling.kT", p, (hb * k) ** 2 * (each[0] + each[1] + mp.fsum(each) / 3) / 2 / damping, 1e-11)
for saturation, gamma, hb in [(0.0, 1.0, 1.0), (0.4, 0.8, 1.2)]:
    warm = lambda d: hb * gamma / 8 * (1 + 6 * mp.mpf(saturation) + 4 * d * d) / -d
    d = mp.findroot(lambda x: mp.diff(warm, x), (-1.5, -0.3), solver="anderson")
    p = {"saturation": saturation, "gamma": gamma, "hbar": hb}
    add("cooling.coldest.detuning", p, gamma * d, 1e-11)
    add("cooling.coldest.kT", p, warm(d), 1e-11)

# --- a condensate on a ring of points: the same energy, but its state followed from g = 0 by Newton's method on (T + V + g|ψ|² − μ)ψ = 0; steps with
# --- interactions and with levels, from the matrices of their factors -------------------------------------------------------------------------------
def still(V, length, g, m, hb):
    """The state of least energy with ∫ψ² = 1, and T, on the way from the lowest state at g = 0."""
    n = len(V)
    d = mp.mpf(length) / n
    T = mp.matrix([[mp.fsum((hb * 2 * pi * (k - n // 2) / length) ** 2 / (2 * m) * mp.cos(2 * pi * (k - n // 2) * mp.mpf(a - b) / n) for k in range(n)) / n for b in range(n)] for a in range(n)])
    w, v = mp.eigsy(T + mp.diag([mp.mpf(x) for x in V]))
    psi = [v[i, 0] / mp.sqrt(d) * mp.sign(mp.fsum(v[:, 0])) for i in range(n)]
    mu = w[0]
    for part in range(1, 21):
        on = mp.mpf(g) * part / 20
        for _ in range(8):
            F = T * mp.matrix(psi)
            off = mp.matrix([F[i] + (V[i] + on * psi[i] ** 2 - mu) * psi[i] for i in range(n)] + [(d * mp.fsum(x * x for x in psi) - 1) / 2])
            J = mp.zeros(n + 1)
            for i in range(n):
                for j in range(n):
                    J[i, j] = T[i, j] + (i == j) * (V[i] + 3 * on * psi[i] ** 2 - mu)
                J[i, n], J[n, i] = -psi[i], d * psi[i]
            move = mp.lu_solve(J, off)
            psi, mu = [psi[i] - move[i] for i in range(n)], mu - move[n]
    assert mp.norm(off) < 1e-30
    return psi, mu, T, d


wells = [0.5 * (0.5 * (j - 8)) ** 2 + 0.3 * (j % 3) for j in range(16)]
for V, length, g, mh in [(wells, 8.0, 12.0, {}), (wells, 8.0, 0.0, ODD), ([0.0, 0.4, -0.9, 0.3, 1.0, 0.2, -0.3, 0.6, 0.8, 0.1, 0.5, 0.9], 7.0, 2.5, ODD), (wells, 8.0, -1.5, {})]:
    psi, mu, T, d = still(V, mp.mpf(length), g, mp.mpf(mh.get("m", 1)), mp.mpf(mh.get("hbar", 1)))
    p = {"V": V, "length": length, "g": g, **mh}
    kinetic_, potential = d * (mp.matrix(psi).T * T * mp.matrix(psi))[0], d * mp.fsum(v * x * x for v, x in zip(V, psi))
    interaction = d * mp.mpf(g) / 2 * mp.fsum(x**4 for x in psi)
    assert abs(kinetic_ + potential + 2 * interaction - mu) < 1e-30
    for name, value in [("mu", mu), ("energy", kinetic_ + potential + interaction), ("kinetic", kinetic_), ("interaction", interaction)]:
        add(f"condensate1d.{name}", p, value, 1e-11, 1e-14)
    for at in (3, 8):
        add("condensate1d.psi", {**p, "at": at}, psi[at], 1e-9, 1e-11)      # the energy is flat at its least, so the state is known less well


def dense_steps(rows, dt, steps, start, length, g, m, hb):
    """Strang steps for waves on len(rows) levels, one matrix exponential of the levels at every point."""
    levels, n = len(rows), len(start[0])
    K = kinetic(n, mp.mpf(length), [mp.mpf(0)] * n, mp.mpf(dt), m, hb)
    psi = [mp.matrix(s) for s in start]

    def half():
        for x in range(n):
            here = mp.matrix([[rows[a][b][x] for b in range(levels)] for a in range(levels)])
            dense = mp.fsum(abs(psi[a][x]) ** 2 for a in range(levels))
            out = mp.expm(-1j * mp.mpf(dt) / (2 * hb) * (here + mp.mpf(g) * dense * mp.eye(levels))) * mp.matrix([psi[a][x] for a in range(levels)])
            for a in range(levels):
                psi[a][x] = out[a]
    for _ in range(steps):
        half()
        psi = [K * s for s in psi]
        half()
    return psi


m, hb = mp.mpf(ODD["m"]), mp.mpf(ODD["hbar"])
start = [0.2, 0.5, 1.0, 0.7, 0.3, -0.4, -0.1, 0.0]
V = [1.5, 0.0, -0.8, 0.6, 2.0, 0.1, -1.2, 0.4]
for g in (3.0, -1.7):
    p = {"length": 6.0, "V": V, "g": g, "dt": 0.2, "steps": 4, **ODD, "start": start, "at": 5}
    parts("evolve1d.step", p, dense_steps([[[mp.mpf(v) for v in V]]], 0.2, 4, [start], 6.0, g, m, hb)[0][5], 1e-11, 1e-14)
slope = [0.4 * (j - 4) for j in range(8)]
flat = lambda *z: [mp.mpc(*z)] * 8
two = [[slope, 0.6], [0.6, [-v for v in slope]]]
three = [[V, 0.3, [0.0] * 8], [0.3, 0.5, slope], [[0.0] * 8, slope, -1.0]]
for rows_, waves, g in [(two, [start, start[::-1]], 0.0), (three, [start, [0.0] * 8, [0.1 * j for j in range(8)]], 2.0)]:
    full = [[[mp.mpf(z) for z in (e if isinstance(e, list) else [e] * 8)] for e in row] for row in rows_]
    end = dense_steps(full, 0.25, 3, waves, 6.0, g, m, hb)
    p = {"length": 6.0, "V": rows_, "g": g, "dt": 0.25, "steps": 3, **ODD, "start": waves}
    for level in range(len(waves)):
        parts("coupled1d.step", {**p, "level": level, "at": 2}, end[level][2], 1e-11, 1e-14)

# --- a few levels whose matrix changes: a Taylor series in time of i ħ ψ' = (A + Bt + Ct²)ψ, summed at once over the whole time; and lines of levels
# --- followed in small steps, block by block ----------------------------------------------------------------------------------------------------------
def series(terms, psi, t, hb):
    """ψ(t) from ψ(0): the coefficients follow one another, k iħ ψ_k = Σ terms[q] ψ_{k−1−q}."""
    c, total, k = [psi], psi.copy(), 0
    with mp.workdps(120):
        while k < 40 or mp.norm(c[-1]) * mp.mpf(t) ** k > mp.mpf(10) ** -45:
            k += 1
            c.append(sum((terms[q] * c[k - 1 - q] for q in range(min(len(terms), k))), mp.zeros(len(psi), 1)) * (-1j / (mp.mpf(hb) * k)))
            total += c[-1] * mp.mpf(t) ** k
    return total


sweep = [table([[-6.0, 0.4], [0.4, 6.0]]), table([[2.0, 0.0], [0.0, -2.0]])]
bend = [table([[0.5, 0.2, 0.0], [0.2, -0.3, 0.6], [0.0, 0.6, 0.1]], [[0.0, 0.3, 0.0], [-0.3, 0.0, -0.1], [0.0, 0.1, 0.0]]),
        table([[0.0, 0.4, 0.1], [0.4, 0.7, 0.0], [0.1, 0.0, -0.9]], [[0.0, 0.0, 0.5], [0.0, 0.0, 0.0], [-0.5, 0.0, 0.0]]),
        table([[0.3, -0.2, 0.0], [-0.2, 0.0, 0.0], [0.0, 0.0, 0.2]])]
for terms, psi, t, hbar in [(sweep, [[1.0, 0.0], [0.0, 0.0]], 6.0, 1.0), (bend, [[0.6, 0.0], [0.0, 0.5], [-0.3, 0.2]], 2.5, 1.3)]:
    first = mp.matrix([mp.mpc(*z) for z in psi])
    end = series([M for _, M in terms], first, t, hbar)
    assert abs(mp.norm(end) - mp.norm(first)) < 1e-30
    for at in range(len(psi)):
        parts("levels.evolve", {"terms": [T for T, _ in terms], "psi": psi, "t": t, "hbar": hbar, "at": at}, end[at], 1e-8, 1e-8)

cross = [table([[0.0, 0.3, 0.0], [0.3, 0.0, 0.0], [0.0, 0.0, 0.0]]), table([[1.0, 0.0, 0.0], [0.0, -1.0, 0.0], [0.0, 0.0, 1.5]])]
places = [-2.0, -0.5, 0.4, 2.0]
line = [None, None, None]                          # the third state is a line of its own, and the other two never meet
for i in range(401):
    x = mp.mpf(-2) + mp.mpf(i) / 100
    w, v = mp.eigsy(cross[0][1][:2, :2].apply(mp.re) + x * cross[1][1][:2, :2].apply(mp.re))
    for lower in (0, 1):
        now = [v[0, lower], v[1, lower], mp.mpf(0)]
        before = line[1 + lower][1] if i else [abs(z) == max(map(abs, now)) for z in now]     # the first is positive where it is largest
        sign = mp.sign(mp.fsum(a * b for a, b in zip(now, before)))
        line[1 + lower] = w[lower], [sign * z for z in now]
    line[0] = x * mp.mpf(1.5), [mp.mpf(0), mp.mpf(0), mp.mpf(1)]
    if x in (mp.mpf(40) / 100, 2):
        for which in range(3):
            p = {"terms": [T for T, _ in cross], "values": places, "place": places.index(float(x)), "line": which}
            add("levels.follow.value", p, line[which][0], 1e-12, 1e-14)
            for at in range(3):
                add("levels.follow.vector", {**p, "at": at}, line[which][1][at], 1e-11, 1e-13)
w = mp.eighe(bend[0][1] + bend[1][1] + bend[2][1], eigvals_only=True)
for which in range(3):                             # these three never meet either, so they stay in order
    add("levels.follow.value", {"terms": [T for T, _ in bend], "values": [0.0, 0.5, 1.0], "place": 2, "line": which}, w[which], 1e-12, 1e-14)

# --- perturbation theory: coefficients as integrals round a circle of complex strengths, on which the levels are those of the matrix itself. For several
# --- levels the projector P on them gives h = (P₀PP₀)^{−½} P₀PHP₀ (P₀PP₀)^{−½}, which is what Schrieffer and Wolff's rotation leaves ----------------------
def round_circle(f, orders, r, points=96):
    """The coefficients of f(s) = Σ f_k s^k from its values where |s| = r. What is left out is f_{k+96} r^96."""
    at = [(mp.expjpi(mp.mpf(2) * i / points), f(r * mp.expjpi(mp.mpf(2) * i / points))) for i in range(points)]
    return [sum((v * z**-k for z, v in at), 0 * at[0][1]) / points / mp.mpf(r) ** k for k in orders]


def own_block(H0, V, own, r, s):
    """h and the states at a complex strength, from the levels that began as those of H0 numbered `own`."""
    n = H0.rows
    e0, u0 = mp.eighe(H0)
    for j in range(n):
        lead = max(range(n), key=lambda i: abs(u0[i, j]))
        u0[:, j] = u0[:, j] * (mp.conj(u0[lead, j]) / abs(u0[lead, j]))
    e, left, right = mp.eig(H0 + s * V, left=True, right=True)
    near = sorted(range(n), key=lambda i: min(abs(e[i] - e0[j]) for j in own))[:len(own)]
    P = sum((right[:, i] * left[i, :] / (left[i, :] * right[:, i])[0] for i in near), mp.zeros(n))
    B = mp.matrix([[u0[i, j] for j in own] for i in range(n)])
    root = B.H * P * B - mp.eye(len(own))          # the inverse root of 1 + root as a binomial series
    inverse, term = mp.eye(len(own)), mp.eye(len(own))
    for k in range(1, 60):
        term = term * root * ((mp.mpf(1) / 2 - k) / k)
        inverse += term
    return inverse * B.H * P * (H0 + s * V) * B * inverse, P * B * inverse


def perturbation():
    tilt = [[0.2, 0.5, -0.1, 0.0], [0.5, -0.3, 0.4, 0.2], [-0.1, 0.4, 0.6, 0.3], [0.0, 0.2, 0.3, -0.5]]
    turn = [[0.0, 0.1, 0.0, 0.3], [-0.1, 0.0, -0.2, 0.0], [0.0, 0.2, 0.0, 0.1], [-0.3, 0.0, -0.1, 0.0]]
    start = [[0.0, 0.2, 0.0, 0.0], [0.2, 1.0, 0.03, 0.0], [0.0, 0.03, 1.05, 0.1], [0.0, 0.0, 0.1, 3.0]]
    (T0, start_m), (T1, push_m) = table(start), table(tilt, turn)
    for level, within, own, r in [(0, 0.0, [0], 0.05), (1, 0.3, [1, 2], 0.05)]:
        p = {"H0": T0, "V": T1, "level": level, "within": within, "order": 6}
        out = [round_circle(lambda s: own_block(start_m, push_m, own, r, s)[i], range(7), mp.mpf(r)) for i in (0, 1)]
        for k in (0, 1, 2, 3, 6):
            add("perturb.expand.energy", {**p, "k": k}, mp.re(sum(out[0][k][i, i] for i in range(len(own)))), 1e-11, 1e-13)
            if k and len(own) > 1:
                parts("perturb.expand.h", {**p, "k": k, "at": [0, 1]}, out[0][k][0, 1], 1e-10, 1e-12)
            if k in (1, 2, 6):
                for i in (0, 3):
                    parts("perturb.expand.states", {**p, "k": k, "at": [i, len(own) - 1]}, out[1][k][i, len(own) - 1], 1e-10, 1e-12)
        for order in (1, 2, 6):
            summed = [sum((m * mp.mpf(0.3) ** k for k, m in enumerate(o[:order + 1])), 0 * o[0]) for o in out]
            w, u = mp.eighe((summed[0] + summed[0].H) / 2)
            psi = summed[1] * u[:, 0]
            for i in range(len(own)):
                add("perturb.at.value", {**p, "upto": order, "strength": 0.3, "line": i}, w[i], 1e-11, 1e-13)
            for i in (0, 1):
                add("perturb.at.weight", {**p, "upto": order, "strength": 0.3, "line": 0, "row": i}, abs(psi[i]) ** 2 / mp.norm(psi) ** 2, 1e-11, 1e-13)
    # Two equal levels that V tells apart only in second order: a particle on a ring in V = cos θ, momenta −3 to 3, whose first pair is ±1.
    ring = [[0.5 * m * m if m == k else 0.0 for k in range(-3, 4)] for m in range(-3, 4)]
    wave = [[0.5 if abs(m - k) == 1 else 0.0 for k in range(-3, 4)] for m in range(-3, 4)]
    (T0, ring_m), (T1, wave_m) = table(ring), table(wave)
    for k, value in enumerate(round_circle(lambda s: own_block(ring_m, wave_m, [1, 2], 0.05, s)[0], (0, 2, 4), mp.mpf(0.05))):
        add("perturb.expand.energy", {"H0": T0, "V": T1, "level": 1, "within": 0.0, "order": 4, "k": 2 * k}, mp.re(value[0, 0] + value[1, 1]), 1e-11, 1e-13)
    for order in (2, 4):
        coefficients = round_circle(lambda s: own_block(ring_m, wave_m, [1, 2], 0.05, s)[0], range(order + 1), mp.mpf(0.05))
        summed = sum((m * mp.mpf(0.4) ** k for k, m in enumerate(coefficients)), mp.zeros(2))
        for i, w in enumerate(mp.eighe((summed + summed.H) / 2, eigvals_only=True)):
            add("perturb.at.value", {"H0": T0, "V": T1, "level": 1, "within": 0.0, "order": 4, "upto": order, "strength": 0.4, "line": i}, w, 1e-11, 1e-13)
    # First-order shares and second-order parts as derivatives of the exact state and level.
    w0, u0 = mp.eighe(start_m)
    for which, level in enumerate((0, 1, 3)):
        others = [i for i in range(4) if i != level]
        c = (u0.H * push_m * u0)[others[1], level]
        slope = mp.mpf(10) ** -12                     # the level's own part of V alone, so that only one other state answers
        pair = lambda s: mp.eighe(mp.matrix([[w0[level], s * mp.conj(c)], [s * c, w0[others[1]]]]))
        e, u = pair(slope)
        own = max((0, 1), key=lambda i: abs(u[0, i]))
        add("perturb.mixing.part", {"H0": table(start)[0], "V": table(tilt, turn)[0], "level": level, "at": 1}, (e[own] - w0[level]) / slope**2, 1e-11, 1e-13)
        add("perturb.mixing.weight", {"H0": table(start)[0], "V": table(tilt, turn)[0], "level": level, "at": 1}, abs(u[1, own]) ** 2 / slope**2, 1e-11, 1e-13)
    # How far a series reaches: to where the two levels of [[0, sv], [sv, 1 + sb]] meet, (1 + sb)² = −4s²v². An estimate from 60 orders, so within a thousandth.
    for v, b in [(0.5, 0.0), (0.5, 0.3), (0.2, -0.9)]:
        p = {"H0": table([[0.0, 0.0], [0.0, 1.0]])[0], "V": table([[0.0, v], [v, b]])[0], "level": 0, "order": 60}
        meet = 1 / mp.mpc(-mp.mpf(b), 2 * mp.mpf(v))
        add("perturb.radius.radius", p, abs(meet), 1e-3)
        add("perturb.radius.angle", p, abs(mp.arg(meet)), 1e-3)


perturbation()

# --- bosons on a few sites: aᵢ as matrices on every site's own numbers 0 to N, and then only what holds N atoms; spins as so many halves; and the edge of
# --- a Mott lobe from how far one site gives way to a small field ⟨a⟩ ----------------------------------------------------------------------------------
def many(atoms, sites, J, U, ring):
    size = atoms + 1
    low = mp.matrix(size, size)
    for i in range(atoms):
        low[i, i + 1] = mp.sqrt(i + 1)
    everything = [s for s in itertools.product(range(size), repeat=sites)]
    inside = sorted((i for i, s in enumerate(everything) if sum(s) == atoms), key=lambda i: [-x for x in everything[i]])
    states = [everything[i] for i in inside]

    def lift(on):
        """A product with one matrix for each site, on the states that count."""
        return mp.matrix([[mp.fprod(on[k][a[k], b[k]] if k in on else mp.mpf(a[k] == b[k]) for k in range(sites)) for b in states] for a in states])
    number = low.T * low
    hop = {(i, j): lift({i: number}) if i == j else lift({i: low.T, j: low}) for i in range(sites) for j in range(sites)}
    H = sum((lift({i: number * number - number}) for i in range(sites)), mp.zeros(len(states))) * mp.mpf(U) / 2
    for i in range(sites if ring else sites - 1):
        H -= mp.mpf(J) * (hop[i, (i + 1) % sites] + hop[(i + 1) % sites, i])
    return states, H, hop


for atoms, sites, J, U, ring, hbar in [(2, 2, 1.0, 3.0, False, 1.0), (3, 3, 0.7, 2.1, True, 1.3), (4, 3, 1.0, -0.6, False, 1.0), (2, 4, 0.5, 6.0, True, 0.8)]:
    states, H, hop = many(atoms, sites, J, U, ring)
    p = {"atoms": atoms, "sites": sites, "J": J, "U": U, "ring": ring, "hbar": hbar}
    w, v = mp.eigsy(H)
    lowest = v[:, 0] * mp.sign(mp.fsum(v[:, 0]))
    add("hubbard.energy", p, w[0], 1e-12, 1e-14)
    n0 = hop[0, 0]
    mean = lambda O, s: (s.H * O * s)[0]
    for at in (0, len(states) - 1, len(states) // 2):
        add("hubbard.ground", {**p, "at": at}, lowest[at], 1e-10, 1e-12)
    add("hubbard.variance", {**p, "site": 0}, mean(n0 * n0, lowest) - mean(n0, lowest) ** 2, 1e-10, 1e-12)
    add("hubbard.coherence", {**p, "at": [0, sites - 1]}, mean(hop[0, sites - 1], lowest), 1e-10, 1e-12)
    for k in (0.0, 1.1):
        spread = mp.fsum(mp.expj(mp.mpf(k) * (i - j)) * mean(hop[i, j], lowest) for i in range(sites) for j in range(sites)) / sites
        add("hubbard.momentum", {**p, "k": k}, mp.re(spread), 1e-10, 1e-12)
    first = mp.zeros(len(states), 1)
    first[0] = 1                                    # all of them on the first site
    end = mp.expm(-1j * H * mp.mpf(1.7) / mp.mpf(hbar)) * first
    parts("hubbard.evolve", {**p, "t": 1.7, "at": 1}, end[1], 1e-11, 1e-13)
    add("hubbard.numbers", {**p, "t": 1.7, "site": sites - 1}, mp.re(mean(hop[sites - 1, sites - 1], end)), 1e-11, 1e-13)

for halves in (1, 2, 5):
    every = list(itertools.product((0, 1), repeat=halves))                    # 1 is down
    even = [[s for s in every if sum(s) == down] for down in range(halves + 1)]
    for axis in "xyz":
        for at in ((0, 1), (halves, halves), (halves, halves - 1)):
            total = mp.mpc(0)
            for a, b, q in itertools.product(even[at[0]], even[at[1]], range(halves)):
                if a[:q] + a[q + 1:] == b[:q] + b[q + 1:]:
                    total += {"x": mp.mpf(a[q] != b[q]), "y": (a[q] != b[q]) * mp.mpc(0, -1 if b[q] else 1), "z": (a[q] == b[q]) * mp.mpf(1 - 2 * a[q])}[axis] / 2
            total /= mp.sqrt(len(even[at[0]]) * len(even[at[1]]))
            part, value = ("im", total.imag) if axis == "y" else ("re", total.real)
            add(f"spin.matrices_{part}", {"j": halves / 2, "axis": axis, "at": list(at)}, value, 1e-13, 1e-15)

for mu, filling in [(0.41421356, 1), (0.1, 1), (0.95, 1), (1.4, 2), (2.7, 3)]:
    with mp.workdps(60):
        def one(field):
            H = mp.diag([mp.mpf(n * (n - 1)) / 2 - mp.mpf(mu) * n for n in range(filling + 4)])
            for n in range(filling + 3):
                H[n, n + 1] = H[n + 1, n] = -field * mp.sqrt(n + 1)
            return mp.eigsy(H, eigvals_only=True)[0]
        tiny = mp.mpf(10) ** -12
        gives = -(one(tiny) - one(0)) / tiny**2                               # the energy −χh² of a site in a field h = zJ⟨a⟩, against +zJ⟨a⟩² for having one
        add("hubbard.lobe", {"mu": mu, "filling": filling}, 1 / gives, 1e-12)
for mu, filling in [(1.2, 1), (0.8, 2)]:
    add("hubbard.lobe", {"mu": mu, "filling": filling}, 0, 0.0, 0.0)

# --- unit systems and conversions: each unit made up from the constants in SI units, by the definition of its system -----------------------------
light = mp.mpf("299792458")
mu_si = mp.mpf("1.66053906892e-27")
kb_si = mp.mpf("1.380649e-23")
a0_si = mp.mpf("5.29177210544e-11")
eh_si = mp.mpf("4.3597447222060e-18")
for name, value in [("hbar", 1), ("h", 2 * pi), ("m_e", 1), ("c", light * hbar_si / (eh_si * a0_si)), ("k_B", kb_si / eh_si), ("m_u", mu_si * eh_si * a0_si**2 / hbar_si**2)]:
    add(f"units.ATOMIC.{name}", {}, value, 1e-14)
lab = mu_si * mp.mpf("1e-12") / mp.mpf("1e-6")         # u µm²/ms² in J
for name, value in [("hbar", hbar_si / (lab * mp.mpf("1e-3"))), ("h", h / (lab * mp.mpf("1e-3"))), ("c", light * 1000), ("m_e", me_si / mu_si), ("k_B", kb_si * mp.mpf("1e-9") / lab), ("m_u", 1)]:
    add(f"units.LAB_ATOM.{name}", {}, value, 1e-14)
add("units.SI.k_B", {}, kb_si, 1e-15)
add("units.SI.m_u", {}, mu_si, 1e-15)
add("units.EV_NM_FS.k_B", {}, kb_si / e, 1e-14)
add("units.EV_NM_FS.m_u", {}, mu_si * light**2 / e / c_nmfs**2, 1e-14)


def converts(value, quantity, source, target, expected, rtol=1e-13):
    add("units.convert", {"value": value, "quantity": quantity, "from": source, "to": target}, mp.mpf(value) * expected, rtol)


MeV = e * mp.mpf("1e6")
converts(1.0, "length", ["relativistic", "MeV"], "fm", hbar_si * light / MeV * mp.mpf("1e15"))
converts(1.0, "time", ["relativistic", "GeV"], "s", hbar_si / MeV / 1000)
converts(2.5, "temperature", ["relativistic", "eV"], "K", e / kb_si)
converts(938.272, "mass", ["relativistic", "MeV"], "kg", MeV / light**2)
converts(1.0, "energy", "eV", "h THz", e / h * mp.mpf("1e-12"))
converts(3.0, "energy", "ATOMIC", "eV", eh_si / e)
converts(-1.2, "velocity", "ATOMIC", "SI", a0_si * eh_si / hbar_si)
converts(5.0, "acceleration", "ATOMIC", "LAB_ATOM", a0_si * (eh_si / hbar_si) ** 2)       # µm/ms² is m/s²
converts(0.7, "force", "EV_NM_FS", "N", e / mp.mpf("1e-9"))
converts(1.0, "momentum", "EV_NM_FS", "u m/s", e * mp.mpf("1e-6") / mu_si)                 # eV fs/nm
converts(4.0, "frequency", "kHz", "LAB_ATOM", 1)
converts(1.0, "wavenumber", "1/nm", "ATOMIC", a0_si * mp.mpf("1e9"))
converts(1.0, "action", "hbar", "u um^2/ms", hbar_si / (mu_si * mp.mpf("1e-9")))
converts(1.0, [1, 3, -2, 0], "LAB_ATOM", "J m", lab * mp.mpf("1e-6"))                      # the strength g of atoms that push each other on a line
converts(2.0, [0, -0.5, 0, 0], "LAB_ATOM", "SI", 1000)                                     # a wave on a line
for m, k, name, number in [(86.909180527, 8.052874, "u", mu_si), (3.0160293, 5.8, "u", mu_si)]:
    m_si, k_si = mp.mpf(m) * number, mp.mpf(k) * mp.mpf("1e6")
    system = ["recoil", m, k, "LAB_ATOM"]
    e_r = (hbar_si * k_si) ** 2 / (2 * m_si)
    converts(1.0, "energy", system, "h kHz", e_r / h / 1000)
    converts(1.0, "velocity", system, "mm/s", e_r / (hbar_si * k_si) * 1000)               # of ħk/2m, as the mass is ½
    converts(1.0, "temperature", system, "nK", e_r / kb_si * mp.mpf("1e9"))
    converts(1.0, "time", system, "LAB_ATOM", hbar_si / e_r * 1000)
    converts(1.0, "mass", system, "u", 2 * m_si / mu_si)
for m, length, base, kg, metre in [(86.909180527, 1.5, "LAB_ATOM", mu_si, mp.mpf("1e-6")), (0.067, 20.0, "ATOMIC", hbar_si**2 / eh_si / a0_si**2, a0_si)]:
    m_si, l_si = mp.mpf(m) * kg, mp.mpf(length) * metre
    converts(10.0, "time", ["scaled", m, length, base], "s", m_si * l_si**2 / hbar_si)
    converts(4.5, "energy", ["scaled", m, length, base], "J", hbar_si**2 / (m_si * l_si**2))
    converts(1.0, "momentum", ["scaled", m, length, base], "SI", hbar_si / l_si)

# --- errors carried through a calculation: derivatives by mpmath, and means of polynomials over a normal distribution by their moments -----------------


def well_energy(L, m):
    return mp.quad(lambda x: mp.diff(lambda y: isw_psi(L, 1, y), x) ** 2, [0, L]) / (2 * m)


def tunnel(V0, a):
    # Matching at both edges, for E = 1 and ħ = m = 1.
    k, b = mp.sqrt(2), mp.sqrt(2 * (V0 - 1))
    A = mp.matrix([[1, -1, -1, 0], [-1j * k, -b, b, 0], [0, mp.exp(b * a), mp.exp(-b * a), -mp.expj(k * a)], [0, b * mp.exp(b * a), -b * mp.exp(-b * a), -1j * k * mp.expj(k * a)]])
    return abs(mp.lu_solve(A, mp.matrix([-1, -1j * k, 0, 0]))[3]) ** 2


KNOWN = {"well": well_energy, "tunnel": tunnel, "sum": lambda x, y: x + 2 * y, "product": lambda x, y: x * y, "cubic": lambda x, y: x**3 + y**2}


def spread(name, values, cov):
    f, at = KNOWN[name], [mp.mpf(v) for v in values]
    slope = [mp.diff(f, tuple(at), tuple(int(i == j) for j in range(len(at)))) for i in range(len(at))]
    return slope, mp.sqrt(mp.fsum(slope[i] * slope[j] * cov[i][j] for i in range(len(at)) for j in range(len(at))))


def product_of(errors, rho=0.0):
    a, b = map(mp.mpf, errors)
    return [[a * a, mp.mpf(rho) * a * b], [mp.mpf(rho) * a * b, b * b]]


for name, values, errors, rho in [("well", [1.3, 0.7], [0.013, 0.004], 0.0), ("tunnel", [5.0, 0.5], [0.05, 0.004], 0.0), ("tunnel", [5.0, 0.5], [0.05, 0.004], -0.6),
                                  ("sum", [1.0, 2.0], [0.3, 0.2], 0.5), ("product", [3.0, -2.0], [0.1, 0.2], 0.9), ("cubic", [1.5, 2.0], [0.02, 0.0], 0.0)]:
    slope, sigma = spread(name, values, product_of(errors, rho))
    p = {"f": name, "values": values, "errors": errors, "correlation": rho, "method": "derivative"}
    add("uncertainty.sigma", p, sigma, 1e-10)
    for i in (0, 1):
        add("uncertainty.contributions", {**p, "at": i}, abs(slope[i]) * errors[i], 1e-10)
# With independent errors a, b the parts of f that the tangent leaves out are, for xy, uv with u, v the errors, of mean square a²b²; and for x³ + y²,
# 3xu² + u³ + v², of mean square 27x²a⁴ + 15a⁶ + 6xa²b² + 3b⁴.
for name, values, errors in [("product", [3.0, -2.0], [0.1, 0.2]), ("product", [0.5, 0.2], [0.3, 0.3]), ("cubic", [1.5, 2.0], [0.2, 0.3]), ("cubic", [0.1, 2.0], [0.2, 0.3]), ("sum", [1.0, 2.0], [0.3, 0.2])]:
    (x, y), (a, b) = map(mp.mpf, values), map(mp.mpf, errors)
    left = {"product": a**2 * b**2, "cubic": 27 * x**2 * a**4 + 15 * a**6 + 6 * x * a**2 * b**2 + 3 * b**4, "sum": mp.mpf(0)}[name]
    sigma = spread(name, values, product_of(errors))[1]
    p = {"f": name, "values": values, "errors": errors, "correlation": 0.0, "method": "derivative"}
    add("uncertainty.nonlinearity", p, mp.sqrt(left) / sigma, 1e-10, 1e-13 if left == 0 else 0.0)  # for the sum only rounding is left
    add("uncertainty.sigma_error", p, mp.sqrt(left), 1e-10, 1e-13 if left == 0 else 0.0)
# Samples from given draws: the normal numbers of Box and Muller, and the statistics of a short list.
draws = [float(mp.nstr(mp.frac((i + 1) * mp.sqrt(5) / 3 + (i % 7) * mp.sqrt(2)), 12)) for i in range(48)]
for name, values, errors, rho in [("tunnel", [5.0, 2.0], [0.2, 0.3], 0.0), ("product", [0.5, 0.2], [0.3, 0.4], -0.8)]:
    normal = []
    for u, v in zip(draws[::2], draws[1::2]):
        r = mp.sqrt(-2 * mp.log(1 - mp.mpf(u)))
        normal += [r * mp.cos(2 * pi * mp.mpf(v)), r * mp.sin(2 * pi * mp.mpf(v))]
    a, b = map(mp.mpf, errors)
    got = [KNOWN[name](values[0] + a * z, values[1] + b * (mp.mpf(rho) * z + mp.sqrt(1 - mp.mpf(rho) ** 2) * w)) for z, w in zip(normal[::2], normal[1::2])]
    count, mean = len(got), mp.fsum(got) / len(got)
    m2, m4 = (mp.fsum((g - mean) ** q for g in got) / count for q in (2, 4))
    sigma = mp.sqrt(m2 * count / (count - 1))
    got.sort()
    p = {"f": name, "values": values, "errors": errors, "correlation": rho, "method": "sampling", "samples": count, "draws": draws}
    add("uncertainty.mean", p, mean, 1e-10)
    add("uncertainty.sigma", p, sigma, 1e-10)
    add("uncertainty.sigma_error", p, sigma * mp.sqrt((m4 / m2**2 - 1) / (4 * count)), 1e-10)
    for field, share in (("low", mp.ncdf(-1)), ("high", mp.ncdf(1))):
        place = share * (count - 1)
        i = int(mp.floor(place))
        add(f"uncertainty.{field}", p, got[i] + (place - i) * (got[i + 1] - got[i]), 1e-10)

# --- conventions: each by what defines it in a book ---------------------------------------------------------------------------------------


def translates(quantity, source, target, value, expected, rtol=1e-13):
    add("conventions.convert", {"value": value, "quantity": quantity, "from": source, "to": target}, expected, rtol)


def width_where(density, share):
    return mp.findroot(lambda x: density(x) / density(0) - share, 1)


sigma = mp.mpf(0.8)
dens = lambda x: mp.exp(-(x**2) / (2 * sigma**2))                   # |ψ|², whose standard deviation is σ
translates("gaussian_width", "sigma", "fwhm", 0.8, 2 * width_where(dens, mp.mpf(1) / 2))
translates("gaussian_width", "sigma", "waist", 0.8, width_where(dens, mp.exp(-2)))
translates("gaussian_width", "sigma", "amplitude", 0.8, width_where(dens, mp.exp(-1)))
translates("gaussian_width", "sigma", "exponent", 0.8, -mp.log(mp.sqrt(dens(1))))   # ψ = e^{−αx²}
translates("gaussian_width", "exponent", "fwhm", 0.4, 2 * width_where(lambda x: mp.exp(-2 * mp.mpf(0.4) * x**2), mp.mpf(1) / 2))
translates("gaussian_width", "fwhm", "sigma", 1.7, mp.sqrt(mp.quad(lambda x: x**2 * mp.mpf(2) ** (-4 * x**2 / mp.mpf(1.7) ** 2), [-mp.inf, 0, mp.inf])
                                                          / mp.quad(lambda x: mp.mpf(2) ** (-4 * x**2 / mp.mpf(1.7) ** 2), [-mp.inf, 0, mp.inf])))
translates("size", "half_width", "width", 0.6, 2 * mp.mpf(0.6))
translates("frequency", "angular", "period", 1.7, 2 * pi / mp.mpf(1.7))
translates("frequency", "period", "cycles", 0.3, 1 / mp.mpf(0.3))
turn = lambda rate, t: abs(mp.expm(-1j * rate * mp.matrix([[0, 1], [1, 0]]) * t)[1, 0]) ** 2          # H = ħ·rate·σx
flop = pi / (2 * mp.mpf(1.3))
assert abs(turn(mp.mpf(1.3), flop) - 1) < mp.mpf("1e-30")
translates("rabi", "half", "full", 1.3, pi / flop)                  # sin²(Ωt/2) is first 1 at π/Ω
translates("rabi", "half", "cycles", 1.3, 1 / (2 * flop))
translates("detuning", "atom_minus_light", "light_minus_atom", 0.4, -mp.mpf(0.4))
translates("decay", "population", "half_life", 0.5, mp.findroot(lambda t: mp.exp(-mp.mpf(0.5) * t) - mp.mpf(1) / 2, 1))
translates("decay", "amplitude", "population", 0.5, -mp.log(mp.exp(-mp.mpf(0.5)) ** 2))
translates("decay", "half_life", "lifetime", 2.0, mp.quad(lambda t: t * mp.mpf(2) ** (-t / 2), [0, 10, 40, mp.inf]) / mp.quad(lambda t: mp.mpf(2) ** (-t / 2), [0, 10, 40, mp.inf]))
line = lambda f: 1 / ((2 * pi * f) ** 2 + (mp.mpf(0.5) / 2) ** 2)   # the light of an atom that decays at the rate 0.5
translates("decay", "population", "linewidth", 0.5, 2 * mp.findroot(lambda f: line(f) / line(0) - mp.mpf(1) / 2, 0.04))
translates("lattice_depth", "full", "cosine", 3.0, -2 * mp.quad(lambda x: 3 * mp.sin(pi * x) ** 2 * mp.cos(2 * pi * x), [0, 1]))
# What a measured place does: it wipes out what two places share at the rate v(x − x′)²/2, which is k(x − x′)² with a double commutator, and its record has white noise of density S,
# with v·S = 1/4 where nothing is missed. That is written dR = x dt + dW/√κ too, with κ = 1/S.
translates("measurement", "jump", "double_commutator", 0.7, mp.mpf(0.7) / 2)
translates("measurement", "double_commutator", "noise", 0.7, 1 / (8 * mp.mpf(0.7)))
translates("measurement", "noise", "record", 0.3, 1 / mp.mpf(0.3))
translates("measurement", "record", "jump", 2.0, mp.mpf(0.5))

for name, sign, hbar, forward in [
        ("symmetric", -1, 1.0, lambda q: (1 / mp.sqrt(2 * pi), q)), ("one_sided", -1, 1.0, lambda q: (1, q)), ("forward", -1, 1.0, lambda q: (1 / (2 * pi), q)),
        ("cycles", -1, 1.0, lambda q: (1, 2 * pi * q)), ("momentum", -1, 1.3, lambda q: (1 / mp.sqrt(2 * pi * mp.mpf(1.3)), q / mp.mpf(1.3))), ("symmetric", 1, 1.0, lambda q: (1 / mp.sqrt(2 * pi), -q)),
        ("momentum", 1, 1.3, lambda q: (1 / mp.sqrt(2 * pi * mp.mpf(1.3)), -q / mp.mpf(1.3)))]:
    q = 0.35
    size, k = forward(mp.mpf(q))
    s0, x0, k0 = mp.mpf(0.8), mp.mpf(0.5), mp.mpf(1.1)
    psi = lambda x: (2 * pi * s0**2) ** mp.mpf(-0.25) * mp.exp(-((x - x0) ** 2) / (4 * s0**2) + 1j * k0 * (x - x0))
    parts("conventions.fourier", {"name": name, "sign": sign, "hbar": hbar, "q": q, "sigma0": 0.8, "x0": 0.5, "k0": 1.1},
          size * mp.quad(lambda x: psi(x) * mp.expj(-k * x), [-15, -5, 0, 5, 15]), 1e-12, 1e-15)

for size, layout, n, book in [(2.0, "centred", 1, lambda x: mp.cos(pi * x / 2)), (2.0, "centred", 2, lambda x: mp.sin(pi * x)), (2.0, "centred", 3, lambda x: mp.cos(3 * pi * x / 2)),
                              (2.0, "centred", 4, lambda x: mp.sin(2 * pi * x)), (1.0, "half_width", 5, lambda x: mp.cos(5 * pi * x / 2)), (2.0, "from_zero", 3, lambda x: mp.sin(3 * pi * x / 2))]:
    p = {"size": size, "layout": layout, "n": n}
    for x in (0.3, 0.8):
        add("conventions.infinite.psi", {**p, "x": x}, book(mp.mpf(x)), 1e-12, 1e-14)          # all of width 2, where √(2/L) is 1
    lo = 0 if layout == "from_zero" else -1
    slope2 = mp.quad(lambda x: mp.diff(book, x) ** 2, [lo, lo + 1, lo + 2])
    add("conventions.infinite.energy", p, slope2 / 2, 1e-12)
    add("conventions.infinite.mean_x", p, mp.quad(lambda x: x * book(x) ** 2, [lo, lo + 1, lo + 2]), 1e-12, 1e-14)
    if layout == "centred" and n < 4:
        other = {1: lambda x: mp.sin(pi * x), 2: lambda x: mp.cos(3 * pi * x / 2), 3: lambda x: mp.sin(2 * pi * x)}[n]
        add("conventions.infinite.x_matrix", {"size": size, "layout": layout, "i": n, "j": n + 1}, mp.quad(lambda x: x * book(x) * other(x), [-1, 0, 1]), 1e-12, 1e-14)
for V0, a, m, hb, size, layout, zero in [(10.0, 1.0, 1.0, 1.0, 1.0, "half_width", "bottom"), (10.0, 1.0, 1.0, 1.0, 2.0, "centred", "rim"), (3.0, 1.2, 0.8, 1.1, 2.4, "from_zero", "bottom")]:
    for n, (E, parity, l) in enumerate(fsw_states(V0, a, m, hb), 1):
        f = fsw_psi_unnorm(*map(mp.mpf, (V0, a, m, hb)), E, parity, l)
        norm = mp.sqrt(2 * mp.quad(lambda x: f(x) ** 2, [0, mp.mpf(a), mp.mpf(a) + 5, mp.inf]))
        p = {"V0": V0, "size": size, "layout": layout, "zero": zero, "m": m, "hbar": hb, "n": n}
        add("conventions.finite.energy", p, E + (mp.mpf(V0) if zero == "bottom" else 0), 1e-11, 1e-13)
        for x in (0.2, 2.9):
            add("conventions.finite.psi", {**p, "x": x}, f(mp.mpf(x) - (mp.mpf(a) if layout == "from_zero" else 0)) / norm, 1e-10, 1e-13)

# --- a free field: on n points it is n coupled oscillators, φ̈ = −Mφ. So its motion is an exponential of a matrix, and its vacuum has powers of M ------
def field_matrix(mass, c, n, length, hb):
    """M, whose entries are sums over the waves of the ring of points."""
    ks = [2 * pi * (m - n // 2) / length for m in range(n)]
    dx = mp.mpf(length) / n
    return ks, dx, mp.matrix([[mp.fsum((c**2 * k**2 + (mass * c**2 / hb) ** 2) * mp.cos(k * dx * (i - j)) for k in ks) / n for j in range(n)] for i in range(n)])


def matrix_power(M, power, least=mp.mpf("1e-25")):
    """M to a power by its eigenvectors, without those that it takes to zero."""
    E, Q = mp.eighe(M)
    return Q * mp.diag([e**power if e > least else 0 for e in E]) * Q.H


FIELD = [({"mass": 0.7, "c": 1.0, "hbar": 1.0}, 6, 5.0, 0.0), ({"mass": 0.9, "c": 1.3, "hbar": 0.8}, 7, 6.0, 0.4), ({"mass": 0.0, "c": 1.2, "hbar": 1.1}, 8, 7.0, -1.0)]
for f, n, length, center in FIELD:
    mass, c0, hb = (mp.mpf(f[q]) for q in ("mass", "c", "hbar"))
    omega = lambda k: mp.sqrt((c0 * k) ** 2 + (mass * c0**2 / hb) ** 2)
    add("field.gap", f, omega(0), 1e-14, 1e-300)
    for k in (-2.5, 0.3, 40.0):
        add("field.frequency", {**f, "k": k}, omega(mp.mpf(k)), 1e-14)
        add("field.velocity", {**f, "k": k}, mp.diff(omega, mp.mpf(k)), 1e-13)
    ks, dx, M = field_matrix(mass, c0, n, length, hb)
    g = {**f, "n": n, "length": length, "center": center}
    x = [mp.mpf(center) - mp.mpf(length) / 2 + j * dx for j in range(n)]
    phi, rate = [round(0.9 * (-1) ** j / (1 + j), 3) for j in range(n)], [round(0.3 * j - 0.02 * j**2 - 0.4, 3) for j in range(n)]
    flow = mp.zeros(2 * n, 2 * n)
    for i in range(n):
        flow[i, n + i] = 1
        for j in range(n):
            flow[n + i, j] = -M[i, j]
    for t in (0.8, -3.1):
        after = mp.expm(flow * mp.mpf(t)) * mp.matrix(phi + rate)
        for name, at in (("phi", 0), ("phi", n - 2), ("pi", 1)):
            add(f"field.evolve.{name}", {**g, "phi": phi, "pi": rate, "t": t, "at": at}, after[at + (n if name == "pi" else 0)], 1e-11, 1e-13)
    waves = lambda v: [mp.fsum(mp.mpc(q) * mp.expj(-k * a) for q, a in zip(v, x)) / n for k in ks]        # so that v_j = Σ_k e^{ikx_j} waves_k
    slope = lambda v, at: mp.fsum(1j * k * u * mp.expj(k * x[at]) for k, u in zip(ks, waves(v)))
    for at in (0, 3):
        add("field.energy", {**g, "phi": phi, "pi": rate, "at": at},
            (mp.mpf(rate[at]) ** 2 + c0**2 * abs(slope(phi, at)) ** 2 + (mass * c0**2 / hb) ** 2 * mp.mpf(phi[at]) ** 2) / 2, 1e-12)
    # A state made of the waves above 0 alone, so that its mean field at a later time is also what the exponential makes of the first one.
    size = [mp.mpf(m - n // 2) * mp.exp(-mp.mpf(m - n // 2) ** 2 / 3) * mp.expj(m) if m > n // 2 else mp.mpf(0) for m in range(n)]
    psi = [mp.fsum(s * mp.expj(k * a) for s, k in zip(size, ks)) for a in x]
    psi = [[round(float(v.real), 12), round(float(v.imag), 12)] for v in psi]
    spin = waves([mp.mpc(*v) for v in psi])
    root = [mp.sqrt(hb / (2 * omega(k))) if omega(k) > 0 else mp.mpf(0) for k in ks]
    mean = [2 * mp.fsum(r * s * mp.expj(k * a) for r, s, k in zip(root, spin, ks)).real for a in x]
    turn = [2 * mp.fsum(-1j * omega(k) * r * s * mp.expj(k * a) for r, s, k in zip(root, spin, ks)).real for a in x]
    after = mp.expm(flow * mp.mpf("1.7")) * mp.matrix(mean + turn)
    for name, at in (("phi", 2), ("pi", 0), ("pi", n - 1)):
        add(f"field.ripple.{name}", {**g, "psi": psi, "t": 1.7, "at": at}, after[at + (n if name == "pi" else 0)], 1e-11, 1e-12)
    for t, at in ((0.0, 1), (1.7, n - 2)):
        moved = [s * mp.expj(-omega(k) * t) for s, k in zip(spin, ks)]
        value = mp.fsum(s * mp.expj(k * x[at]) for s, k in zip(moved, ks))
        parts_of = [mp.fsum(w(k) * r * s * mp.expj(k * x[at]) for r, s, k in zip(root, moved, ks)) for w in (omega, lambda k: c0 * k, lambda k: mass * c0**2 / hb)]
        q = {**g, "psi": psi, "t": t, "at": at}
        add("field.particle.psi_re", q, value.real, 1e-11, 1e-12)
        add("field.particle.psi_im", q, value.imag, 1e-11, 1e-12)
        add("field.particle.energy", q, mp.fsum(abs(v) ** 2 for v in parts_of), 1e-11, 1e-12)
    for at in (n // 2 + 1, n // 2 + 2, 1):
        k = ks[at]                                        # |⟨n⟩| of one oscillator: its energy over ħω, with the two waves ±k told apart by their phase
        a = (omega(k) * waves(phi)[at] + 1j * waves(rate)[at]) * mp.sqrt(mp.mpf(length) / (2 * hb * omega(k)))
        add("field.quanta", {**g, "phi": phi, "pi": rate, "at": at}, abs(a) ** 2, 1e-11, 1e-13)
    spread = matrix_power(M, mp.mpf(-1) / 2) * hb / (2 * dx)
    for at in (0, 1, n // 2):
        add("field.correlation", {**g, "at": at}, mp.re(spread[at, 0]), 1e-11, 1e-13)
    add("field.zero_point", g, hb / 2 * mp.fsum(mp.re(matrix_power(M, mp.mpf(1) / 2)[j, j]) for j in range(n)), 1e-12)
    normals = [round(1.7 * float(mp.sin(2.3 * j + 0.4)), 3) for j in range(n)]
    drawn = matrix_power(M, mp.mpf(-1) / 4) * mp.matrix(normals) * mp.sqrt(hb / (2 * dx))
    for at in (0, n - 1):
        add("field.sample", {**g, "normals": normals, "at": at}, mp.re(drawn[at]), 1e-11, 1e-13)


def slab_and_filtered_mode():
    # Project the normalised axial wave by quadrature. Read the free frequency from the
    # eigenvalues of the linearised Gross–Pitaevskii system, and the speed from dμ/dn.
    for height, coupling, density, k, profile, mass, hbar in (
        (2, 1, 1, 1, "periodic", 1, 1),
        (0.7, 1.2, 2.1, -1.7, "sine", 0.8, 1.3),
        (1.5, 0, 3, 2, "periodic", 2, 0.4),
    ):
        p = dict(height=height, coupling=coupling, density=density, k=k, profile=profile, m=mass, hbar=hbar)
        H, g, n, q, M, hb = map(mp.mpf, (height, coupling, density, k, mass, hbar))
        wave = (lambda z: 1 / mp.sqrt(H)) if profile == "periodic" else (lambda z: mp.sqrt(2 / H) * mp.sin(pi * z / H))
        overlap = mp.quad(lambda z: wave(z)**4, [0, H])
        chemical = lambda rho: g * overlap * rho
        speed = mp.sqrt(n * mp.diff(chemical, n) / M)
        e = hb**2 * q**2 / (2 * M)
        A = mp.matrix([[0, e], [-e - 2 * chemical(n), 0]]) / hb
        omega = max(mp.im(x) for x in mp.eig(A, left=False, right=False))
        for key, value in dict(overlap=overlap, planar=g * overlap, mu=chemical(n), speed=speed, omega=omega).items():
            add("condensate.slab_mode", {**p, "of": key}, value)

    # Solve A C + C Aᵀ = −S b bᵀ as nine linear equations. The same white noise
    # enters the filter and the velocity, so the forcing includes a cross term.
    for omega, gain, bandwidth, noise, mass in ((0.85, 0.5, 3, 0.2, 1), (2.4, 0.17, 8, 0.35, 1.8)):
        p = dict(omega=omega, gain=gain, bandwidth=bandwidth, noise=noise, m=mass)
        w, g, B, S, M = map(mp.mpf, (omega, gain, bandwidth, noise, mass))
        A = mp.matrix([[0, 1, 0], [-w**2 - g * B, 0, g * B], [B, 0, -B]])
        b = mp.matrix([0, -g * B, B])
        L = kron(A, mp.eye(3)) + kron(mp.eye(3), A)
        C = mp.lu_solve(L, -S * kron(b, b))
        potential, kinetic = M * w**2 * C[0] / 2, M * C[4] / 2
        moments = dict(xx=C[0], xv=C[1], xz=C[2], vv=C[4], vz=C[5], zz=C[8])
        for key, value in dict(**moments, potential=potential, kinetic=kinetic, total=potential + kinetic, inferred=2 * potential).items():
            add("feedback.filtered_moments", {**p, "of": key}, value, atol=1e-14)


slab_and_filtered_mode()

out = pathlib.Path(__file__).with_name("oracle.csv")
with out.open("w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=["id", "func", "params", "expected", "rtol", "atol"], lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
print(f"wrote {len(rows)} rows to {out}")
