"""Golden values for QMKit, computed independently of every implementation.

    python3 oracle/generate.py            # rewrites oracle/oracle.csv

Everything here is evaluated with mpmath at 40 digits, and wherever a closed form is being checked the value comes
from a different route: integrals by quadrature, bound states by root finding on the matching conditions, the
Gaussian packet by integrating its Fourier components, piecewise scattering by matching plane waves at every edge.
Each row is `id,func,params,expected,rtol,atol`; `params` is JSON. A test passes when
`|got − expected| ≤ atol + rtol·|expected|`.
"""

import csv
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
for L in (1.0, 3.0):
    L = mp.mpf(L)
    for n in (1, 2, 5):
        mean = mp.quad(lambda x: x * isw_psi(L, n, x) ** 2, [0, L])
        var = mp.quad(lambda x: (x - mean) ** 2 * isw_psi(L, n, x) ** 2, [0, L])
        add("infinite.sigma_x", {"L": float(L), "n": n}, mp.sqrt(var))
        dp2 = mp.quad(lambda x: mp.diff(lambda y: isw_psi(L, n, y), x) ** 2, [0, L])  # ⟨p²⟩/ħ², ⟨p⟩ = 0
        add("infinite.sigma_p", {"L": float(L), "n": n, "hbar": 1.0}, mp.sqrt(dp2))
    for i, j in [(1, 1), (1, 2), (2, 1), (1, 3), (2, 3), (3, 6), (4, 7)]:
        add("infinite.x_matrix", {"L": float(L), "i": i, "j": j},
            mp.quad(lambda x: isw_psi(L, i, x) * x * isw_psi(L, j, x), [0, L]), 1e-12, 1e-15)
add("infinite.psi", {"L": 2.0, "n": 3, "x": 0.3}, isw_psi(2, 3, mp.mpf("0.3")))
add("infinite.psi", {"L": 2.0, "n": 3, "x": 2.5}, 0, 0, 0)
# The ground-state uncertainty product the course quotes as ≈ 0.57ħ.
add("infinite.uncertainty", {"L": 1.0, "n": 1}, mp.sqrt(mp.mpf(1) / 12 - 1 / (2 * pi**2)) * pi)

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


for V0, a, E in [(1.0, 1.0, 0.3), (1.0, 1.0, 0.999), (1.0, 1.0, 1.0), (1.0, 1.0, 1.7), (5.0, 2.0, 1.0), (2.0, 0.5, 6.3)]:
    T = piecewise_T([0, a], [0, V0, 0], E if E != V0 else mp.mpf(E) * (1 + mp.mpf("1e-25")))
    add("barrier.T", {"V0": V0, "a": a, "E": E}, T, 1e-11)
for V0, a, E in [(10.0, 3.0, 2.0), (1.0, 4.0, 0.5)]:
    b = mp.sqrt(2 * (mp.mpf(V0) - E))
    add("barrier.T_wide", {"V0": V0, "a": a, "E": E}, 16 * E * (V0 - E) / V0**2 * mp.exp(-2 * b * a))
for V0, a, E in [(10.0, 1.0, 0.5), (10.0, 1.0, 3.7), (2.0, 0.7, 0.05)]:
    add("well.T", {"V0": V0, "a": a, "E": E}, piecewise_T([-a, a], [0, -V0, 0], E), 1e-11)
for V0, E in [(1.0, 1.5), (1.0, 4.0), (-2.0, 0.5)]:
    add("step.T", {"V0": V0, "E": E}, piecewise_T([0], [0, V0], E), 1e-12)
add("step.T", {"V0": 1.0, "E": 0.5}, 0, 0, 0)
for edges, V, E in [([0, 0.5, 1.5, 2.0], [0, 4, 0, 4, 0], 1.0), ([0, 0.5, 1.5, 2.0], [0, 4, 0, 4, 0], 2.0),
                    ([-1, 0, 1], [0, -3, 2, 0.5], 1.2)]:
    add("piecewise.T", {"edges": edges, "V": V, "E": E}, piecewise_T(edges, V, E), 1e-11)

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
for s0, x0, k0, k in [(1.0, 0.5, 2.0, 1.7), (0.4, -1.0, 0.0, 0.9)]:
    s0_, x0_, k0_, k_ = map(mp.mpf, (s0, x0, k0, k))
    psi0 = lambda x: (2 * pi * s0_**2) ** mp.mpf(-0.25) * mp.exp(-(x - x0_) ** 2 / (4 * s0_**2) + 1j * k0_ * (x - x0_))
    w = 12 * s0_
    v = mp.quad(lambda x: psi0(x) * mp.exp(-1j * k_ * x), [x0_ - w, x0_, x0_ + w]) / mp.sqrt(2 * pi)
    p = {"sigma0": s0, "x0": x0, "k0": k0, "k": k}
    add("gaussian.phi_re", p, mp.re(v), 1e-11, 1e-14)
    add("gaussian.phi_im", p, mp.im(v), 1e-11, 1e-14)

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
for coeffs in ([1, 2 ** 0.5], [1, 1, 1], [0.6, 0, 0.8]):   # the first is the course's 1/3 + 2/3 state
    cs = [mp.mpf(x) for x in coeffs]
    nrm = mp.sqrt(sum(x**2 for x in cs))
    cs = [x / nrm for x in cs]
    L, m, hb = mp.mpf(1), mp.mpf(1), mp.mpf(1)
    En = [(n * pi * hb / L) ** 2 / (2 * m) for n in range(1, len(cs) + 1)]
    p = {"L": 1.0, "coeffs": coeffs}
    add("superpose.mean_energy", p, sum(x**2 * en for x, en in zip(cs, En)))
    mE = sum(x**2 * en for x, en in zip(cs, En))
    add("superpose.delta_energy", p, mp.sqrt(sum(x**2 * (en - mE) ** 2 for x, en in zip(cs, En))), 1e-12, 1e-14)
    for t in (0.0, 0.137):
        def Psi(x):
            return sum(cn * isw_psi(L, n, x) * mp.exp(-1j * En[n - 1] * t / hb) for n, cn in enumerate(cs, 1))
        add("superpose.mean_x", {**p, "t": t}, mp.quad(lambda x: x * abs(Psi(x)) ** 2, [0, L]), 1e-12)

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
# (ψ0 + ψ1)/√2 in the oscillator: ⟨x⟩ swings at ω (the course's week-11 workshop state).
for t in (0.0, 0.7):
    Psi = lambda x: (ho_psi(1, 1, 1, 0, x) * mp.exp(-0.5j * t) + ho_psi(1, 1, 1, 1, x) * mp.exp(-1.5j * t)) / mp.sqrt(2)
    add("superpose_harmonic.mean_x", {"omega": 1.0, "coeffs": [1, 1], "t": t},
        mp.quad(lambda x: x * abs(Psi(x)) ** 2, [-14, 0, 14]), 1e-12, 1e-15)

out = pathlib.Path(__file__).with_name("oracle.csv")
with out.open("w", newline="") as fh:
    w = csv.DictWriter(fh, fieldnames=["id", "func", "params", "expected", "rtol", "atol"], lineterminator="\n")
    w.writeheader()
    w.writerows(rows)
print(f"wrote {len(rows)} rows to {out}")
