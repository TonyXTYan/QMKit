"""What docs/measurement.md states, by routes that share nothing with the lab: `python3 tests/symbolic/measurement.py`.

First the formulas, with SymPy. Then whole pulses with dense matrices in number states, exponentiated by NumPy, against what demos/parts/meter.js gives through Node.
hbar is 1, x = (b + b†)/√2 and y = (b − b†)/(i√2).
"""
import json
import subprocess
from math import erf, pi, sqrt
from pathlib import Path

import numpy as np
import sympy as sp
from sympy import I, Rational as R, conjugate, cos, exp, log, oo, sin

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(z)
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


def near(what, a, b, by):
    global passed
    off = float(np.max(np.abs(np.asarray(a) - np.asarray(b))))
    if not off <= by:
        raise AssertionError(f"{what}: off by {off}, more than {by}")
    passed += 1
    print(f"ok  {what} (to {off:.1e})")


y, m, n, Y = sp.symbols("y m n Y", real=True)
a, f, t, k, S, K, v, s = sp.symbols("alpha phi t kappa S K v s", positive=True)


def over(q, name):
    """The integral of exp(q) over all of a name, for a quadratic q, as an exponent, with the factor before it."""
    q = sp.expand(q)
    A, B = -q.coeff(name, 2), q.coeff(name, 1)
    return sp.expand(q.coeff(name, 0) + B**2 / (4 * A)), sp.sqrt(sp.pi / A)


# --- coherent light and a phase shift -------------------------------------------------------------------------------------------------------
# ⟨y|α e^{iθ}⟩: the wave along y of a coherent state whose middle is at x = √2 α cos θ, y = √2 α sin θ.
def wave(theta):
    return -((y - sp.sqrt(2) * a * sin(theta)) ** 2) / 2 - I * sp.sqrt(2) * a * cos(theta) * y + I * a**2 * sin(theta) * cos(theta)


one, two = wave(f * m), wave(f * n)
star = lambda q: q.subs(I, -I)
left, by = over(one + star(two), y)
check("what is left of a coherence is exp(α²(e^{iφ(m−n)} − 1))", (left - a**2 * (exp(I * f * (m - n)) - 1)).rewrite(cos).expand(trig=True), by - sp.sqrt(sp.pi))
check("y has the mean √2 α sin φm and the variance 1/2, whatever m is", sp.expand(one + star(one) + (y - sp.sqrt(2) * a * sin(f * m)) ** 2))

# A weak pulse: log ψ_m(y) to first order in m, with its middle at 0
first = sp.expand(sp.diff(one, m).subs(m, 0))
check("a weak pulse has log ψ ≈ m φ (√2 α y + i α²)", first - f * (sp.sqrt(2) * a * y + I * a**2))
check("so it reads all of its back-action: (slope/2)²/variance = φ²α², the variance of φn", (sp.sqrt(2) * a * f / 2) ** 2 / R(1, 2) - f**2 * a**2)
check("one pulse resolves Jz to 1/(2αφ)", sp.sqrt(R(1, 2)) / (sp.sqrt(2) * a * f) - 1 / (2 * a * f))

# How far the straight line is off, over K pulses with K α²φ² = S, against the noise of their mean
off = sp.series(sp.sqrt(2) * a * (f * m - sin(f * m)), f, 0, 5).removeO() / sp.sqrt(R(1, 2)) * sp.sqrt(K)
check("over a run the bend adds up to S^{3/2} m³/(3 K α²) times the noise", off.subs(f, sp.sqrt(S / K) / a) - S ** R(3, 2) * m**3 / (3 * K * a**2))
# The phase that a pulse leaves on the atoms beyond the limit, at the reading that belongs to m = n
extra = sp.expand((one - star(one)) / (2 * I) - f * m * a**2).subs(y, sp.sqrt(2) * a * sin(f * n))
extra = sp.series(extra, f, 0, 4).removeO()
check("its phase is off by a shear only, not a turn: the slope at m = n is 0", sp.diff(extra, m).subs(m, n))
check("and the shear is −2 α²φ³n", sp.diff(extra, m, 2).subs(m, n) + 2 * a**2 * f**3 * n)

# --- a push ---------------------------------------------------------------------------------------------------------------------------------
# e^{iφmx} moves y by φm. Any light with a real Gaussian wave of variance v along y:
push = lambda q: -((y - f * q) ** 2) / (4 * v)
left, _ = over(push(m) + push(n), y)
check("a push leaves exp(−φ²(m−n)² Var(x)/2) with Var(x) = 1/(4v), and its reading goes up in a straight line", left + f**2 * (m - n) ** 2 / (4 * v) / 2)

# --- the continuous limit -------------------------------------------------------------------------------------------------------------------
u, w = sp.symbols("u w", real=True)
L = (u + I * w) * m  # the jump, by the value m of what is read
psi = exp((u + I * w) * m * Y - m**2 * (u**2 + w**2 + (u + I * w) ** 2) * t / 2)
drift = sp.diff(psi, t) + sp.diff(psi, Y, 2) / 2  # Itô: (dY)² = dt
check("the closed form solves dψ = −½ L†L ψ dt + L ψ dY", sp.expand(sp.simplify(sp.diff(psi, Y) / psi - L)), sp.simplify(drift / psi + L * conjugate(L) / 2))
check("P(m) goes as exp(2umY − 2u²m²t), whatever the light's phase does", sp.expand(log(sp.Symbol("q")) * 0 + (sp.expand((u + I * w) * m * Y - m**2 * (u**2 + w**2 + (u + I * w) ** 2) * t / 2) * 1).as_real_imag()[0] * 2 - (2 * u * m * Y - 2 * u**2 * m**2 * t)))
P = lambda q: (u + I * w) * q * Y - q**2 * (u**2 + w**2 + (u + I * w) ** 2) * t / 2
left, by = over(P(m) + star(P(n)) - Y**2 / (2 * t), Y)
check("its mean over all currents fades coherences by exp(−(u² + w²)(m−n)²t/2)", sp.expand(left + (u**2 + w**2) * (m - n) ** 2 * t / 2), by / sp.sqrt(2 * sp.pi * t) - 1)

# --- the estimates --------------------------------------------------------------------------------------------------------------------------
z, g, M = sp.symbols("z g M", positive=True)
posterior = -((m - M) ** 2) / (2 * v) - (z - g * m) ** 2 / 2
var = 1 / (1 / v + g**2)
mean = var * (M / v + g * z)
check("Kalman's step is Bayes' rule for a Gaussian guess and z = gm + noise", sp.diff(posterior, m) - sp.diff(-((m - mean) ** 2) / (2 * var), m))
check("the linear fit Y/(2√κ t) has the variance 1/(4κt)", (sp.sqrt(t) / (2 * sp.sqrt(k) * t)) ** 2 - 1 / (4 * k * t))


# --- from pulses to the limit ---------------------------------------------------------------------------------------------------------------
# The same as lean/QMKitChecks/MeterLimit.lean proves, by SymPy's own algebra.
th = sp.symbols("theta", real=True)
u_ = wave(th)
slope = sp.diff(u_, y)
check("the wave is the coherent state of α e^{iθ}: b = (i d/dy + iy)/√2 gives that number", (I * slope + I * y) / sp.sqrt(2) - a * (cos(th) + I * sin(th)))
check("and it turns as e^{iθn} does, with n = (y² − d²/dy² − 1)/2", sp.expand(sp.diff(u_, th) - I * (y**2 - sp.diff(u_, y, 2) - slope**2 - 1) / 2))
runs = sp.symbols("N", positive=True)  # pulses, whose readings add up to Y
exact = sp.expand(wave(th) - wave(0)).coeff(y, 1) * Y + runs * sp.expand(wave(th) - wave(0)).coeff(y, 0)
limit = runs * I * a**2 * th + a * th * sp.sqrt(2) * Y - (a * th) ** 2 * runs  # the mean light shift, and the closed form with L = αθ for readings √2 y
error = sp.sqrt(2) * a * Y * (sin(th) - th) - runs * a**2 * (sin(th) ** 2 - th**2) + I * (runs * a**2 * (sin(th) * cos(th) - th) + sp.sqrt(2) * a * Y * (1 - cos(th)))
check("N exact pulses are the limit times exp(error), for every record", sp.expand(exact - limit - error))
P_, q_, R_ = sp.symbols("P q R", positive=True)  # photons in the run, √(κT)|m|, and Y in units of √N
small = error.subs(Y, R_ * sp.sqrt(runs)).subs(a, sp.sqrt(P_ / runs)).subs(th, q_ / sp.sqrt(P_))
check("the size is off by 1/P", sp.limit(sp.re(small.expand()) * P_, P_, oo) - (-sp.sqrt(2) * R_ * q_**3 / 6 + q_**4 / 3))
check("and the phase by 1/√P", sp.limit(sp.im(small.expand()) * sp.sqrt(P_), P_, oo) - (-2 * q_**3 / 3 + sp.sqrt(2) * R_ * q_**2 / 2))
push_ = lambda q: -((y - q) ** 2) / (4 * v)
check("a push is the limit at any strength, with u = φ/(2√v) and readings y/√v", sp.expand(push_(f * m) - push_(0) - (f * m / (2 * sp.sqrt(v)) * y / sp.sqrt(v) - (f * m / (2 * sp.sqrt(v))) ** 2)))

# The master equation for a density matrix of three levels, with all of its entries free
places = sp.symbols("m1:4", real=True)
begin = sp.symbols("p1:4", positive=True)
tell, turn_ = sp.symbols("a b", real=True)  # √(ηκ) cos β and √(ηκ) sin β
rate, lost = tell**2 + turn_**2 + s, s  # κ, and (1 − η)κ, which nobody reads
total = sum(p_ * exp(2 * tell * m_ * Y - 2 * tell**2 * m_**2 * t) for p_, m_ in zip(begin, places))
mean_ = sum(m_ * p_ * exp(2 * tell * m_ * Y - 2 * tell**2 * m_**2 * t) for p_, m_ in zip(begin, places)) / total
for i, j in ((0, 1), (2, 2)):
    M_, N_ = places[i], places[j]
    L_ = tell + I * turn_
    left_, right_ = L_ * M_, conjugate(L_) * N_
    log_ = (left_ + right_) * Y - ((tell**2 + turn_**2) * (M_**2 + N_**2) + left_**2 + right_**2 + lost * (M_ - N_) ** 2) * t / 2 - log(total)
    dY = sp.diff(log_, Y)  # everything below is a derivative of ρ over ρ
    check(f"dW: √(ηκ)(e^(iβ) Jρ + e^(−iβ) ρJ − 2cos β⟨J⟩ρ), between levels {i + 1} and {j + 1}", dY - (left_ + right_ - 2 * tell * mean_))
    ito = sp.diff(log_, t) + (sp.diff(log_, Y, 2) + dY**2) / 2 + 2 * tell * mean_ * dY
    check(f"dt: κ(JρJ − ½{{J², ρ}}), by Itô's rule with dY = 2√(ηκ)cos β⟨J⟩dt + dW, between levels {i + 1} and {j + 1}", ito - rate * (M_ * N_ - (M_**2 + N_**2) / 2))

# Whole records, light that is lost, and the grid
left_, by_ = over(-((y - m) ** 2) / (4 * v) - (y - n) ** 2 / (4 * v), y)
check("two readings of variance v overlap by exp(−(a − b)²/(8v))", left_ + (m - n) ** 2 / (8 * v), by_ / sp.sqrt(2 * sp.pi * v) - 1)
separate = np.linspace(1e-3, 6, 400)  # of the sums of two records, in units of their noise
apart = np.array([2 * erf(d / (2 * sqrt(2))) for d in separate])
assert np.all(apart <= separate) and np.all(apart <= 2)
near("the chances of records differ by 2erf(bend/√8), less than bend: at small bends by √(2/π) of it", apart[0] / separate[0], sqrt(2 / pi), 1e-6)
share_, d_ = sp.symbols("eta_lost d", positive=True)
fades = runs * share_ * a**2 * (cos(th) - 1)
check("light that is lost fades a coherence as the limit says, and is off by s²/(24P) in the exponent",
      sp.series(fades, th, 0, 6).removeO() + share_ * runs * a**2 * th**2 / 2 - share_ * (runs * a**2 * th**2) ** 2 / (24 * runs * a**2))
for step, width in ((1.4, 1.0), (1.1, 0.7), (0.9, 0.25)):
    ends = np.arange(-60, 61)
    worst_ = max(abs(step * np.exp(-((step * ends - c) ** 2) / width).sum() / sqrt(pi * width) - 1) for c in np.linspace(0, step, 41))
    r_ = np.exp(-(pi**2) * width / step**2)
    assert 1.9 * r_ < worst_ <= 2 * r_ / (1 - r_)
near("a sum in steps h over a Gaussian of width w is off by 2exp(−π²w/h²): 10^−1714 for the vacuum in the lab's steps", pi**2 / 0.05**2 / np.log(10), 1714.5, 0.1)


def grown(G, halvings=12):
    """e^G for any matrix, by its power series after halving."""
    G = G / 2**halvings
    out = term = np.eye(len(G), dtype=complex)
    for k in range(1, 9):
        term = term @ G / k
        out = out + term
    for _ in range(halvings):
        out = out @ out
    return out


# --- whole pulses with matrices -------------------------------------------------------------------------------------------------------------
def turn(H, by=1.0):
    """e^{−i·by·H} for a Hermitian H."""
    e, V = np.linalg.eigh(H)
    return (V * np.exp(-1j * by * e)) @ V.conj().T


LEVELS = 60
b = np.diag(np.sqrt(np.arange(1, LEVELS)), 1).astype(complex)
bd = b.conj().T
X = (b + bd) / sqrt(2)


def spin(N):
    j = N / 2
    ms = j - np.arange(N + 1)
    up = np.zeros((N + 1, N + 1), complex)
    for i in range(1, N + 1):
        up[i - 1, i] = sqrt(j * (j + 1) - ms[i] * (ms[i] + 1))
    return np.diag(ms).astype(complex), up


def light(p):
    vacuum = np.eye(LEVELS)[0].astype(complex)
    push = lambda z: turn(1j * (z * bd - np.conj(z) * b))
    size = p.get("amplitude", 0)
    if p["probe"] == "fock":
        return np.eye(LEVELS)[p["photons"]].astype(complex)
    if p["probe"] == "squeezed":
        return push(size) @ turn(1j * p["squeeze"] / 2 * (b @ b - bd @ bd)) @ vacuum
    if p["probe"] == "cat":
        out = push(size) @ vacuum + {"even": 1, "odd": -1, "split": 1j}[p["sign"]] * (push(-size) @ vacuum)
        return out / np.linalg.norm(out)
    return push(size) @ vacuum


def atoms(p):
    Jz, up = spin(p["count"])
    Jy = (up - up.conj().T) / 2j
    top = np.eye(p["count"] + 1)[0].astype(complex)
    way = np.radians(p["azimuth"])
    one = lambda theta: np.exp(1j * way * p["count"] / 2) * turn(Jz, way) @ turn(Jy, np.radians(theta)) @ top
    out = one(p["tilt"]) + np.exp(1j * np.radians(p["relative"])) * one(180 - p["tilt"])
    return out / np.linalg.norm(out)


def numbers(q):
    """⟨q|k⟩ for each level k."""
    out = [np.exp(-q * q / 2) / pi**0.25, sqrt(2) * q * np.exp(-q * q / 2) / pi**0.25]
    for i in range(2, LEVELS):
        out.append(sqrt(2 / i) * q * out[-1] - sqrt((i - 1) / i) * out[-2])
    return np.array(out)


READ = [-1.3, 0.4, 2.1]
PLACES = [(0.5, 0.3), (-1.0, 1.5), (2.0, -0.5)]


def whole(p):
    Jz, up = spin(p["count"])
    Jx = (up + up.conj().T) / 2
    H = {"phase": -np.kron(Jz, bd @ b), "across": -np.kron(Jx, bd @ b), "push": -np.kron(Jz, X), "swap": np.kron(up, b) + np.kron(up.conj().T, bd)}[p["coupling"]]
    C = (turn(H, p["phase"]) @ np.kron(atoms(p), light(p))).reshape(p["count"] + 1, LEVELS)
    if p["detector"] == "count":
        rows = np.eye(LEVELS)[:, [1, 2, 4]]
    else:
        rows = np.exp(-1j * np.radians(p["angle"]) * np.arange(LEVELS))[:, None] * numbers(np.array(READ))
    out = C @ rows
    density = (np.abs(out) ** 2).sum(0)
    kept = [np.outer(out[:, i], out[:, i].conj()) / density[i] if density[i] > 1e-9 else None for i in range(3)]
    rho = C.T @ C.conj()
    parity = np.diag((-1.0) ** np.arange(LEVELS))
    maps = []
    for x_, y_ in PLACES:  # W from the parity about a place
        D = turn(1j * ((x_ + 1j * y_) * bd - (x_ - 1j * y_) * b) / sqrt(2))
        maps.append((np.trace(rho @ D @ parity @ D.conj().T) / pi).real)
    return density, C @ C.conj().T, kept, maps


base = dict(count=5, preparation="cat", tilt=50, azimuth=30, relative=70, shift="keep", detector="quadrature", angle=90, phase=0.23)
lights = [dict(probe="coherent", amplitude=1.3), dict(probe="fock", photons=3), dict(probe="cat", amplitude=1.1, sign="split"), dict(probe="squeezed", amplitude=0.8, squeeze=0.5)]
cases = [{**base, "coupling": c, **l, **d} for c in ("phase", "push", "across", "swap") for l in lights for d in ({"angle": 35}, {}, {"detector": "count"})]
script = """
import { readFileSync } from "node:fs";
import { Meter, atoms, matrixOf } from "%s";
const cases = JSON.parse(readFileSync(0, "utf8"));
const flat = (rho) => [[...rho.re], [...rho.im]];
console.log(JSON.stringify(cases.map((p) => {
  const meter = new Meter(p);
  const pulse = meter.send(atoms(p));
  const at = p.detector === "count" ? [1, 2, 4] : %s.map((q) => meter.outcomes.findIndex((v) => Math.abs(v - q) < 1e-9));
  const map = pulse.lightMap(5, 101);
  return [at.map((i) => pulse.density[i]), flat(pulse.atoms()), at.map((i) => flat(matrixOf(pulse.after(i)))), %s.map(([x, y]) => map[Math.round(10 * y + 50) * 101 + Math.round(10 * x + 50)])];
})));
""" % ((Path(__file__).resolve().parents[2] / "demos/parts/meter.js").as_uri(), json.dumps(READ), json.dumps(PLACES))
lab = json.loads(subprocess.run(["node", "--input-type=module", "-e", script], input=json.dumps(cases), capture_output=True, text=True, check=True).stdout)
worst = np.zeros(4)
for p, (density, rho, kept, maps) in zip(cases, lab):
    D, A, B, W = whole(p)
    full = lambda parts: (np.array(parts[0]) + 1j * np.array(parts[1])).reshape(A.shape)
    posts = max(np.abs(full(kept[i]) - B[i]).max() for i in range(3) if B[i] is not None) if any(x is not None for x in B) else 0
    worst = np.maximum(worst, [np.abs(D - density).max(), np.abs(A - full(rho)).max(), posts, np.abs(np.array(W) - maps).max()])
for what, off in zip(("the chances of a reading", "the atoms with the light left out", "the atoms after a reading", "the light's Wigner function with the atoms left out"), worst):
    near(f"{what}, in {len(cases)} pulses of four couplings, four lights and three detectors", off, 0, 2e-6)

# --- an exchange, and what a weak pulse tells -----------------------------------------------------------------------------------------------
Jz, up = spin(7)
H = np.kron(up, b) + np.kron(up.conj().T, bd)
count = np.kron(Jz, np.eye(LEVELS)) + np.kron(np.eye(8), bd @ b)
near("an exchange keeps Jz + b†b, on a cut list of levels too", H @ count, count @ H, 1e-12)
assert np.abs(np.linalg.eigvalsh(H)).max() <= 2 * up.real.max() * sqrt(LEVELS)
probes = lights + [dict(probe="squeezed", amplitude=0, squeeze=0.9), dict(probe="cat", amplitude=1.7, sign="even"), dict(probe="fock", photons=1)]
asked = [{"coupling": c, "count": 4, "phase": 0.01, "angle": angle, **l} for c in ("phase", "push") for l in probes for angle in range(0, 180, 15)]
script = """
import { readFileSync } from "node:fs";
import { lightOf, weakly } from "%s";
console.log(JSON.stringify(JSON.parse(readFileSync(0, "utf8")).map((p) => {
  const { gain, variance, back } = weakly(p, lightOf(p), p.angle * Math.PI / 180);
  return [gain[0] ** 2 / variance, back];
})));
""" % (Path(__file__).resolve().parents[2] / "demos/parts/meter.js").as_uri()
told, back = np.array(json.loads(subprocess.run(["node", "--input-type=module", "-e", script], input=json.dumps(asked), capture_output=True, text=True, check=True).stdout)).T
near(f"a weak pulse never tells more than it disturbs, in {len(asked)} mixtures of light, coupling and angle", np.maximum(told / back.clip(1e-12) - 1, 0), 0, 1e-6)
best = [i for i, p in enumerate(asked) if p["probe"] == "coherent" and p["coupling"] == "phase" and p["angle"] == 90][0]
near("and coherent light that is read along y tells all of it", told[best] / back[best], 1, 1e-6)

# --- from a reading to an estimate, and what it does to the atoms ----------------------------------------------------------------------------
V, S, M, Je, m_ = sp.symbols("V sigma2 M Je m", positive=True)
prior, window = -((m_ - M) ** 2) / (2 * V), -((Je - m_) ** 2) / (2 * S)  # exponents
r2 = V / (V + S)
after = -((m_ - M - r2 * (Je - M)) ** 2) / (2 * (1 - r2) * V)
check("a reading moves the mean by r² of the way and leaves 1 − r² of the variance", sp.diff(prior + window - after, m_))
al, ph, y_ = sp.symbols("alpha varphi y", positive=True)
estimate, noise = y_ / (sp.sqrt(2) * al * ph), 1 / (2 * al * ph)
check("for coherent light the window is Jₑₛₜ = y/(√2 αφ) give or take 1/(2αφ)", (y_ - sp.sqrt(2) * al * ph * m_) ** 2 - (estimate - m_) ** 2 / (2 * noise**2))
check("the line is off by φ²m³/6 at first", sp.series(m_ - sin(ph * m_) / ph, ph, 0, 4).removeO() - ph**2 * m_**3 / 6)
check("m and π/φ − m have the same mean reading", sp.expand_trig(sin(sp.expand(ph * (sp.pi / ph - m_)))) - sin(ph * m_))

Ve = V + S
check("Var(Jz − Jₑₛₜ) = V + Vₑₛₜ − 2r√(V Vₑₛₜ) is the light's own σ² = (1 − r²) Vₑₛₜ for a straight line", V + Ve - 2 * sp.sqrt(r2) * sp.sqrt(V * Ve) - S, (1 - r2) * Ve - S)

# --- the fastest way to a Fock state -------------------------------------------------------------------------------------------------------------
gauss = lambda q, mid, var: exp(-((q - mid) ** 2) / (2 * var)) / sp.sqrt(2 * sp.pi * var)
entropy = lambda var: sp.integrate(sp.expand_log(-gauss(y, 0, var) * log(gauss(y, 0, var)), force=True).expand(), (y, -oo, oo)) / log(2)
check("a Gaussian of variance v has the entropy ½ log₂(2πe v)", sp.expand_log(entropy(v) - log(2 * sp.pi * sp.E * v, 2) / 2, force=True))
check("so a pulse tells ½ log₂(1 + V/σ²) = −½ log₂(1 − r²) bits", sp.expand_log(log(Ve / S, 2) / 2 + log(1 - r2, 2) / 2, force=True))
check("and its strength is r/√(1 − r²) over 2αΔJz", (al * ph * 2 * sp.sqrt(V)) ** 2 - (r2 / (1 - r2)).subs(S, noise**2))
# The whole sine instead of a straight line, for Gaussian P(m) of variance V read where the mean reading is steepest: the correlation has a top, and with it a best strength
u_ = sp.Symbol("u", positive=True)  # φ²V
bell = lambda f_: sp.integrate(sp.expand(gauss(m_, 0, V) * f_.rewrite(exp)), (m_, -oo, oo))
mq, qq = sp.sqrt(2) * al * bell(m_ * sin(ph * m_)), R(1, 2) + 2 * al**2 * bell(sin(ph * m_) ** 2)
check("past the straight line r² = 4α²u e^(−u)/(1 + 2α²(1 − e^(−2u))) with u = φ²V", sp.simplify((mq**2 / (V * qq)).subs(ph, sp.sqrt(u_ / V)).rewrite(exp) - 4 * al**2 * u_ * exp(-u_) / (1 + 2 * al**2 * (1 - exp(-2 * u_)))))
check("coherent light reads with a variance of ½ + 2α² at most, so no pulse tells more than ½ log₂(1 + 4α²)", (R(1, 2) + 2 * al**2) / R(1, 2) - (1 + 4 * al**2))
c1, c2 = sp.symbols("c1 c2", real=True)
check("two Gaussians at a distance d overlap by e^(−d²/(8v)): ∫√(p₁p₂)", sp.integrate(sp.sqrt(1 / (sp.pi)) * exp(-((y - c1) ** 2 + (y - c2) ** 2) / 2), (y, -oo, oo)) - exp(-((c1 - c2) ** 2) / 4))
d = 2 * sp.sqrt(2) * al * sin(ph / 2)  # how far apart neighbours leave the middle of the light
check("which for neighbours is |⟨u_a|u_b⟩| = e^(−2α² sin²(φ/2)), the least for any detector", d**2 / 4 - 2 * al**2 * sin(ph / 2) ** 2, sp.expand_trig(sp.expand(al**2 * (1 - cos(ph)))) - sp.expand(2 * al**2 * sin(ph / 2) ** 2).rewrite(cos).subs(cos(ph / 2) ** 2, (1 + cos(ph)) / 2).subs(sin(ph / 2) ** 2, (1 - cos(ph)) / 2))

# The same by brute force: the information of whole pulses from P(m, q), and the doubt between two splits before and after
rng = np.random.default_rng(3)
q = np.arange(-9, 9, 0.02)
m20 = np.arange(10, -11, -1)
bits = lambda p: -(p[p > 1e-300] * np.log2(p[p > 1e-300])).sum()
worst = [0, 9.0, 0]
for _ in range(400):
    P = rng.dirichlet(np.full(21, rng.choice([0.1, 1, 10])))
    amp, phi, angle = rng.uniform(0.3, 3.5), np.exp(rng.uniform(-6, 0.47)), rng.uniform(0, pi)
    given_ = np.exp(-((q[None] - sqrt(2) * amp * np.cos(phi * m20 - angle)[:, None]) ** 2)) / sqrt(pi)
    both = P[:, None] * given_ * 0.02
    readings = both.sum(0)
    told_ = bits(readings) - (P * [bits(g * 0.02) for g in given_]).sum()
    worst[0] = max(worst[0], told_ - 0.5 * np.log2(1 + 4 * amp**2))
    after_ = both / np.where(readings > 1e-300, readings, 1)
    worst[2] = max(worst[2], abs((readings * [bits(c) for c in after_.T]).sum() - bits(P) + told_))
    i, j = rng.choice(21, 2, replace=False)
    left = (readings * np.sqrt(after_[i] * after_[j])).sum() / sqrt(P[i] * P[j])
    worst[1] = min(worst[1], left / exp(-2 * amp**2 * np.sin(phi * (i - j) / 2) ** 2))
near("in 400 pulses at random none tells more than the bound", max(worst[0], 0), 0, 1e-12)
near("what a pulse tells is what the doubt about the split falls by on average", worst[2], 0, 1e-6)
near("and √(P_a P_b) never falls on average by more than the overlap of the light", max(1 - float(worst[1]), 0), 0, 1e-6)

# --- light that is not Gaussian ------------------------------------------------------------------------------------------------------------------
for photons in range(4):
    u = sp.hermite(photons, y) * exp(-(y**2) / 2) / sp.sqrt(sp.sqrt(sp.pi) * 2**photons * sp.factorial(photons))
    shape = sp.integrate(sp.expand(4 * sp.diff(u, y) ** 2), (y, -oo, oo))
    spread = sp.integrate(sp.expand(y**2 * u**2), (y, -oo, oo))
    check(f"with {photons} photons a push shows (2n + 1)² = {(2 * photons + 1) ** 2} times as well in the shape of the readings as in their mean", shape - (4 * photons + 2), shape * spread - (2 * photons + 1) ** 2)

# --- what a push and an exchange are -------------------------------------------------------------------------------------------------------------
big = np.diag(np.sqrt(np.arange(1, 90)), 1).astype(complex)
shift = grown(1.3 * (big.conj().T - big), 14)
moved = (shift.conj().T @ big.conj().T @ big @ shift)[:30, :30]
x_ = (big + big.conj().T) / sqrt(2)
near("b†b seen from a bright mean α is α² + √2 α x + b†b", moved, (1.3**2 * np.eye(90) + sqrt(2) * 1.3 * x_ + big.conj().T @ big)[:30, :30], 1e-9)
Jz40, up40 = spin(40)
few = np.diag(np.sqrt(np.arange(1, 12)), 1)
swap = lambda phi: turn(np.kron(up40, few) + np.kron(up40.conj().T, few.T), phi)
start = np.zeros((41, 12)); start[40, 1] = 1  # all on the right, one photon
got = (swap(pi / 2 / sqrt(40)) @ start.reshape(-1)).reshape(41, 12)
near("with all atoms on the right one photon and one atom trade places at √N φ = π/2", abs(got[39, 0]) ** 2, 1, 1e-12)
start = np.zeros((41, 12)); start[0, 0] = 1  # all on the left, no light
got = (swap(0.3 / sqrt(40)) @ start.reshape(-1)).reshape(41, 12)
near("with all on the left, photons come out of nothing as sinh²(√N φ), but for a share of 1/N", (abs(got) ** 2 @ np.arange(12)).sum() / np.sinh(0.3) ** 2, 1, 1 / 40)

# --- atoms that tunnel and repel, mixtures, and what purifies them ----------------------------------------------------------------------------
N = 4
nl, nr = np.diag(np.arange(N, -1.0, -1)), np.diag(np.arange(0, N + 1.0))
hop = np.diag([sqrt((N - i) * (i + 1)) for i in range(N)], 1)  # a_L† a_R on |N − i, i⟩
Z, X, Y = (nl - nr) / 2, (hop + hop.T) / 2, (hop - hop.T) / 2j
near("χ(n_L² + n_R²)/2 + K(a_L†a_R + a_R†a_L) is χJz² + 2K Jx + χN²/4", 0.7 * (nl @ nl + nr @ nr) / 2 + 0.3 * (hop + hop.T), 0.7 * Z @ Z + 0.6 * X + 0.7 * N**2 / 4 * np.eye(N + 1), 1e-12)
rng = np.random.default_rng(1)
raw = rng.normal(size=(5, 3)) + 1j * rng.normal(size=(5, 3))
rho0 = raw @ raw.conj().T
rho0 /= np.trace(rho0).real
dJ = Z - np.trace(rho0 @ Z).real * np.eye(5)
ms = np.diag(Z)
for eta in (1, 0.35):
    drift = Z @ rho0 @ Z - (Z @ Z @ rho0 + rho0 @ Z @ Z) / 2
    kick = sqrt(eta) * (dJ @ rho0 + rho0 @ dJ)
    ito = 2 * np.trace(rho0 @ drift) + np.trace(kick @ kick)  # d Tr ρ² = 2 Tr ρ dρ + Tr dρ dρ, on average and for κ = 1
    near(f"the mean purity grows by what is learnt less what is lost, η = {eta}", ito, 4 * eta * np.trace(rho0 @ dJ @ rho0 @ dJ) - (1 - eta) * ((ms[:, None] - ms) ** 2 * np.abs(rho0) ** 2).sum(), 1e-12)
pure = np.outer(raw[:, 0], raw[:, 0].conj()) / (np.abs(raw[:, 0]) ** 2).sum()
near("and pure atoms have nothing to learn", np.trace(pure @ (Z - np.trace(pure @ Z) * np.eye(5)) @ pure @ (Z - np.trace(pure @ Z) * np.eye(5))), 0, 1e-12)

moves = dict(runMode="pulses", count=N, amplitude=1.5, squeeze=0.7, probe="coherent", photons=1, sign="even", left=0, relative=0, motion="on", tunnel=1.3, repulsion=-2.4, course="held", tunnelEnd=0, repulsionEnd=0,
             tilt=60, azimuth=35, mixed=40, phase=0.4, detector="quadrature", sending="train", pulses=40, rate=1.5, applies="replay", flight="shown", angle=90)
asked = [{**moves, "preparation": a, "shift": s_, "coupling": c, "interaction": c, "efficiency": e, "runMode": mode}
         for a in ("spin", "mixed") for s_ in ("keep", "cancel") for c in ("phase", "across") for mode, e in (("pulses", 1), ("continuous", 1), ("continuous", 0.6))]
script = """
import { readFileSync } from "node:fs";
import { Current, Pulses } from "%s";
const lucky = () => { let a = 0.37; return () => (a = (a * 997.13 + 0.311) %% 1); };
console.log(JSON.stringify(JSON.parse(readFileSync(0, "utf8")).map((p) => {
  if (p.runMode === "pulses") {
    const run = new Pulses(p, { random: lucky() });
    run.seek(6);
    return { y: run.frame().record.map((r) => r.reading), seen: run.frame().record.map((r) => [r.was.z.mean, r.was.x.mean, r.is.z.mean, r.is.x.mean, r.is.purity]) };
  }
  const run = new Current(p, { random: lucky() });
  run.seek(1);
  const { lines } = run.frame();
  return { z: [...lines.current].map((v) => v / Math.sqrt(p.pulses)), exact: [...lines.exact], limit: [...lines.limit], phase: run.own.phase, u: run.u, back: run.back, turn: run.weak.turn, variance: run.variance };
})));
""" % (Path(__file__).resolve().parents[2] / "demos/parts/meter-run.js").as_uri()
runs = json.loads(subprocess.run(["node", "--input-type=module", "-e", script], input=json.dumps(asked), capture_output=True, text=True, check=True).stdout)
amplitude = lambda y, beta: pi**-0.25 * np.exp(-((y - sqrt(2) * beta.imag) ** 2) / 2 - 1j * sqrt(2) * beta.real * y + 1j * beta.real * beta.imag)  # ⟨y|β⟩
worst = np.zeros(3)
for p, got in zip(asked, runs):
    top = turn(Z, np.radians(p["azimuth"])) @ turn(Y, np.radians(p["tilt"]))[:, 0]
    share = p["mixed"] / 100 if p["preparation"] == "mixed" else 0
    rho = (1 - share) * np.outer(top, top.conj()) + share * np.eye(5) / 5
    J = X if p["coupling"] == "across" else Z
    w, basis = np.linalg.eigh(J)
    of = lambda f: basis @ np.diag(f(np.round(2 * w) / 2)) @ basis.conj().T
    H = p["repulsion"] / N * Z @ Z + p["tunnel"] * X
    keep = p["shift"] == "keep"
    mean = lambda rho, A: np.trace(rho @ A).real
    if p["runMode"] == "pulses":
        U = turn(H)
        for k, y in enumerate(got["y"]):
            if k:
                rho = U @ rho @ U.conj().T
            told = [mean(rho, Z), mean(rho, X)]
            K = of(lambda m: amplitude(y, 1.5 * np.exp(0.4j * m)) * (1 if keep else np.exp(-1j * 1.5**2 * 0.4 * m)))
            rho = K @ rho @ K.conj().T
            rho /= np.trace(rho).real
            worst[0] = max(worst[0], np.abs(np.array([*told, mean(rho, Z), mean(rho, X), np.trace(rho @ rho).real]) - got["seen"][k]).max())
        continue
    n = p["pulses"]
    U, one = turn(H, 1 / n / 2), np.eye(5)
    u, sigma = complex(*got["u"]), rho
    fade = max(got["back"] - abs(u) ** 2, 0)
    for k, z in enumerate(got["z"]):
        if p["efficiency"] == 1:
            K = U @ of(lambda m: amplitude(z * sqrt(got["variance"]), 1.5 * np.exp(1j * got["phase"] * m)) * (1 if keep else np.exp(-1j * got["turn"] * m))) @ U
            rho = K @ rho @ K.conj().T
            rho /= np.trace(rho).real
            worst[1] = max(worst[1], abs(mean(rho, J) - got["exact"][k]))
        G = u * z * J - u.real * u * J @ J - 1j * H / n + (1j * got["turn"] * J if keep else 0)
        whole_ = np.kron(G, one) + np.kron(one, G.conj()) + fade * (np.kron(J, J.T) - np.kron(J @ J, one) / 2 - np.kron(one, (J @ J).T) / 2)
        sigma = (grown(whole_) @ sigma.reshape(-1)).reshape(5, 5)
        sigma /= np.trace(sigma).real
        worst[2] = max(worst[2], abs(mean(sigma, J) - got["limit"][k]))
near("pulses with motion between them, pure and mixed atoms, two couplings and both light shifts", worst[0], 0, 1e-7)
near("a run of 40 pulses, each in the middle of its share of the motion", worst[1], 0, 1e-9)
near("the limit with motion, against the exponential of its whole generator for each share", worst[2], 0, 1e-2)

# --- squeezing, and the kick that pays for it -------------------------------------------------------------------------------------------------
# While sin φm is φm, P(m) = |c_m|² with the variance N/4 is narrowed by the reading, and the phase per split is spread by the photons' own number.
count = sp.Symbol("N", positive=True)
narrowed = 1 / (4 / count + 4 * a**2 * f**2)
check("a reading leaves (ΔJz)² = (N/4)/(1 + Nα²φ²)", narrowed - count / 4 / (1 + count * a**2 * f**2))
check("and with N/4 + (N/2)²(αφ)² for (ΔJy)² the product is (N/4)²", narrowed * (count / 4 + count**2 / 4 * a**2 * f**2) - (count / 4) ** 2)

script = """
import { readFileSync } from "node:fs";
import demo from "%s/quantum-measurement.js";
import { Pulses } from "%s/parts/meter-run.js";
import { sideways } from "%s/parts/meter-guide.js";
import { settle } from "%s/kit/define.js";
import { randomFrom } from "%s/kit/run.js";
console.log(JSON.stringify(JSON.parse(readFileSync(0, "utf8")).map(([phase, seed]) => {
  const run = new Pulses(settle(demo, { applies: "next", flight: "instant", phase }), { random: randomFrom(seed) });
  run.seek(1);
  const { last, dicke } = run.frame();
  return [last.reading, last.spread, ...dicke.map(sideways)];
})));
""" % (((Path(__file__).resolve().parents[2] / "demos").as_uri(),) * 5)
asked = [(0.003, 2), (0.05, 12), (0.4, 1)]
found = json.loads(subprocess.run(["node", "--input-type=module", "-e", script], input=json.dumps(asked), capture_output=True, text=True, check=True).stdout)
Jz, up = spin(100)
Jx, Jy, ms = (up + up.conj().T) / 2, (up - up.conj().T) / 2j, np.diag(Jz).real
start = turn(Jy, pi / 2)[:, 0]
said = {}
for (phase, seed), (reading, *lab_) in zip(asked, found):
    def spreads(rho):
        mean = [np.trace(rho @ A).real for A in (Jx, Jy, Jz)]
        dz, dy = (sqrt(np.trace(rho @ A @ A).real - np.trace(rho @ A).real ** 2) for A in (Jz, Jy))
        return dz, dy, 100 * dz**2 / sum(v * v for v in mean), mean[0]
    apart = np.subtract.outer(ms, ms)
    turned = np.exp(-1j * 9 * phase * ms)  # the light shift, which the lab takes out
    before = np.outer(start, start.conj())
    mixed_ = before * np.exp(9 * (np.exp(1j * phase * apart) - 1)) * np.outer(turned, turned.conj())
    after = start * amplitude(reading, 3 * np.exp(1j * phase * ms)) * turned
    after /= np.linalg.norm(after)
    dz, dy, xi, length = spreads(np.outer(after, after.conj()))
    said[phase] = (dz, dy, xi, dz * dy, length / 2)
    near(f"ΔJz after a pulse of {phase} and ΔJy before, entangled and after, against matrices", lab_, [dz, spreads(before)[1], spreads(mixed_)[1], dy], 1e-6)
    near(f"Heisenberg's relation holds after a pulse of {phase}", max(length / 2 - dz * dy, 0), 0, 1e-9)
near("the guide's ΔJz, ΔJy, ξ², product and bound for 0.05", said[0.05], (2.82, 8.88, 0.32, 25.05, 24.78), 0.006)
near("the guide's ξ² for 0.4", said[0.4][2], 4.4, 0.05)
near("the formulas for 0.05", [5 / sqrt(1 + 100 * 9 * 0.05**2), 5 * sqrt(1 + 100 * 9 * 0.05**2)], (2.77, 9.01), 0.006)

print(f"{passed} checks passed")
