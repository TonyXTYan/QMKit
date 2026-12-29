"""What docs/measurement.md states, by routes that share nothing with the lab: `python3 tests/symbolic/measurement.py`.

First the formulas, with SymPy. Then whole pulses with dense matrices in number states, exponentiated by NumPy, against what demos/parts/meter.js gives through Node.
hbar is 1, x = (b + b†)/√2 and y = (b − b†)/(i√2).
"""
import json
import subprocess
from math import pi, sqrt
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

print(f"{passed} checks passed")
