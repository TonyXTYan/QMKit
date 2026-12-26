"""What docs/laser.md states, derived with SymPy, and then the lab's own numbers against these formulas: `python3 tests/symbolic/laser.py`.

The first part takes nothing from the lab. The second asks demos/parts/laser.js for numbers, for which it needs node. laser.wls beside this file works out the first part in the Wolfram Language.
"""
import json
import math
import pathlib
import subprocess

import numpy as np
import sympy as sp
from sympy import I, Rational as R, cos, exp, log, oo, pi, sin, sqrt

passed = 0


def check(what, *zero):
    global passed
    for z in zero:
        got = sp.simplify(sp.sympify(z))
        if got != 0:
            raise AssertionError(f"{what}: {got} is not 0")
    passed += 1
    print("ok ", what)


def near(what, *pairs, to=1e-9):
    """Numbers against numbers, as (got, expected), to a relative error."""
    global passed
    for got, want in pairs:
        if not abs(got - want) <= to * max(abs(want), 1e-300):
            raise AssertionError(f"{what}: {got} is not {want}")
    passed += 1
    print("ok ", what)


# --- a facet and a mirror outside are one mirror ----------------------------------------------------------------------------------
r, theta, x, y, t = sp.symbols("r theta x y t", positive=True)
z = sp.symbols("z")
n = sp.symbols("n", integer=True, nonnegative=True)
# From inside the facet reflects r, from outside -r, and through it both ways goes 1 - r^2. Light that comes back n + 1 times has been thrown out again n times.
q = sp.symbols("q")
bounces = r + (1 - r**2) * z * sp.summation(q**n, (n, 0, oo)).args[0][0].subs(q, -r * z)
whole = (r + z) / (1 + r * z)
check("all bounces between a facet and a mirror add up to (r + z)/(1 + r z)", bounces - whole)
part = z * sp.diff(whole, z) / whole
D = z * (1 - r**2) / ((r + z) * (1 + r * z))
check("and a small change of ln z changes ln of it by D = z(1 - r^2)/((r + z)(1 + r z)) as much", part - D)
a, b = sp.symbols("a b", real=True)
size = lambda w: sp.expand(w * w.subs(I, -I))
zz = a + I * b
check("what it lets out: 1 - |r'|^2 = (1 - r^2)(1 - |z|^2)/|1 + r z|^2", (size(1 + r * zz) - size(r + zz)) - (1 - r**2) * (1 - a**2 - b**2))

# --- a mode follows the chip F times as slowly ------------------------------------------------------------------------------------
# Phase of a round trip: 2 pi (nu - home) tau + arg r' - alpha (g - g0) L with g L = l L - ln(rl |r'|). ln r' moves by D (2 pi i tau_x + s) dnu, where s is the slope of ln|z|.
tau, taux, nu = sp.symbols("tau tau_x nu", positive=True)
alpha, s, c, p, m = sp.symbols("alpha s c p m", real=True)  # D = p + i m
step = sp.expand((p + I * m) * (2 * pi * I * taux + s))
turns, grows = step.coeff(I, 1), step.coeff(I, 0)
slope = 2 * pi * tau + turns + alpha * grows  # d phase/d nu
F = 1 + (taux * (p - alpha * m) + s / (2 * pi) * (m + alpha * p)) / tau
check("the phase of a round trip grows F times as fast with the frequency as in the chip alone", slope - 2 * pi * tau * F)
check("so a shift of the chip's own mode moves the laser by 1/F of it", (2 * pi * tau) / slope - 1 / F)
length = sp.expand((p + I * m) * I * 4 * pi * nu / c)
moved = -(length.coeff(I, 1) + alpha * length.coeff(I, 0)) / slope
check("and a longer way outside moves it by -(2 nu/c)(Re D - alpha Im D)/(tau F)", moved + 2 * nu / c * (p - alpha * m) / (tau * F))
# With strong light from outside, r -> 0, all of the outer way counts: D = 1.
check("a perfect coating gives D = 1, and F = 1 + tau_x/tau", D.subs(r, 0) - 1, F.subs({p: 1, m: 0, s: 0}) - 1 - taux / tau)

# --- how wide the line is ---------------------------------------------------------------------------------------------------------
S, rate = sp.symbols("S R", positive=True)
# One photon by chance, with any phase, in a field of S photons. It turns the field by sin/sqrt(S), and it changes S by 2 sqrt(S) cos; as S settles, the index turns the phase by -alpha/(2S) for each photon.
kick = sin(theta) / sqrt(S) - alpha / (2 * S) * 2 * sqrt(S) * cos(theta)
spread = sp.integrate(sp.expand(kick**2), (theta, 0, 2 * pi)) / (2 * pi)
check("photons by chance spread the phase by (1 + alpha^2)/(2 S) each", spread - (1 + alpha**2) / (2 * S))
w = sp.symbols("w", real=True)
g = sp.symbols("g", positive=True)
spectrum = sp.integrate(exp(-g * t / 2) * cos(w * t), (t, 0, oo), conds="none")
check("a phase whose square grows by g a second makes a Lorentz line of g/(2 pi) in Hz", spectrum.subs(w, g / 2) / spectrum.subs(w, 0) - R(1, 2), rate * spread / (2 * pi) - rate * (1 + alpha**2) / (4 * pi * S))
h, power, life, kout, k = sp.symbols("h P tau_c kappa_o kappa", positive=True)
inside = power / (h * nu * kout)
check("for a crystal, R = kappa: R/(4 pi S) = pi h nu dnu_c^2 (kappa_o/kappa)/P with dnu_c = kappa/(2 pi)", k / (4 * pi * inside) - pi * h * nu * (k / (2 * pi)) ** 2 * (kout / k) / power)

# --- lining up, the grating -------------------------------------------------------------------------------------------------------
lam, radius, angle, d = sp.symbols("lambda w alpha_t d", positive=True)
gauss = sp.integrate(exp(-2 * x**2 / radius**2) * cos(2 * pi * angle * x / lam), (x, -oo, oo)) / sp.integrate(exp(-2 * x**2 / radius**2), (x, -oo, oo))
check("a beam turned by an angle keeps exp(-(pi w angle/lambda)^2) of itself in line", gauss**2 - exp(-((pi * radius * angle / lam) ** 2)))
back = sp.asin(lam / d - sin(theta))  # sin(in) + sin(out) = lambda/d
check("a grating sends the colour 2 d sin(theta) straight back", sp.sin(back).subs(lam, 2 * d * sin(theta)) - sin(theta))
fan = sp.diff(back, lam).subs(lam, 2 * d * sin(theta)).subs(sqrt(1 - sin(theta) ** 2), cos(theta))
check("and turns another by d lambda/(d cos theta), so lambda d cos(theta)/(pi w) away 1/e comes back", fan - 1 / (d * cos(theta)), (pi * radius / lam * fan * lam * d * cos(theta) / (pi * radius)) - 1)

# --- a beam between two mirrors ---------------------------------------------------------------------------------------------------
L, R1, R2, at = sp.symbols("L R1 R2 z0", positive=True)
free = lambda l: sp.Matrix([[1, l], [0, 1]])
bounce = lambda rr: sp.Matrix([[1, 0], [-2 / rr, 1]])
g1, g2 = 1 - L / R1, 1 - L / R2
first = bounce(R1) * free(L) * bounce(R2) * free(L)  # from just after the first mirror
first = first.applyfunc(sp.simplify)
half = sp.simplify(first.trace() / 2)
check("half the trace of a round trip is 2 g1 g2 - 1, so light stays for 0 < g1 g2 < 1", half - (2 * g1 * g2 - 1), first.det() - 1)
# A beam that comes back to itself has 1/q = (D - A)/2B -+ i sqrt(1 - half^2)/|B|, and 1/q = 1/R - i lambda/(pi w^2).
A, B, CC, DD, Q = sp.symbols("A B C D Q")
own = ((DD - A) / 2 + I * sqrt(1 - ((A + DD) / 2) ** 2)) / B
check("1/q = ((D - A)/2 -+ i sqrt(1 - (A + D)^2/4))/B comes back to itself", ((CC + DD * own) - own * (A + B * own)).subs(CC, (A * DD - 1) / B))
w4 = lambda matrix: (lam / pi) ** 2 * matrix[0, 1] ** 2 / (1 - half**2)  # the radius to the fourth power
other = bounce(R2) * free(L) * bounce(R1) * free(L)
check("the beam's radii on the mirrors: w1^4 = (lambda L/pi)^2 g2/(g1(1 - g1 g2)), and w2 with 1 and 2 changed over",
      w4(first) - (lam * L / pi) ** 2 * g2 / (g1 * (1 - g1 * g2)), w4(other) - (lam * L / pi) ** 2 * g1 / (g2 * (1 - g1 * g2)))
inside_at = free(at) * bounce(R1) * free(L) * bounce(R2) * free(L - at)
sq = w4(inside_at)
rayleigh = L**2 * g1 * g2 * (1 - g1 * g2) / (g1 + g2 - 2 * g1 * g2) ** 2
waist_at = L * g2 * (1 - g1) / (g1 + g2 - 2 * g1 * g2)
check("and anywhere between them w^2 = (lambda/pi)(z_R + (z - z_waist)^2/z_R)", sq - (lam / pi) ** 2 * (rayleigh + (at - waist_at) ** 2) ** 2 / rayleigh)
t1, t2 = sp.symbols("t1 t2", real=True)
# The mirrors' centres of curvature stand at R1 and L - R2, and turning a mirror moves its centre sideways by R times the angle.
line = lambda zz: R1 * t1 + (zz - R1) * (R2 * t2 - R1 * t1) / (L - R2 - R1)
far = L / (1 - g1 * g2)
check("turned mirrors: the light runs along the line through both centres of curvature, x1 = L(g2 t1 + t2)/(1 - g1 g2)", line(0) - far * (g2 * t1 + t2), line(L) - far * (t1 + g1 * t2))
# The same as a ray that comes back to itself. A mirror turned by t throws a ray 2t further round.
ray = sp.Matrix([line(0), (line(L) - line(0)) / L])
there = bounce(R2) * (free(L) * ray) + sp.Matrix([0, 2 * t2])
again = bounce(R1) * (free(L) * there) + sp.Matrix([0, 2 * t1])
check("and that ray does come back to itself", *(again - ray))

# --- pump, beam and crystal -------------------------------------------------------------------------------------------------------
N, W, sig, siga, inten, pumped, life2 = sp.symbols("N2 W sigma sigma_a Phi R_p tau_2", positive=True)
N0 = sp.symbols("N0", positive=True)
upper = sp.solve(pumped - N / life2 - (sig * N - siga * N0) * inten, N)[0]
check("the gain of a crystal that takes its own light: (sigma R tau - sigma_a N0)/(1 + sigma tau Phi), pump and own loss saturate alike",
      sig * upper - siga * N0 - (sig * pumped * life2 - siga * N0) / (1 + sig * life2 * inten))
wm, wp, u, SS, rho = sp.symbols("w_m w_p u S rho", positive=True)
beam = 2 / (pi * wm**2) * exp(-2 * rho**2 / wm**2)
pump = 2 / (pi * wp**2) * exp(-2 * rho**2 / wp**2)
to_u = {rho: wm * sqrt(-log(u) / 2)}
ratio = wm**2 / wp**2
density = (beam * pump / (1 + SS * exp(-2 * rho**2 / wm**2)) * 2 * pi * rho).subs(to_u) * sp.diff(to_u[rho], u) * -1  # u runs from 1 down to 0
check("a beam and a pumped spot: the gain has 2/(pi w^2) a int u^a/(1 + S u) du with a = (w/w_p)^2", sp.simplify(sp.powsimp(sp.expand_log(sp.log(sp.simplify(density / (2 / (pi * wm**2) * ratio * u**ratio / (1 + SS * u)))), force=True))))
aa = sp.symbols("a", positive=True)
check("a weak beam finds a/(1 + a) of it, that is 2/(pi(w^2 + w_p^2))", aa * sp.integrate(u**aa, (u, 0, 1)) - aa / (1 + aa), 2 / (pi * wm**2) * ratio / (1 + ratio) - 2 / (pi * (wm**2 + wp**2)))
check("what an evenly filled crystal takes falls as ln(1 + S)/S", sp.integrate(1 / (1 + SS * u), (u, 0, 1)) - log(1 + SS) / SS)
shift = sp.symbols("delta", positive=True)
along = sp.integrate(exp(-2 * x**2 / wm**2 - 2 * (x - shift) ** 2 / wp**2), (x, -oo, oo)) / sp.integrate(exp(-2 * x**2 / wm**2 - 2 * x**2 / wp**2), (x, -oo, oo))
check("beside the pumped spot it finds exp(-2 delta^2/(w^2 + w_p^2)) as much", sp.together(sp.expand_log(log(sp.simplify(along)), force=True) + 2 * shift**2 / (wm**2 + wp**2)))
# A beam much wider than the pumped spot meets the same strength everywhere: S = r - 1, and the power is a straight line.
loss, out, pp, pth, hp, made = sp.symbols("loss T P_p P_th h_p eta", positive=True)
passing = lambda watts, sat: sig * life2 * made * watts * 2 / (hp * pi * wm**2) / (1 + sat)
start = sp.solve(2 * passing(pth, 0) - loss, pth)[0]
strong = sp.solve(2 * passing(pp, SS) - loss, SS)[0]
line_out = strong * (h * nu / (sig * life2)) * pi * wm**2 / 4 * out
check("a wide beam: P = eta (T/loss)(h nu/h_p)(P_p - P_th)", strong - (pp / start - 1), line_out - made * out / loss * h * nu / hp * (pp - start))

# --- switching on -----------------------------------------------------------------------------------------------------------------
rr, steep, tc, xx, ss, ev = sp.symbols("r_p b tau_l X Y ev", positive=True)
gain_ = 1 + steep * (xx - 1)
fx, fs = (rr - xx - gain_ * ss) / life2, ss * (gain_ - 1) / tc
rest = {xx: 1, ss: rr - 1}
check("the light settles at r - 1 with the excitation of threshold", fx.subs(rest), fs.subs(rest))
swing = sp.Matrix([fx, fs]).jacobian([xx, ss]).subs(rest)
damp = (1 + steep * (rr - 1)) / (2 * life2)
omega2 = steep * (rr - 1) / (life2 * tc) - damp**2
lamb = sp.symbols("l")
check("small swings go as exp(-g t) cos(omega t), g = (1 + b(r - 1))/2 tau, omega^2 = b(r - 1)/(tau tau_l) - g^2", sp.expand((lamb * sp.eye(2) - swing).det() - ((lamb + damp) ** 2 + omega2)))

# --- pulses -----------------------------------------------------------------------------------------------------------------------
yy, gg = sp.symbols("y g", positive=True)
burst = life2 / (steep * tc) * (gg - yy - log(gg / yy))
check("a giant pulse: s goes with the gain as the rate equations without a pump say", sp.diff(burst, yy) - ((yy - 1) / tc) / (-steep * yy / life2), burst.subs(yy, gg))
tt, TT, be, Dg, D2 = sp.symbols("t T beta D_g D_2", real=True)
arch = exp((1 + I * be) * log(1 / sp.cosh(tt / TT)))
bends = sp.simplify(sp.diff(arch, tt, 2) / arch)
wanted = ((1 + I * be) ** 2 - (1 + I * be) * (2 + I * be) / sp.cosh(tt / TT) ** 2) / TT**2
check("sech^(1 + i beta) bends by ((1 + i beta)^2 - (1 + i beta)(2 + i beta) sech^2)/T^2", (bends - wanted).rewrite(exp))
cc = sp.symbols("c", real=True)
for sign in (1, -1):
    root = -R(3, 2) * cc + sign * sqrt(R(9, 4) * cc**2 + 2)
    check("a root for the chirp has the angle asked for", sp.expand((2 - root**2) - 3 * cc * root))
wave = sp.symbols("omega", positive=True)
gamma2 = lambda x: sp.pi / sp.cosh(sp.pi * x)  # |Gamma(1/2 + ix)|^2
check("the spectrum |Gamma(1/2 + i(b + w)/2) Gamma(1/2 + i(b - w)/2)|^2 goes as 1/(cosh pi w + cosh pi b)",
      (gamma2((be + wave) / 2) * gamma2((be - wave) / 2) * (sp.cosh(pi * wave) + sp.cosh(pi * be)) - 2 * pi**2).rewrite(exp))
lam3 = sp.symbols("lambda", positive=True)
index = sp.Function("n")(lam3)
check("group index less index is -lambda dn/dlambda", (index - lam3 * sp.diff(index, lam3)) - index + lam3 * sp.diff(index, lam3))

# --- a fibre amplifier ------------------------------------------------------------------------------------------------------------
sa, se, gam, ions, area, zc, wide = sp.symbols("sigma_a sigma_e Gamma rho_i A_c z_c dnu", positive=True)
xz = sp.Function("X")(zc)
Phi = sp.Function("Phi")(zc)
gain_here = gam * ions * ((se + sa) * xz - sa)
grown = sp.Integral(gain_here, (zc, 0, L))
mean = sp.symbols("Xm", positive=True)
check("ln G depends only on the mean excitation", sp.expand(grown.doit() - (gam * ions * L * ((se + sa) * mean - sa)).subs(mean, sp.Integral(xz, (zc, 0, L)) / L)))
# An excited ion ends in a photon in the beam, or not at all after its life. Per length: rho A X/tau = -(dPhi_pump + dPhi_seed + ...)/dz.
trans = gam * ions * area * (sa * (1 - xz) - se * xz) * Phi / area
check("photons that the beam loses are ions that get excited", trans + gain_here * Phi)
born = 2 * wide * gam * ions * se * mean  # two polarisations, one photon for each state and second
gg = sp.symbols("G_l", positive=True)
photons = sp.dsolve(sp.Eq(Phi.diff(zc), gg * Phi + born), Phi, ics={Phi.subs(zc, 0): 0}).rhs.subs(zc, L)
check("light by chance from an even fibre: 2 dnu Gamma rho sigma_e X L (G - 1)/ln G photons a second", photons - born * L * (exp(gg * L) - 1) / (gg * L))
check("which is 2 n_sp dnu (G - 1), n_sp = sigma_e X/((sigma_e + sigma_a)X - sigma_a)",
      (photons - 2 * wide * se * mean / ((se + sa) * mean - sa) * (exp(gg * L) - 1)).subs(gg, gam * ions * ((se + sa) * mean - sa)))
core = sp.symbols("r_c", positive=True)
inner = 1 - exp(-2 * core**2 / wm**2)
check("a Gaussian beam with the share Gamma in a core of area A has pi w^2 = 2A/ln(1/(1 - Gamma))", pi * wm**2 - 2 * pi * core**2 / log(1 / sp.simplify(1 - inner)))
check("the length over which the light is as strong as at the end: (1 - 1/G) L/ln G", sp.integrate(exp(gg * (zc - L)), (zc, 0, L)) - (1 - exp(-gg * L)) / gg)
print(f"{passed} derived")

# --- the lab's own numbers --------------------------------------------------------------------------------------------------------
ask = r"""
import { chipLaser, compound, tilted, littrow, gratingWidth, cavityMode, wander, shared, evenly, crystalLaser, smeared, switchOn, swings, fibre, ytterbium, CHIPS, CRYSTALS, C, H, Q } from "./demos/parts/laser.js";
const ecdl = { gain: "diode", current: 0.08, temp: 25, lens: true, filter: false, end: "grating", reflect: 0.2, tilt: 0, length: 0.015, piezo: 0, tune: 780.241, beam: 1.1e-3, couple: 0.5, lines: 1.8e6, pass: 0.3, alpha: 4, spread: 2 };
const sieve = { ...ecdl, gain: "coated", end: "eye", filter: true, length: 0.07, reflect: 0.3 };
const chip = { ...ecdl, gain: "chip", current: 0.195, tune: 1083.331, length: 0.025, reflect: 0.8, lines: 1.2e6, beam: 1.5e-3 };
const move = (p, key, by) => { const [a, b] = [-by, by].map((d) => chipLaser({ ...p, [key]: p[key] + d }).nu); return (b - a) / 2 / by; };
const yag = { gain: "ndyag", pump: 5, spot: 200e-6, length: 0.1, piezo: 0, curve1: Infinity, curve2: 0.3, tilt: 0, tilt1: 0, reflect: 0.95, lossy: 0.01, filter: false, tune: 1064.2, pass: 0.3, mirror: "flat", end: "coupler", made: 0.95, lines: 1.8e6 };
const yb = { ...yag, gain: "ybyag", pump: 10, spot: 100e-6, curve2: 0.11, tune: 1030, tilt: 1e-4 };
const wide = { ...yag, spot: 3e-6 };
const slim = (l) => ({ nu: l.nu, lambda: l.lambda, threshold: l.threshold, power: l.power, mode: l.mode, off: l.off, quantum: l.quantum, loss: l.loss, ring: l.ring, over: l.over });
const life = { atom: 228e-6, light: 9.6e-9, steep: 1 };
const light = { atom: 2e-9, light: 1.2e-11, steep: 1.7 };
const amp = { seed: 0.05, pump: 6, lambda: 1083, length: 3 };
console.log(JSON.stringify({
  C, H, Q, CRYSTALS, CHIPS,
  compound: [[0.14, 0.32, 0.7], [0.01, 0.6, 2.5], [0.2, 0.1, -1.1]].map((v) => [v, compound(...v)]),
  tilted: tilted(1.1e-3, 1e-4, 780e-9), littrow: littrow(780.241e-9, 1.8e6), gratingWidth: gratingWidth(780.241e-9, 1.8e6, 1.1e-3),
  chips: [ecdl, sieve, chip].map((p) => { const l = chipLaser(p); return { p, nu: l.nu, moves: l.moves, temp: move(p, "temp", 1e-4), length: move(p, "length", 2e-11), quantum: l.quantum, best: l.best, slowed: l.slowed, power: l.power, other: l.other, lost: l.lost, made: l.made, threshold: l.threshold }; }),
  cavity: cavityMode(0.1, 0.5, 0.3, 1e-6, 0.03), wander: wander(0.1, 0.5, 0.3, 1e-3, -4e-4, 0.03),
  shared: [[0.04, 3], [0.6, 0], [1, 5], [2.5, 1.7], [30, 20], [0.3, 400], [1000, 5]].map((v) => [v, shared(...v)]), evenly: [0.3, 7, 300].map((v) => [v, evenly(v)]),
  yag: [yag, slim(crystalLaser(yag))], yb: [yb, slim(crystalLaser(yb))], wide: [2, 4].map((pump) => [pump, slim(crystalLaser({ ...wide, pump }))]),
  smeared: [[1, 0.01], [1, 0.2], [1, 0.5], [1, 2], [0.01, 1]].map((v) => [v, smeared(...v)]),
  start: [[3, life, 40e-6], [2.4, light, 1.5e-9]].map(([r, l, end]) => ({ r, l, end, runs: switchOn(r, l, end, 41, 1e-4), swings: swings(r, l) })),
  fibre: [amp, fibre(amp)], yb1083: ytterbium(1083), yb976: ytterbium(976), sections: Array.from({ length: 71 }, (_, i) => ytterbium(1000 + 2 * i)),
}));
"""
home = pathlib.Path(__file__).resolve().parents[2]
lab = json.loads(subprocess.run(["node", "--input-type=module", "-e", ask], cwd=home, check=True, capture_output=True, text=True).stdout)
Cc, Hh = lab["C"], lab["H"]

pairs = []
for (r2, rx, th), (re, im, dre, dim) in lab["compound"]:
    zed = rx * np.exp(1j * th)
    total = r2 + (1 - r2**2) * zed * sum((-r2 * zed) ** j for j in range(200))
    tiny = 1e-6
    f = lambda v: np.log((r2 + v) / (1 + r2 * v))
    slope_ = (f(zed * np.exp(tiny)) - f(zed * np.exp(-tiny))) / (2 * tiny)
    pairs += [(complex(re, im), total), (complex(dre, dim), slope_)]
near("compound() is the sum of 200 bounces, and its slope", *pairs, to=1e-7)
near("tilted(), littrow() and gratingWidth()", (lab["tilted"], math.exp(-((math.pi * 1.1e-3 * 1e-4 / 780e-9) ** 2))), (2 * math.sin(lab["littrow"]) / 1.8e6, 780.241e-9),
     (lab["gratingWidth"], 780.241e-9 * math.cos(lab["littrow"]) / (math.pi * 1.1e-3 * 1.8e6)))
for name, it in zip(("a diode and a grating", "a coated diode, a filter and a cat's eye", "a gain chip and a grating"), lab["chips"]):
    near(f"{name}: warmed or made longer, the laser moves as the slopes say", (it["temp"], it["moves"]["temp"]), (it["length"], it["moves"]["length"]), to=2e-3)
    chip = lab["CHIPS"][it["p"]["gain"]]
    tau_in = 2 * chip["n"] * chip["long"] / Cc
    zed = it["best"]["rx"] * np.exp(1j * it["best"]["theta"])
    r2 = math.sqrt(chip["front"])
    both = abs((r2 + zed) / (1 + r2 * zed)) * math.sqrt(chip["back"])
    leaves = -math.log(both) / chip["long"]
    out_ = it["power"] + it["other"] + it["lost"]
    inside_ = out_ / (Hh * it["nu"] * Cc / chip["n"] * leaves)
    line_ = 2 * Cc / chip["n"] * (chip["loss"] + leaves) * 17 / (4 * math.pi * inside_) / it["slowed"] ** 2
    near(f"{name}: the light that goes out, and the width of the line", (out_, it["made"] * leaves / (leaves + chip["loss"])), (it["quantum"], line_), to=1e-9)

w0 = lambda L_, a_, b_: math.sqrt(1e-6 * L_ / math.pi * math.sqrt(b_ / (a_ * (1 - a_ * b_))))
sub = {L: R(1, 10), R1: R(1, 2), R2: R(3, 10), at: R(3, 100), lam: R(1, 10**6)}
near("cavityMode() against the textbook's radii", (lab["cavity"]["first"], w0(0.1, 0.8, 2 / 3)), (lab["cavity"]["second"], w0(0.1, 2 / 3, 0.8)), (lab["cavity"]["here"], float(w4(inside_at).subs(sub)) ** 0.25))
aim = {**sub, t1: R(1, 1000), t2: R(-4, 10000)}
near("wander() against the line through the centres", (lab["wander"]["first"], float(line(0).subs(aim))), (lab["wander"]["second"], float(line(L).subs(aim))), (lab["wander"]["here"], float(line(at).subs(aim))))

points, weights = np.polynomial.legendre.leggauss(400)
points, weights = (points + 1) / 2, weights / 2


def overlap(a_, s_):
    """a int u^a/(1 + S u) du with u = exp(-y): an integral over y, in pieces."""
    top = 60 / (a_ + 1)
    edges = np.linspace(0, top, 21)
    return sum((hi - lo) * np.sum(weights * a_ * np.exp(-(a_ + 1) * (lo + (hi - lo) * points)) / (1 + s_ * np.exp(-(lo + (hi - lo) * points)))) for lo, hi in zip(edges, edges[1:]))


near("shared() against a finer integral", *((got, overlap(*v)) for v, got in lab["shared"]), to=2e-4)
near("evenly()", *((got, math.log(1 + v) / v) for v, got in lab["evenly"]))


def crystal(p, it):
    """Threshold and output of a crystal between two mirrors, from the formulas above."""
    gain = lab["CRYSTALS"][p["gain"]]
    ray_ = p["length"] - gain["long"] * (1 - 1 / gain["n"])
    a_, b_ = 1.0, 1 - ray_ / p["curve2"]
    # Flat near mirror: the waist is there. The crystal stands 1 cm from it.
    zr = ray_ * math.sqrt(a_ * b_ * (1 - a_ * b_)) / (a_ + b_ - 2 * a_ * b_)
    beam2 = gain["peak"] * 1e-9 / math.pi * (zr + 0.01**2 / zr)
    lost = -math.log(p["reflect"]) + p["lossy"] + 2 * gain["loss"] * gain["long"]
    aside = math.exp(-2 * it["off"]["here"] ** 2 / (p["spot"] ** 2 + beam2))
    unit = 2 * gain["sigma"] * gain["lives"] * p["made"] * aside / (Hh * Cc / (gain["pump"] * 1e-9) * math.pi * beam2)
    ratio_, own_ = beam2 / p["spot"] ** 2, gain["takes"] * gain["long"]
    starts = (lost / 2 + own_) / (unit * ratio_ / (1 + ratio_))
    lo, hi = 0.0, 1e6
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if 2 * (unit * p["pump"] * overlap(ratio_, mid) - own_ * (math.log1p(mid) / mid if mid > 1e-9 else 1)) > lost else (lo, mid)
    return starts, lo * Hh * it["nu"] / (gain["sigma"] * gain["lives"]) * math.pi * beam2 / 4 * (1 - p["reflect"]), math.sqrt(beam2), lost


for name in ("yag", "yb"):
    p_, it = lab[name]
    starts, gives, beam_, lost = crystal(p_, it)
    near(f"{name}: beam, threshold and power, worked out apart", (it["mode"]["here"], beam_), (it["threshold"], starts), (it["power"], gives), to=1e-3)
(lowp, low), (highp, high) = lab["wide"]
ideal = 0.95 * 0.05 / low["loss"] * (808 / 1064.2)
near("a beam far wider than the pumped spot gives the straight line of the plane wave", ((high["power"] - low["power"]) / (highp - lowp), ideal), to=5e-3)
p_, it = lab["yag"]
near("the width of a crystal's line", (it["quantum"], math.pi * Hh * it["nu"] * it["ring"] ** 2 * (-math.log(0.95) / it["loss"]) / it["power"]), to=1e-9)


def voigt(lorentz, sigma):
    """Full width at half height of a Lorentz line convolved with a bell curve, by summing."""
    v = (np.arange(-4000, 4001) / 4000) * 9 * sigma
    bell = np.exp(-(v**2) / (2 * sigma**2))
    at_ = lambda d_: np.sum(bell / ((d_ - v) ** 2 + (lorentz / 2) ** 2))
    lo, hi = 0, 5 * (lorentz + sigma)
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if at_(mid) > at_(0) / 2 else (lo, mid)
    return 2 * lo


near("smeared() is within 0.03 % of the convolution", *((got, voigt(*v)) for v, got in lab["smeared"]), to=3e-4)

for it in lab["start"]:
    r_, l_ = it["r"], it["l"]
    fall = lambda v: np.array([(r_ - v[0] - (1 + l_["steep"] * (v[0] - 1)) * math.exp(v[1])) / l_["atom"], (l_["steep"] * (v[0] - 1) + 1e-4 * v[0] * math.exp(-v[1])) / l_["light"]])
    v = np.array([0, math.log(1e-4)])
    pairs, count = [], 1000 if l_["light"] < 1e-10 else 4000
    for (told, x_, s_), (later, *_) in zip(it["runs"], it["runs"][1:] + [[None]]):
        pairs += [(x_, v[0]), (s_, math.exp(v[1]))]
        if later is None:
            break
        dt = (later - told) / count
        for _ in range(count):
            k1 = fall(v); k2 = fall(v + dt / 2 * k1); k3 = fall(v + dt / 2 * k2); k4 = fall(v + dt * k3)
            v = v + dt / 6 * (k1 + 2 * k2 + 2 * k3 + k4)
    near(f"switchOn() at {r_:g} times threshold against small steps of Runge and Kutta", *pairs[2:], to=1e-2)
    root = max(np.linalg.eigvals(np.array([[-(1 + l_["steep"] * (r_ - 1)) / l_["atom"], -1 / l_["atom"]], [l_["steep"] * (r_ - 1) / l_["light"], 0]])), key=lambda v: v.imag)
    near("and swings() against the eigenvalues", (it["swings"]["omega"], root.imag), (it["swings"]["damp"], -root.real), to=1e-6)

# The fibre: photons and ions balance, with the light by chance summed along the fibre.
p_, it = lab["fibre"]
(sa_, se_), (pa_, pe_) = lab["yb1083"], lab["yb976"]
core_, gp_, ga_ = math.pi * 25e-12, (10 / 125) ** 2, 0.85
load = lambda a_, e_, g_: g_ * it["ions"] * p_["length"] * ((a_ + e_) * it["excited"] - a_)
G = math.exp(load(sa_, se_, ga_))
bypass = math.exp(load(pa_, pe_, gp_))
chance = lost_w = 0
for i_, (a_, e_) in enumerate(lab["sections"]):
    lam_ = 1000e-9 + 2e-9 * i_
    small = p_["length"] / 2000 * (np.arange(2000) + 0.5)
    here = 2 * Cc * 2e-9 / lam_**2 * ga_ * it["ions"] * e_ * it["excited"] * np.sum(np.exp(load(a_, e_, ga_) * small / p_["length"])) * p_["length"] / 2000
    chance += here
    lost_w += here * Hh * Cc / lam_
near("fibre(): the seed, the pump that is left and the light by chance", (it["power"], p_["seed"] * G), (it["spare"], p_["pump"] * bypass), (it["spill"], lost_w), to=1e-4)
taken = p_["pump"] * 976e-9 / (Hh * Cc) * (1 - bypass)
given = p_["seed"] * 1083e-9 / (Hh * Cc) * (G - 1) + 2 * chance + it["ions"] * core_ * p_["length"] * it["excited"] / 0.84e-3
near("and as many photons go in as come out", (taken, given), to=1e-4)

print(f"{passed} checks")
