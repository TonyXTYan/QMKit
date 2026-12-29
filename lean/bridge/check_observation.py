"""Exact synthetic imaging test for FluidObservation.

At positive A,B and nonnegative k, expose the density of

  sqrt(1 + k*(x² + y²)) * (A*x + C*y + i*(s*B*y - b*A*t)).

At t=0 the two signs are conjugates. The zero has determinant s*A*B
and vertical speed s*b*A/B throughout this example. Compare b=0 and b
at the same lag T. The experiment assumes externally calibrated A,B,|C|,
k, timing, perturbation and camera limits. The guard never receives s.

Bounded draws test the stipulated measurement model. Their frequencies
are descriptive, with paired orientations and controls on the same cores.
They cannot establish noise or calibration limits for a real instrument.
The last test deliberately violates one limit, outside the reported sets.
"""
from typing import NamedTuple
from fractions import Fraction as Q
from pathlib import Path
from random import Random
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
T = R = Q(1, 8)  # exposure lag and probe radius


class Camera(NamedTuple):
    width: Q  # half-width of a square pixel
    blur: Q   # one-axis shift magnitude
    drift: Q  # absolute centre error per exposure per axis
    noise: Q  # additive error limit per reading, without clipping


CAMERAS = {
    "point": Camera(0, 0, 0, 0),
    "pixel": Camera(Q(1, 32), 0, 0, 0),
    "blur": Camera(Q(1, 32), Q(1, 16), 0, 0),
    "noise": Camera(Q(1, 32), Q(1, 16), 0, Q(1, 4096)),
    "jitter": Camera(Q(1, 32), Q(1, 16), Q(1, 512), Q(1, 4096)),
    "stress": Camera(Q(1, 16), Q(1, 4), Q(1, 64), Q(1, 512)),
}


def moments(z, camera):
    # Uniform [-w,w] plus an independent shift {-l,0,l} weighted 1:2:1.
    # The two axes use the same separable kernel. All odd central moments vanish.
    w, l = map(Q, camera[:2])
    m2 = w**2/3 + l**2/2
    m4 = w**4/5 + w**2*l**2 + l**4/2
    return 1, z, z*z + m2, z**3 + 3*z*m2, z**4 + 6*z*z*m2 + m4


def average(core, s, b, x, y, camera):
    """Integrate the quartic intensity exactly, with no spatial discretisation."""
    a, h, c, k = core
    u, v = moments(x, camera), moments(y, camera)
    p = b*a*T
    terms = ((a*a, 2, 0), (2*a*c, 1, 1), (h*h+c*c, 0, 2),
             (-2*s*h*p, 0, 1), (p*p, 0, 0))
    return sum(t*(u[i]*v[j] + k*(u[i+2]*v[j] + u[i]*v[j+2]))
               for t, i, j in terms)


def budgets(core, b, camera):
    # For each pixel, |x| <= X and |y| <= Y on the whole kernel support.
    # The non-affine part is bounded by its pointwise bound since all weights
    # are nonnegative and normalised. Each centre difference is at most 2*d.
    a, h, c, k = core
    w, l, d, noise = camera
    x = w + l + d
    y = R + x
    upper = (a*x + abs(c)*y)**2 + (h*y + abs(b)*a*T)**2
    eta = noise + k*(x*x + y*y)*upper
    beta = 4*R*2*d*(abs(a*c) + h*h + c*c)
    return 4*R*h*h*T, eta, beta


def difference(p):
    return (p[0]-p[1]) - (p[2]-p[3])


def expose(core, s, b, camera, centres, errors):
    # The affine reference has a constant offset from the second moments.
    a, h, c, _ = core
    offset = (a*a + h*h + c*c)*moments(Q(0), camera)[2]
    pixels, ideal = [], []
    for (x, y), control in zip(centres, (0, b)):
        for z in (y + R, y - R):
            pixel = average(core, s, control, x, z, camera)
            pixels.append(pixel + errors[len(pixels)])
            ideal.append((a*x + c*z)**2 + (s*h*z - control*a*T)**2 + offset)
    return pixels, ideal


def decision(cases, pixels, b, gain, eta, beta):
    """Build the exact Lean inputs and independent expected output."""
    signal = difference(pixels)
    answer = "?"
    if gain > 0 and min(eta, beta) >= 0 and b and abs(signal) > 4*eta + beta:
        answer = "+" if b*signal > 0 else "-"
    values = [*pixels, b, gain, eta, beta]
    line = " ".join(f"{x.numerator}/{x.denominator}" for x in values)
    cases.append((line, signal, answer))
    return answer


def sweep(cases, held_out):
    # The two sets use disjoint slope grids (even and odd sixteenths),
    # different seeds and the same analytic budgets. No threshold is fitted.
    rng = Random(859 if held_out else 341)
    for i in range(32 if held_out else 8):
        a, h = (Q(2*rng.randint(5, 16) + int(held_out), 16) for _ in range(2))
        core = a, h, Q(rng.randint(-8, 8), 8), (0, Q(1, 8), Q(1, 2), 1)[i % 4]
        strength = rng.choice((Q(1, 4), Q(1, 2), Q(1)))
        for name, cam in CAMERAS.items():
            def draw(limit):
                return limit*Q(rng.randint(-8, 8), 8)

            centres = [(draw(cam.drift), draw(cam.drift)) for _ in range(2)]
            errors = [draw(cam.noise) for _ in range(4)]
            reference = None
            for b in (-strength, strength):
                gain, eta, beta = budgets(core, b, cam)
                for s in (-1, 1):
                    p, q = expose(core, s, b, cam, centres, errors)
                    if reference is None:
                        reference = p[:2]
                    assert reference == p[:2]  # unperturbed conjugates
                    v = s*b*a/h
                    assert max(abs(x-y) for x, y in zip(p, q)) <= eta
                    assert abs(difference(q) - gain*v) <= beta
                    covered = abs(difference(p)/gain - v) <= (4*eta + beta)/gain
                    answer = decision(cases, p, b, gain, eta, beta)
                    guaranteed = abs(gain*v) > 2*(4*eta + beta)
                    accepted = answer != "?"
                    wrong = accepted and (answer == "+") != (s > 0)
                    assert covered and not wrong and (accepted or not guaranteed)
                    yield name, s, covered, guaranteed, accepted, wrong


def report(name, rows):
    n = len(rows)
    covered, guaranteed, accepted, wrong = (sum(col) for col in list(zip(*rows))[2:])
    rate = f"{wrong}/{accepted}" if accepted else "n/a"
    print(f"{name:13s}  {covered}/{n}  {guaranteed}/{n}  {accepted}/{n}  "
          f"{rate}  {n-accepted}/{n}")


def controls(cases):
    for b, gain, eta, beta in ((0, 1, 0, 0), (1, 0, 0, 0), (1, -1, 0, 0),
                              (1, 1, -1, 0), (1, 1, 0, -1)):
        assert decision(cases, [1, 0, 0, 0], b, gain, eta, beta) == "?"
    for s in (-1, 1):
        assert decision(cases, [5*s, 0, 0, 0], -1, 2, 1, 1) == "?"
        expected = "-" if s > 0 else "+"
        assert decision(cases, [6*s, 0, 0, 0], -1, 2, 1, 1) == expected

    # Positive core. Ignoring a known centre shift confidently flips the sign.
    d, core, b = Q(1, 64), (1, 1, 0, 0), Q(1, 8)
    cam = Camera(0, 0, d, 0)
    p, _ = expose(core, 1, b, cam, [(0, -d), (0, d)], [0]*4)
    gain, eta, beta = budgets(core, b, cam)
    assert decision(cases, p, b, gain, eta, 0) == "-"
    assert decision(cases, p, b, gain, eta, beta) == "?"


def main():
    if not __debug__:
        sys.exit("Run without -O to enable the observation checks")
    cases = []
    pilot = list(sweep(cases, False))
    test = list(sweep(cases, True))
    controls(cases)
    result = subprocess.run(
        ["lean", "--run", "bridge/CheckObservation.lean"], cwd=ROOT,
        input="".join(line + "\n" for line, _, _ in cases),
        text=True, stdout=subprocess.PIPE, check=True)
    outputs = result.stdout.splitlines()
    assert len(outputs) == len(cases)
    for (line, signal, answer), out in zip(cases, outputs):
        value, label = out.split()
        assert (Q(value), label) == (signal, answer), (line, out, signal, answer)
    print(f"{len(cases)} exact Lean signal and decision checks passed")
    print("set            covered  sufficient  accepted  wrong/accepted  unresolved")
    report("pilot", pilot)
    report("held-out", test)
    for s in (-1, 1):
        rows = [r for r in test if r[1] == s]
        assert 0 < sum(r[4] for r in rows) < len(rows)
        report(f"held-out {s:+d}", rows)
    for name in CAMERAS:
        report(name, [r for r in test if r[0] == name])
    print("Outside the model, ignoring centre drift flips + to -. "
          "Restoring the bound returns unresolved.")


if __name__ == "__main__":
    main()
