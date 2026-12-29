"""Check both precision bounds in ExpectationRoundoff.lean against density.expect.

Use the existing rest.expect calls with exact rational references, including
cancellation and underflow where a relative test against the answer would fail.
"""
import json
import subprocess
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from random import Random


def product(z, w):
    (x, y), (a, b) = z, w
    return x*a-y*b, x*b+y*a


def magnitude(z):
    """Round down so that a passing comparison also passes with the exact modulus."""
    x, y = z
    # The coordinates are binary fractions, so the larger denominator suffices.
    d = max(x.denominator, y.denominator) << 48
    return F(isqrt(int(x*d)**2 + int(y*d)**2), d)


def within(n, data, matrix, state, actual):
    """Compare squared moduli. Never round the underflow allowance to zero."""
    u, eta = F(1, 2**53), F(1, 2**1075)
    r, b = 4*u+2*u**2, (6+4*u)*eta
    g = (1+2*u)**(n*n)
    v, a = [[(F(x.real), F(x.imag)) for x in xs] for xs in (data, matrix)]
    real = imag = weight = 0
    for i in range(n):
        for j in range(n):
            z = a[n*i+j]
            if state:
                w = product((v[i][0], -v[i][1]), v[j])
                weight += magnitude(z)*magnitude(v[i])*magnitude(v[j])
            else:
                w = v[n*j+i]
                weight += magnitude(z)*magnitude(w)
            x, y = product(z, w)
            real += x
            imag += y
    absolute = n*n*(b+2*eta)
    entries = sum(map(magnitude, a)) if state else 0
    absolute += b*(1+r)*entries
    bound = (g*(1+r)**(2 if state else 1)-1)*weight + g*absolute
    err = (F(actual[0])-real)**2 + (F(actual[1])-imag)**2
    factor = 4*u*(n*n+(4 if state else 2))
    linear = factor*weight + 18*n*n*eta + 14*eta*entries
    return err <= bound**2 and (factor > 1 or bound <= linear)


def cases():
    # n, density matrix, state, observable. At n = 1 both calls are matrices.
    yield 1, [0.5], [0.75], [2.0**-1074]
    yield 2, [1, 1, 1, 1], [1, 1], [2.0**60, 1, -2.0**60, -1]
    yield 2, [0, 0, 0, 1], [2.0**-538, 1j], [2.0**900, 0, 0, 0]
    rng = Random(20261227)

    def entries(count, scale):
        return [complex(rng.uniform(-scale, scale), rng.uniform(-scale, scale)) for _ in range(count)]

    for n in (2, 3, 4, 7, 10):
        for scale in (1., 2.0**-400, 2.0**300):
            yield n, entries(n*n, scale), entries(n, scale), entries(n*n, scale)


def check(root):
    def split(z):
        return [[x.real for x in z], [x.imag for x in z]]

    inputs = list(cases())
    jobs = [["rest.expect", dict(rho=split(rho), psi=split(psi), A=split(a))] for _, rho, psi, a in inputs]
    reply = subprocess.check_output(["node", Path(__file__).with_name("js_side.mjs"), Path(root)/"js/qmkit.js"],
                                    input=json.dumps(jobs), text=True)
    for (n, rho, psi, a), (re, im) in zip(inputs, json.loads(reply, parse_int=float), strict=True):
        for index, v in enumerate((rho, psi)):
            state = index == 1 and n > 1
            if not within(n, v, a, state, (re[index], im[index])):
                raise AssertionError(f"density.expect outside the precision bound at n={n}, state={state}")
    print(f"density.expect in JavaScript met the rounding bound in {2*len(inputs)} cases")


if __name__ == "__main__":
    check(Path(__file__).resolve().parents[2])
