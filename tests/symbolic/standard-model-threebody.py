"""Independent invariant three-body phase-space reference for #170.

Run with python3 tests/symbolic/standard-model-threebody.py (NumPy, mpmath).
The reference integrates the labelled, Lorentz-invariant measure dPhi_3,
without flux, spin/colour factors, matrix elements or identical-particle
division. It does not use the lab's gauss(), momentum(), placed() or width().
"""
import argparse
from decimal import Decimal
from itertools import permutations
from math import cos, pi, sin, sqrt

import mpmath as mp
import numpy as np


def lam(s, a2, b2):
    """Källén function, with squared masses as arguments."""
    return (s - a2 - b2)**2 - 4 * a2 * b2


def volume(E, masses):
    """High-precision labelled phase-space volume, in GeV².

    dPhi_3 = ds12/(2π) dPhi_2(P; Q12,p3) dPhi_2(Q12; p1,p2).
    Each integrated two-body volume is λ^(1/2)/(8π s).
    """
    with mp.workdps(50):
        E = mp.mpf(E)
        a, b, c = map(mp.mpf, masses)
        if E <= 0 or min(a, b, c) < 0:
            raise ValueError("positive energy and non-negative masses required")
        if E <= a + b + c:
            return mp.mpf(0)
        s = E**2
        lo, hi = (a + b)**2, (E - c)**2

        def kinematic(u):
            # Stable factored radicands, including a massless pair at u=0.
            if u == 0:
                inner = mp.mpf(1)
            else:
                inner = mp.sqrt(max(0, (u - (a + b)**2) * (u - (a - b)**2))) / u
            outer = mp.sqrt(max(0, (s - (mp.sqrt(u) + c)**2) * (s - (mp.sqrt(u) - c)**2)))
            return inner * outer

        return mp.quad(kinematic, [lo, hi]) / (128 * mp.pi**3 * s)


def dalitz_volume(E, masses, order):
    """Numerical volume by integrating the allowed s23 interval.

    In the pair rest frame s23 = m2² + m3² + 2(E2 E3 - p2·p3).
    Its limits follow from parallel and antiparallel three-momenta. The
    invariant Dalitz density is constant, dPhi_3 = ds12 ds23/(128π³ s).
    Use a sin² endpoint map independently of the arbitrary-precision reference.
    """
    a, b, c = masses
    if E <= a + b + c:
        return 0.
    lo, hi = (a+b)**2, (E-c)**2
    s = E**2
    nodes, weights = np.polynomial.legendre.leggauss(order)
    theta = (nodes + 1) * pi / 4
    u = lo + (hi-lo) * np.sin(theta)**2
    r = np.sqrt(u)
    e2 = (u + b*b - a*a) / (2*r)
    e3 = (s - u - c*c) / (2*r)
    p2 = np.sqrt(np.maximum(0, (e2-b)*(e2+b)))
    p3 = np.sqrt(np.maximum(0, (e3-c)*(e3+c)))
    # Derive the width of the allowed s23 interval rather than using the
    # Källén product from volume().
    interval = 4*p2*p3
    jacobian = (hi-lo)*np.sin(2*theta)
    return (pi/4)*np.dot(weights, jacobian*interval)/(128*pi**3*s)


def four_momenta(E, masses, u, cp, phip, cd, phid):
    """A physical point with both production and pair-decay angles.

    u is the pair invariant mass squared, cp/cd are cosines in their
    respective frames. This is a fixture constructor, not a rate solver.
    """
    a, b, c = masses
    r = sqrt(u)
    q = sqrt(max(0, lam(u, a*a, b*b))) / (2*r)
    p = sqrt(max(0, lam(E*E, u, c*c))) / (2*E)
    e12 = (E*E + u - c*c)/(2*E)
    sp = sqrt(1-cp*cp)
    n = np.array([sp*cos(phip), sp*sin(phip), cp])
    et = np.array([cp*cos(phip), cp*sin(phip), -sp])
    ep = np.array([-sin(phip), cos(phip), 0.])
    sd = sqrt(1-cd*cd)
    transverse = q*sd*(cos(phid)*et+sin(phid)*ep)
    def boosted(e, z, t):
        return np.r_[(e12*e+p*z)/r, t+((e12*z+p*e)/r)*n]
    e1 = (u+a*a-b*b)/(2*r)
    e2 = (u+b*b-a*a)/(2*r)
    return np.array([boosted(e1, q*cd, transverse), boosted(e2, -q*cd, -transverse),
                     np.r_[(E*E-u+c*c)/(2*E), -p*n]])


def minkowski(a, b):
    return a[0]*b[0]-np.dot(a[1:], b[1:])


def check():
    # Analytic massless normalization at several scales (no symmetry factor).
    for E in [.125, 1., 12., 300.]:
        wanted = E*E/(256*pi**3)
        assert np.isclose(float(volume(E, (0,0,0))), wanted, rtol=1e-14, atol=0)
        assert np.isclose(dalitz_volume(E, (0,0,0), 32), wanted, rtol=1e-13, atol=0)
        # For a constant squared factor one, the massless collision flux is 2s
        # and the decay flux is 2E. Identical-particle factors are separate.
        ref = float(volume(E, (0,0,0)))
        assert np.isclose(ref/(2*E*E), 1/(512*pi**3), rtol=1e-14)
        assert np.isclose(ref/(2*E), E/(512*pi**3), rtol=1e-14)
    print("ok: massless labelled Phi3 = s/(256 pi^3), four scales; collision/decay flux factors")

    # Nonzero masses: threshold closure, convergence, all permutations,
    # and a massive near-threshold fixture. No production-amplitude model.
    for E, masses in [(5., (.3,.7,1.1)), (3.0001, (1.,1.,1.)), (8., (0.,1.,2.))]:
        ref = float(volume(E, masses))
        low = dalitz_volume(E, masses, 12)
        high = dalitz_volume(E, masses, 64)
        assert ref > 0
        assert abs(high-ref) <= max(abs(low-ref), 2e-8*ref)
        assert np.isclose(high, ref, rtol=2e-8, atol=0), (E, masses, ref, high)
        for perm in set(permutations(masses)):
            assert np.isclose(float(volume(E, perm)), ref, rtol=1e-12, atol=0)
        exact_masses = tuple(map(str, masses))
        threshold = sum(map(Decimal, exact_masses))
        assert volume(str(threshold), exact_masses) == 0
        assert volume(str(threshold*Decimal(".99")), exact_masses) == 0
    print("ok: massive threshold, independent Dalitz convergence and permutation invariance")

    # Check kinetic-energy scaling close to a strictly massive threshold:
    # three nonrelativistic particles have six independent spatial components
    # after momentum conservation, so the density of an energy shell scales as K².
    a = float(volume("3.0001", (1,1,1)))
    b = float(volume("3.0002", (1,1,1)))
    assert np.isclose(b/a, 4, rtol=2e-4)
    print("ok: massive near-threshold phase space is proportional to excess energy squared")

    # Exercise noncoplanar production/decay orientations. Mass shells,
    # energy and momentum, pair invariants, and a boost to a different frame.
    E, masses = 6., (.4,.8,1.2)
    rng = np.random.default_rng(170)
    for _ in range(128):
        u = rng.uniform((masses[0]+masses[1])**2, (E-masses[2])**2)
        cp, cd = rng.uniform(-1,1,2)
        phip, phid = rng.uniform(0, 2*pi, 2)
        p = four_momenta(E, masses, u, cp, phip, cd, phid)
        assert np.allclose(p.sum(axis=0), [E,0,0,0], atol=2e-13, rtol=0)
        assert all(np.isclose(minkowski(v,v), m*m, atol=2e-13, rtol=0) for v,m in zip(p,masses))
        assert np.isclose(minkowski(p[0]+p[1],p[0]+p[1]), u, atol=2e-13, rtol=0)
        beta = .63
        gamma = 1/sqrt(1-beta*beta)
        boost = np.array([[gamma,0,0,-gamma*beta],[0,1,0,0],[0,0,1,0],[-gamma*beta,0,0,gamma]])
        boosted = p@boost.T
        assert np.allclose([minkowski(i,j) for i in p for j in p],
                           [minkowski(i,j) for i in boosted for j in boosted], rtol=0, atol=2e-13)
    print("ok: 128 physical phase-space points, on-shell and boost invariant")

    # An azimuth-sensitive toy integrand: averaging over the decay plane is
    # essential, independently of the overall production azimuth.
    q,w = np.polynomial.legendre.leggauss(12)
    phi = (np.arange(16)+.5)*2*pi/16
    toy = sum(wi/2 * wj/2 * np.mean(1+ci*ci+cj*cj*np.cos(phi)**2)
              for ci,wi in zip(q,w) for cj,wj in zip(q,w))
    assert np.isclose(toy, 1+1/3+1/6, rtol=1e-14)
    print("ok: angular fixture retains the relative decay-plane azimuth")

    # A massless labelled particle 3 with x = 2 E3/E has dPhi3/dx = s*x/(128π³).
    # A positive energy resolution cut has an analytic acceptance. The toy
    # squared factor 1/x² then exposes the logarithmic soft divergence; it is
    # not the actual QED or QCD amplitude, and no uncut rate is returned.
    with mp.workdps(40):
        E = mp.mpf(7)
        factor = E*E/(128*mp.pi**3)
        for cut in map(mp.mpf, [".01",".1",".5",".9"]):
            selected = mp.quad(lambda x: factor*x, [cut,1])
            assert mp.almosteq(selected, factor*(1-cut*cut)/2)
            soft = mp.quad(lambda x: factor/x, [cut,1])
            assert mp.almosteq(soft, factor*mp.log(1/cut))
    print("ok: resolved photon-energy acceptance and toy logarithmic soft limit")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reference", nargs=4, metavar=("E", "M1", "M2", "M3"),
                        help="print labelled phase-space volume (GeV²), with masses and energy in GeV")
    args = parser.parse_args()
    if args.reference:
        print(mp.nstr(volume(args.reference[0], args.reference[1:]), 40))
    else:
        check()
