"""One-slice log-area measurements in the transported Gowdy model.

Cross-check the positive integral representation against real Bessel
solutions, the dilation law against Gaussian overlap and the coefficient
of the limiting information by quadrature. No claim of interval arithmetic.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from vacua import fundamental


def moments(x):
    """Direct raw position, momentum and cross from J0,Y0,J1,Y1."""
    x = mp.mpf(x)
    u, v = mp.besselj(0, x), mp.bessely(0, x)
    a, b = mp.besselj(1, x), mp.bessely(1, x)
    k = mp.pi*x/2
    p, q, chi = k*(u*u+v*v), k*(a*a+b*b), k*(u*a+v*b)
    return p, q, chi, x*(q-p)


def information(x):
    _, _, chi, d = moments(x)
    return d*d/(1+chi*chi)


def transfer():
    with mp.workdps(110):
        for e in range(-48, 49, 2):
            x = mp.mpf(10)**(mp.mpf(e)/4)
            p, q, chi, d = moments(x)
            M = fundamental(x)
            H = M*M.T
            r = H[0, 1]
            beta = 1/(2*x)
            qt = H[1, 1]-2*beta*r+beta**2*H[0, 0]
            assert abs(p*q-chi**2-1) < mp.mpf("1e-95")
            assert abs(beta*p-r-chi) < mp.mpf("1e-95")
            assert abs(qt/q-1) < mp.mpf("1e-94")
            H1 = qt+(1+2*beta**2)*p
            H2 = 2*(1+beta**2)*p+d/x
            assert abs(H1/H2-1) < mp.mpf("1e-94")
            eps = mp.mpf("1e-26")
            slope = (moments(x*mp.exp(-eps))[2]-moments(x*mp.exp(eps))[2])/(2*eps)
            assert abs(slope/d-1) < mp.mpf("1e-47") and 0 < d < 2/mp.pi
            assert 0 < chi < 1/(2*x) and 0 < d < 1/(2*x)
        print("PASS cross, log slope, uncertainty and heat at 49 products, 1e-12 to 1e12")


def radial():
    # Use s = (2*x)*y to integrate the two positive kernels
    # independently of the real Bessel pair in moments().
    with mp.workdps(27):
        for x in map(mp.mpf, ("0.04", "0.6", "7")):
            p, q, chi, d = moments(x)
            for nu, target in enumerate((chi, d)):
                def integrand(s):
                    return s**nu*mp.besselk(nu, s)/(1+(s/(2*x))**2)**mp.mpf("1.5")
                val = mp.quad(integrand, [0, min(2*x, 1), 8, 68])/(mp.pi*x)
                assert abs(val/target-1) < mp.mpf("2e-19")
        print("PASS six direct integrals of the two positive Bessel weights")


def distribution():
    with mp.workdps(32):
        def f(a, z):
            return mp.exp(mp.atan(a)*z)/(2*mp.sqrt(1+a*a)*mp.cosh(mp.pi*z/2))

        for a, b in ((0, 1), (mp.mpf("0.3"), 2), (2, 9)):
            u, v = mp.asinh(a), mp.asinh(b)
            vals = [mp.quad(lambda z: z**k*f(a, z), [-mp.inf, 0, mp.inf])
                    for k in range(3)]
            for r, target in zip(vals, (1, a, 1+2*a*a), strict=True):
                assert abs(r-target) < mp.mpf("1e-24")
            affinity = mp.quad(lambda z: mp.sqrt(f(a, z)*f(b, z)), [-mp.inf, 0, mp.inf])
            assert abs(affinity-1/mp.cosh((u-v)/2)) < mp.mpf("1e-24")
        print("PASS dilation density, mean, variance and overlap at three pairs of labels")


def continuum(order):
    # Log-frequency quadrature and leading tail integral. The
    # first omitted term in the upper tail is O(exp(-42)).
    nodes, weights = np.polynomial.legendre.leggauss(order)
    cuts = [-42, -12, -4, -1, 0, 1, 2, 5, 10, 14]
    mass = mp.mpf(0)
    for lo, hi in zip(cuts[:-1], cuts[1:], strict=True):
        ys = [mp.exp(float((s+1)*(hi-lo)/2+lo)) for s in nodes]
        mass += mp.fsum(information(y)*y*float(r)
                        for y, r in zip(ys, weights, strict=True))*(hi-lo)/2
    return mass+mp.exp(-14)/4


def coefficient():
    with mp.workdps(40):
        a, b = continuum(14), continuum(22)
        assert abs(a-b) < mp.mpf("1e-12")
        assert abs(b-mp.mpf("0.29054451384")) < mp.mpf("1e-11")
        print("PASS integrated information", mp.nstr(b, 12), "RMS coefficient",
              mp.nstr(1/mp.sqrt(b), 10), "by log-frequency quadrature")


if __name__ == "__main__":
    transfer()
    radial()
    distribution()
    coefficient()
