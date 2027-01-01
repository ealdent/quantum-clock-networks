"""Behavior of the reduced Hamiltonian above its instantaneous ground.

These checks use two independent quadratures and a mode sum. The
normalization counts a cosine-sine doublet once and excludes j=0.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from early import moments
from vacua import covariance, fundamental, gap


def f(x):
    p, _, chi, d = moments(x)
    rho = mp.sqrt(x*x+mp.mpf(".25"))
    return rho*rho*p/x+(d-chi)/2-rho


def integral(order):
    nodes, weights = np.polynomial.legendre.leggauss(order)
    cuts = [-60, -24, -12, -6, -3, 0, 1, 3, 8, 12]
    answer = mp.mpf(0)
    for lo, hi in zip(cuts[:-1], cuts[1:], strict=True):
        for node, weight in zip(nodes, weights, strict=True):
            x = mp.exp(float((node+1)*(hi-lo)/2+lo))
            answer += f(x)*x*float(weight)*(hi-lo)/2
    return answer


def quadratures():
    with mp.workdps(42):
        target = (mp.euler+mp.log(2))/8
        for order, tol in ((10, "2e-9"), (20, "1e-14")):
            assert abs(integral(order)-target) < mp.mpf(tol)
        # Integrate the split log expectation independently of real modes.
        first = mp.quad(lambda x: mp.log(x)*mp.exp(-x), [0, 1, mp.inf])
        second = mp.quad(lambda u: mp.log(mp.cosh(u))/mp.cosh(u), [0, 1, mp.inf])
        assert abs((2*second/mp.pi-first)/8-target) < mp.mpf("1e-35")
        print("PASS instantaneous ground subtraction coefficient", mp.nstr(target, 15))


def orientations():
    with mp.workdps(110):
        for x in [mp.mpf("1e-7"), mp.mpf(".1"), mp.mpf(2), mp.mpf(60)]:
            M = fundamental(x)
            r = mp.sqrt(1+1/(4*x*x))
            instant = covariance(r, mp.mpf(0))
            c = gap(instant, M*M.T)
            assert abs(f(x)-x*r*c/2) < mp.mpf("1e-98")
            vals, rot = mp.eigsy(M**-1*instant*(M**-1).T)
            assert vals[0] < 1 < vals[1]
            for e in map(mp.mpf, ("1e-8", "0.1", "20")):
                h = (2+e+mp.sqrt(e*(4+e)))/2
                for sign in (-1, 1):
                    V = M*rot*mp.diag([h**sign, h**-sign])*rot.T*M.T
                    assert abs(gap(M*M.T, V)-e) < mp.mpf("1e-95")
                    cost = c+(1+c/2)*e+sign*mp.sqrt(c*(4+c)*e*(4+e))/2
                    assert abs(gap(instant, V)-cost) < mp.mpf("1e-94")
        print("PASS both extremal orientations of all 12 squeezed substitutions")


def sums():
    # Log-linear interpolation of the profile for dense harmonic sums.
    z = np.linspace(-13, np.log(64), 1601)
    with mp.workdps(36):
        values = np.log([float(f(mp.exp(float(u)))) for u in z])
    target = float((mp.euler+mp.log(2))/8)
    errors = []
    for v in (64, 256, 1024, 4096, 16384):
        j = np.arange(1, 64*v+1, dtype=float)
        x = j/v
        profile = np.exp(np.interp(np.log(x), z, values))
        total = profile.sum()/v
        errors.append(abs(total-target))
        # Linearized extremizers of the weighted budget at E=1.
        a = v/2*np.hypot(x, .5)
        c = v*profile/a
        s = np.sum(a**2/j*c*(c+4))
        e = (a/j)**2*c*(c+4)/s
        assert abs(j@e-1) < 1.e-12
        radius = a @ np.sqrt(c*(4+c)*e*(4+e))/2
        bias = a @ ((1+c/2)*e)
        assert 0 < bias < radius and radius >= np.sqrt(s)*(1-1e-12)
        print(f"  v={v:5d}  E_inst/v^2={total:.9f}  "
              f"S/(v^2 log^5 v)={s/v**2/np.log(v)**5:.8f}")
    assert errors[-1] < 8.e-4 and max(np.diff(errors)) < 0
    assert abs((s/v**2/np.log(v)**5)*20*np.pi**2-1) < .55
    print("PASS mode sums approach the coefficient and the allocation spends unit budget")


if __name__ == "__main__":
    quadratures()
    orientations()
    sums()
