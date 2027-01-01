"""Exact Bessel transfers for two equally likely marks on one history.

The numerical integral uses the full finite-separation determinant in
pulled-back instantaneous coordinates, including the mark-dependent weights
of the Hamiltonian. No evolution ODE, ultraviolet phase approximation, or
formula for the derivatives of the field or readout is used here.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from vacua import fundamental, gap


def normalized(x):
    scale = (1 + 1/(4*x*x))**mp.mpf(".25")
    return mp.diag([scale, 1/scale])*fundamental(x)


def read(cov, x):
    return cov[0, 0]/mp.sqrt(1+4*x*x)-cov[0, 1]


def pair(x, h):
    z = x*mp.exp(h)
    transfer = normalized(z)*normalized(x)**-1
    ident = mp.eye(2)
    other = (transfer.T*transfer)**-1
    distance = gap(ident, other)
    average = (ident+other)/2
    c = average/mp.sqrt(mp.det(average))
    before, after = read(c, x), read(transfer*c*transfer.T, z)
    first, last = mp.sqrt(x*x+mp.mpf(".25"))/2, mp.sqrt(x*x+mp.exp(-2*h)/4)/2
    weighted = (first*ident+last*other)/2
    cost = 2*(mp.sqrt(mp.det(average))-1)
    energy = 2*mp.sqrt(mp.det(weighted))-(first+last)
    assert abs(cost-gap(ident, c)) < mp.mpf("1e-80")
    assert abs(cost-gap(other, c)) < mp.mpf("1e-80")
    return distance, cost, energy, before, after


def unit_checks():
    h = mp.mpf("1e-21")
    for x in (mp.mpf(10)**k for k in [-14, -9, -3, 0, 2, 6, 11]):
        d, _, _, b, c = pair(x, h)
        assert abs(d/h**2*(1+4*x*x)**2-1) < mp.mpf("1e-16")
        assert abs((b-c)/h*mp.sqrt(1+4*x*x)-1) < mp.mpf("1e-16")
    for h in map(mp.mpf, [".001", ".5", "2"]):
        d, _, _, b, c = pair(mp.mpf("1e-17"), h)
        assert abs(d/h**2-1) < mp.mpf("1e-30")
        assert abs((b-c)/h-1/mp.sqrt(1+h*h/4)) < mp.mpf("1e-30")
    print("PASS Bessel transfer to 1e11, raw cross moment and zero-frequency shear")


def coefficients():
    h = mp.mpf("1e-12")
    totals = np.zeros(5)
    nodes, weights = np.polynomial.legendre.leggauss(64)
    for t, weight in zip(nodes, weights):
        x = mp.mpf((1+t)/(1-t))
        _, cost, energy, before, after = pair(x, h)
        info = (mp.asinh(before)-mp.asinh(after))**2
        totals += weight*2/(1-t)**2*np.array(
            [float(v/h**2) for v in [cost, x*cost, x*x*cost, energy, info]]
        )
    target = np.array([np.pi/32, 1/32, np.pi/128, 1/32, np.pi/(4*np.sqrt(2))])
    print("Two-mark coefficients, p=0,1,2, Hamiltonian, dilation information", totals)
    np.testing.assert_allclose(totals, target, rtol=4e-10, atol=0)
    print("PASS equal leading Hamiltonian and p=1 costs, information/number",
          totals[-1]/totals[0])


def high_tail():
    # p=4 samples the moving ultraviolet band x of order 1/h. Evaluate
    # the finite-gap Bessel cost on a compact annulus in z=x*(exp(h)-1).
    h = mp.mpf("1e-10")
    nodes, weights = np.polynomial.legendre.leggauss(72)
    total = 0.
    lo, hi = mp.mpf(".01"), 10*mp.pi
    for t, weight in zip(nodes, weights):
        z = lo+(t+1)*(hi-lo)/2
        x = z/mp.expm1(h)
        _, cost, *_ = pair(x, h)
        total += float(weight*(hi-lo)/2*x**4*cost/(mp.expm1(h)*h))
    target = float(mp.quad(lambda z: (mp.sin(z)/z)**2, [lo, hi])/64)
    print("Two-mark p=4 scaled ultraviolet annulus", total, target)
    np.testing.assert_allclose(total, target, rtol=1e-8, atol=0)


if __name__ == "__main__":
    mp.mp.dps = 110
    unit_checks()
    coefficients()
    high_tail()
