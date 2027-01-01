"""Checks for the cost of a readable grid in the short manuscript.

* Compare integrals, Fourier series and a finite-grid approximation to
  the optimal transport from the uniform phase.
* Propagate classical rays exactly with the raw Bessel matrix. Use the
  terminal dilation to compute the phase of the angular measurement.
  This probes the correction to the kinetic phase and the oscillatory
  sums. It is not a simulation of the full quantum dynamics.
"""
from __future__ import annotations

from functools import lru_cache
from math import acos, cos, exp, pi, sin, sqrt

import mpmath as mp
import numpy as np

from early import moments


def turning(k):
    """First positive solution of b+k sin(b)=pi."""
    if k <= 1:
        return pi
    lo, hi = 0., acos(-1/k)
    for _ in range(70):
        b = (lo+hi)/2
        if b+k*sin(b) > pi:
            hi = b
        else:
            lo = b
    return (lo+hi)/2


def formula(k):
    b = turning(k)
    s, c = sin(b), cos(b)
    r = (s+.5*k*(b+s*c))/pi
    v = k*k*(.5*(b-s*c)+k*s**3/3)/pi
    return r, v


def fourier(k, order):
    # Coefficients of the clipped cosine density in the manuscript.
    n = np.arange(order+1)
    b = turning(k)

    def mass(m):
        return b/pi*np.sinc(m*b/pi)

    co = mass(n)+.5*k*(mass(n-1)+mass(n+1))
    assert abs(co[0]-1) < 1e-13
    return co[1], 2*np.sum((co[1:]/n[1:])**2)


def midpoint(k, count):
    phi = (np.arange(count)+.5)*pi/count
    lo, hi = np.zeros(count), np.full(count, turning(k))
    for _ in range(60):
        u = (lo+hi)/2
        mask = u+k*np.sin(u) > phi
        lo, hi = np.where(mask, lo, u), np.where(mask, u, hi)
    alpha = (lo+hi)/2
    assert np.max(abs(alpha+k*np.sin(alpha)-phi)) < 1e-13
    return np.mean(np.cos(alpha)), np.mean((phi-alpha)**2)


def transport():
    for k in (.125, .5, 1., 1.05, 1.4, 2., 4., 10., 100.):
        r, v = formula(k)
        rr, vv = fourier(k, 30000)
        assert abs(r-rr) < 1e-13 and abs(v-vv) < 3e-10
        rr, vv = midpoint(k, 24000)
        assert abs(r-rr) < 5e-8 and abs(v-vv) < 1e-7
        if k <= 1.:
            assert abs(r-k/2) < 1e-14 and abs(v-2*r*r) < 1e-14
        else:
            assert v > 2*r*r
        print(f"K={k:6g} overlap={r:.9f} cost={4*sqrt(v):.9f} "
              f"linear extrapolation={4*sqrt(2)*r:.9f}")
    # Supporting lines in mean cost, including across the transition.
    points = np.array([formula(k) for k in np.geomspace(.01, 500, 2001)])
    for k in (1., 1.01, 1.4, 5., 20.):
        r, v = formula(k)
        slack = np.sqrt(points[:, 1])-sqrt(v)-k/sqrt(v)*(points[:, 0]-r)
        assert slack.min() > -1.e-12


def raw(x):
    return mp.matrix([[mp.besselj(0, x), mp.bessely(0, x)],
                      [-x*mp.besselj(1, x), -x*mp.bessely(1, x)]])


@lru_cache(maxsize=None)
def matrix(L, q, s):
    x = q*mp.exp(-L)
    y = x*mp.exp(s)
    t = raw(y)*(raw(x)**-1)
    assert abs(mp.det(t)-1) < mp.mpf("1e-38")
    return float(t[0, 0]), float(t[0, 1]), float(t[1, 0]), float(t[1, 1]), float(y*y)


def speed(L, q, s, r, z, d):
    """Time derivative of the phase minus its kinetic term.

    r=initial squared radius/Lambda, z=angular index/Lambda,
    d=terminal negative dilation/Lambda. Solve the quadratic for
    initial dilation on the branch continuous from free motion.
    """
    a, b, c, f, x2 = matrix(L, q, s)
    j = a*f+b*c
    h = d+b*f*r+a*c*z*z/r
    disc = j*j-4*a*c/r*h
    assert np.min(disc) > .8
    u = 2*h/(j+np.sqrt(disc))
    assert np.max(abs(-a*c/r*(u*u+z*z)+j*u-b*f*r-d)) < 1.e-11
    diff = c*c*(u*u+z*z)/r-2*c*f*u+(f-1)*(f+1)*r
    return .5*(diff+x2*(d*d+z*z)/(r+diff))


def phase(L, m, gap, count):
    # Single history, A=2*pi/sqrt(3), theta(phi)=phi.
    # The terminal dilation is centered on the latest mark.
    grid = np.arange(2*m)
    angles = pi*((grid+.5)/m-1.)
    correction = np.zeros(2*m)
    s1 = (m-1)/m
    s0 = s1-gap/m
    nodes, weights = np.polynomial.legendre.leggauss(count)
    for q in (1, 2):
        x = q*mp.exp(-L)
        _, mom, chi, _ = moments(x)
        b = float(x*mom)
        a = b*2*pi/sqrt(3) if q == 1 else L**(-.5)
        d = a*(float(chi)/b-s1)
        r = a+2*angles/L if q == 1 else a
        z = (2 if q == 1 else -1)*grid/(m*L)
        for y, p in zip(nodes, weights, strict=True):
            s = .5*(s0+s1)+.5*y*gap/m
            correction += .5*gap*L*p*speed(L, q, s, r, z, d)
    # Centering removes a phase common to all angular entries.
    correction -= correction[0]
    free_fidelity = abs(np.mean(np.exp(1j*correction)))**2
    pair = abs(np.mean(np.exp(1j*(gap*angles+correction))))
    return np.array([np.ptp(correction), free_fidelity, pair,
                     np.max(abs(np.diff(correction)))/(gap*pi/m)])


def angular():
    for L, m in ((6, 16384), (7, 65536), (10, 32768)):
        for k in (1, m-1):
            result = phase(L, m, k, 10)
            assert np.max(abs(phase(L, m, k, 14)-result)) < 2e-8
            drift, fidelity, pair, ratio = result
            print(f"log w={L} m={m} gap={k} drift={drift:.6g} "
                  f"kinetic fidelity={fidelity:.7f} overlap={pair:.6g} "
                  f"relative increment={ratio:.5g}")
            assert ratio < .1 and pair < .01
            if k == m-1 and L == 6:
                assert drift > 2*pi and fidelity < .1


if __name__ == "__main__":
    mp.mp.dps = 45
    transport()
    angular()
