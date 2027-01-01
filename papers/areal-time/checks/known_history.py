"""An energy-limited history chosen before the unknown area is read.

Independent quadrature of the normal binary risk and its convex envelope.
Test the charge-zero angular preparation with direct Bessel moments
and the free propagation used in the short-time proof. The discarded
quadratic potential is bounded analytically in the paper. These numbers
are floating point checks only.
"""
from __future__ import annotations

from math import cos, erfc, exp, pi, sin, sqrt
import numpy as np
import mpmath as mp

from early import moments


def normal(d, n):
    """Return the risk and its derivative, with energy in H units."""
    x, a = np.polynomial.legendre.leggauss(n)
    axis, quadrature = [], []
    edges = [0., .2, 1., 3., 6., 12+d/2]
    for lo, hi in zip(edges[:-1], edges[1:], strict=True):
        z = lo+(hi-lo)*(x+1)/2
        p = np.exp(-.5*(z-d/2)**2)
        q = np.exp(-.5*(z+d/2)**2)
        axis.extend(z)
        quadrature.extend(a*(hi-lo)/2*(p+q)/sqrt(2*pi))
    z = np.array(axis)
    w = np.array(quadrature)
    assert abs(w.sum()-1) < 3e-14
    b = np.cosh(z*d/2)**(-2)
    v = np.tanh(z*d/2)

    def curve(e):
        c, s = cos(e/4), sin(e/4)
        g = np.hypot(v*c, s)
        q = .5*np.dot(w, b*c*c/(1+g))
        slope = -.125*s*c*np.dot(w, b/g) if e > 0 or d > 0 else -.125
        return q, slope
    return curve


def contact(d, n):
    curve = normal(d, n)
    q0, slope = curve(0.)
    assert abs(q0-.5*erfc(d/sqrt(8))) < 8e-15
    assert abs(slope) < 1e-13
    lo, hi = .0001, 2*pi
    for _ in range(70):
        e = (lo+hi)/2
        q, slope = curve(e)
        if e*slope < q-q0:
            lo = e
        else:
            hi = e
    q, slope = curve(hi)
    assert abs(q-q0-hi*slope) < 1e-14
    tangent = slope
    for e in np.linspace(0, 2*pi, 1501):
        qe, dq = curve(e)
        assert qe >= q0+e*tangent-1e-13
        if e >= hi:
            assert dq >= slope-1e-13
            slope = dq
    return np.array((hi, q0, q, curve(hi/2)[0], (q0+q)/2))


def hull():
    for e in np.linspace(0, 2*pi, 50):
        assert abs(normal(0., 36)(e)[0]-(1-sin(e/4))/2) < 1e-14
    for d in (.2, .5, 1., 2., 4., 6.):
        a = contact(d, 56)
        b = contact(d, 88)
        assert np.max(abs(a-b)) < 3e-10
        star, bare, whole, half, mix = b
        assert bare > half > mix > whole > 0
        print(f"d={d:3g} contact={star:.9f} vacuum={bare:.8f} "
              f"single={half:.8f} tagged={mix:.8f} at half contact")


def angular(e, L, n):
    # h=w^(-1/2); only the low angular subsystem is read in this test.
    x = mp.exp(-L)
    _, q, chi, _ = moments(x)
    b = float(x*q)
    ell = float(chi/b)
    h = exp(-L/2)
    scale = L/h
    R2 = b*scale*e/2
    s = pi/4
    y, weights = np.polynomial.legendre.leggauss(n)
    f = (1+np.cos(pi*y))/sqrt(3)
    df = -pi*np.sin(pi*y)/sqrt(3)
    assert abs(weights@(f*f)-1) < 1e-14
    # j=2 has one quantum, free of the sign of the angular momentum.
    cost = 4.
    for sign in (-1., 1.):
        t = sign*s/L+y/L**2
        r2 = R2*np.exp(2*t)
        # For psi=F(log r) exp(i ell R^2 log r + i m angle)/r,
        # keep both the derivative of 1/r and the angular kinetic term.
        kinetic = ((L**2*df-f)**2+(4+(ell*R2*np.expm1(2*t))**2)*f*f)/r2
        cost += (weights@(b*kinetic+r2/b*f*f)-2)/2
    # Translate both branches onto the same radial packet and cancel
    # the known carrier phases, then trace over the radial factor.
    diff = h*R2*np.exp(2*y/L**2)*np.sinh(2*s/L)
    cross = weights@(f*f*np.exp(-1j*diff))
    risk = .5-.25*abs(1-cross)
    return np.array((cost/scale, risk, abs(cross)))


def packets():
    for e in (1., pi, 2*pi):
        limit = np.array((e, .5*(1-sin(e/4)), 1.))
        errors = []
        for L in (16, 32, 64, 128, 256):
            result = angular(e, L, 64)
            assert np.max(abs(angular(e, L, 92)-result)) < 1e-11
            errors.append(np.max(abs(result-limit)))
            print(f"e={e:.6f} log w={L:3d} cost/scale={result[0]:.8f} "
                  f"angular error={result[1]:.9f} visibility={result[2]:.9f}")
        assert errors[-1] < .004 and errors[-1] < .1*errors[0]


if __name__ == "__main__":
    mp.mp.dps = 55
    hull()
    packets()
