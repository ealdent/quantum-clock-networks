"""Discrete preparation phases. Finite phase matching and lattice costs.

All angles use radians. The residue calculations divide excitation by 2*pi.
The numerical minimizations test the formulas, not the asymptotic reduction.
"""
from math import pi, sqrt, ceil
import numpy as np


def same_phases():
    # Construct two finite laws of E-C by recurrence on a two-dimensional
    # torus. Include the difference between the two nonzero phase shifts.
    omega = np.array([1., sqrt(2.), sqrt(2.)-1])

    def g(t):
        v = np.exp(1j*np.outer(omega, np.atleast_1d(t)))-1
        return np.vstack((v.real, v.imag))

    basis = np.array([.81, 1.57, 3.81, 6.13, 8.7, 10.12])
    matrix = g(basis)
    assert np.linalg.cond(matrix) < 60
    # Pell recurrence supplies a near-return of both phases.
    p, q = 1, 1
    while q < 10**7:
        p, q = p+2*q, p+q
    assert abs(p*p-2*q*q) == 1
    step = .001
    time = 2*pi*q-step
    delta = 2.e-15
    correction = np.linalg.solve(matrix, g(-delta)-delta*g(time)/step).ravel()
    signed = np.r_[delta/step, correction]
    signed = np.r_[signed, -signed.sum()]
    x = np.r_[time, basis, 0.]
    pos = np.maximum(signed, 0.)
    neg = np.maximum(-signed, 0.)
    assert abs(pos.sum()-neg.sum()) < 1.e-25
    assert max(abs(g(x) @ (pos-neg)-g(-delta).ravel())) < 1.e-24
    low = (-delta+neg @ x)/(1+neg.sum())
    high = (pos @ x)/(1+pos.sum())
    # The reduction is too small to observe after adding back the full
    # shell price at machine precision. Work in increments throughout.
    frac = delta/(2*pi)/(1+sqrt(1-delta/(2*pi)))
    assert low < -delta/2 and high >= 0
    assert (1-frac)*low+frac*high < -delta/3


def cost(s, r, d):
    """Use the exact integral of each active tail indicator."""
    k = np.arange(ceil(1/(s*d)))
    return s+r+d*np.maximum(0., 1-np.sqrt(s*(r+k*d))).sum()


def residue_min(s, d):
    """Convex minimization over the offset at fixed radius."""
    lo, hi = 0., d
    for _ in range(64):
        mid = (lo+hi)/2
        k = np.arange(ceil(1/(s*d)))
        a = mid+k*d
        slope = 1-d*sqrt(s)*np.sum(a[s*a < 1]**(-.5))/2
        if slope < 0:
            lo = mid
        else:
            hi = mid
    r = (lo+hi)/2
    return cost(s, r, d), r


def min_cost(d):
    # s <= 1/6 would cost more than the constant shell even without rounding.
    lo, hi = 1/6, 1.
    for _ in range(50):
        a, b = (2*lo+hi)/3, (lo+2*hi)/3
        if residue_min(a, d)[0] < residue_min(b, d)[0]:
            hi = b
        else:
            lo = a
    s = (lo+hi)/2
    best, r = residue_min(s, d)
    return best, s, r


def direct():
    # Verify by rounding every point of a fine angular quadrature. Conditional
    # phase moments should be constant at all integer multiples of 1/d.
    rng = np.random.default_rng(391873)
    n = 50000
    u = (np.arange(n)+.5)/n
    for _ in range(40):
        s = rng.uniform(.18, 1.)
        d = rng.uniform(.12, 4.)
        r = rng.uniform(0, d)
        y = s+u**2/s
        z = s+r+d*np.ceil((u**2/s-r)/d)
        assert np.all(z >= y) and np.all(z < y+d)
        assert abs(z.mean()-cost(s, r, d)) < (1/s+d)/n
        for j in (1, 2, 4):
            assert max(abs(np.exp(2j*pi*j*(z-s-r)/d)-1)) < 3.e-12
        t, v = rng.uniform(.18, 1.), rng.uniform(0, d)
        assert cost((s+t)/2, (r+v)/2, d) <= (cost(s, r, d)+cost(t, v, d))/2+1.e-14


def transition():
    a = sqrt(2)-1
    for s in np.linspace(a, 1., 28):
        assert abs(cost(s, s, 2.)-2) < 2.e-15
    for d in (2.5, 2., 1.999, 1.98, 1.5, 1., .5, .2, .02):
        value, s, r = min_cost(d)
        print(f"spacing={1/d:10.6f}  price={2*pi*value:.9f}  s={s:.7f}  r={r:.7f}")
        assert 2/sqrt(3) < value <= 2+2.e-8
        if d >= 2:
            assert value >= 2-1.e-10
        else:
            assert value < 2 and value <= 2/sqrt(3)+d/2+1.e-10
        if 1 <= d < 2:
            delta = 2-d
            assert abs(value-(2-(1-a)*delta)) <= delta**2
            t = a+delta/2
            assert abs(cost(t, t, d)-(2-(1-a)*delta+delta**2/2)) < 1.e-14


if __name__ == "__main__":
    same_phases()
    direct()
    transition()
    print("finite phase matching, direct lifts, inverse spacing and corner OK")
