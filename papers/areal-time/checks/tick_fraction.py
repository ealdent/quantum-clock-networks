"""Boundary-weight tests for Section 19.6 and Appendix F.

Integrate a normalized trial with the true derivative, independently
sort the cost at quadrature nodes and compare with the two boundary
layers. The estimates are for a limiting one-tick angular trial.
"""
from math import pi, sin, sqrt
from functools import lru_cache

import numpy as np


@lru_cache(None)
def unit_grid(n):
    x, weights = np.polynomial.legendre.leggauss(n)
    return (x+1)/2, weights/2


def tail_mean(cost, wt, fraction):
    order = np.argsort(-cost)
    width = wt[order]
    right = np.cumsum(width)
    take = np.diff(np.r_[0., np.minimum(fraction, right)])
    return cost[order] @ take/fraction


def triangle(fraction, t):
    r = np.minimum(t, 1-t)
    x = np.minimum(fraction/2, r)
    return x/2-x*x/(2*fraction), np.sign(.5-t)*(.5-x/fraction)


def motion(phase, prob, radius, angle, t, green, derivative, step):
    # The baseline is the real geodesic through the two endpoint
    # columns. Compare direct speed to its exact decomposition.
    u = t[:, None]
    endpoint = np.exp(-1j*phase)
    base = (np.sin((1-u)*angle)+np.sin(u*angle)*endpoint)/sin(angle)
    tangent = angle*(-np.cos((1-u)*angle)+np.cos(u*angle)*endpoint)/sin(angle)
    assert max(abs(abs(base)**2 @ prob-1.)) < 4.e-14
    assert max(abs(abs(tangent)**2 @ prob-angle**2)) < 4.e-14
    cost = radius/2+step**2/(2*radius)
    mean = cost @ prob
    factor = 1-2*angle*np.outer(green, cost-mean)
    raw = base*factor
    draw = tangent*factor-2*angle*base*np.outer(derivative, cost-mean)
    norm = np.sqrt(abs(raw)**2 @ prob)
    v = raw/norm[:, None]
    dv = (draw-v*((v.conj()*draw).real @ prob)[:, None])/norm[:, None]
    assert max(abs(abs(v)**2 @ prob-1.)) < 5.e-14
    assert max(abs((v.conj()*dv).real @ prob)) < 4.e-14
    extra = (abs(dv-tangent)**2-angle**2*abs(v-base)**2) @ prob
    return abs(v)**2 @ (cost*prob), abs(dv)**2 @ prob, extra


def reliable(angle, fraction):
    # The angular law at exact one-tick reliability is uniform.
    x, prob = unit_grid(80)
    phi = x*pi
    lo, hi = 0., 1.
    for _ in range(56):
        k = (lo+hi)/2
        if prob @ np.sin(k*phi/2)**2 < sin(angle/2)**2:
            lo = k
        else:
            hi = k
    k = (lo+hi)/2
    r = pi/sqrt(3)
    samples, weight = unit_grid(25)
    # Reflection about 1/2 preserves local speed and the scalar cost.
    t = np.r_[samples*fraction, fraction+(1-fraction)*samples]/2
    wt = np.r_[weight*fraction, weight*(1-fraction)]
    g, dg = triangle(fraction, t)
    assert abs(wt @ dg**2-fraction/12) < 2.e-14
    assert abs(weight @ g[:len(weight)]-fraction/12) < 2.e-14
    cost, speed, extra = motion(k*phi, prob, r*(1-k), angle,
                                t, g, dg, (1-k)*phi)
    total_speed = sqrt(wt @ speed)
    assert abs(wt @ extra+angle**2-total_speed**2) < 2.e-14
    worst = tail_mean(cost, wt, fraction)
    assert abs(worst-weight @ cost[:len(weight)]) < 1.e-13
    return total_speed, worst


def compare():
    radius = pi/sqrt(3)
    for fraction in (.1, .5, .85, 1.):
        slope = sqrt(1+fraction*pi**2/45)
        observed = []
        for u in (.02, .01, .005, .0025):
            b, cost = reliable(u, fraction)
            observed.append((radius-cost)/b)
        extrap = 2*observed[-1]-observed[-2]
        assert abs(extrap-slope) < 1.e-5
        print(f"fraction={fraction:.2f}  linear={slope:.9f}  extrapolated={extrap:.9f}")

    for lam in (.25, 1., 4., 9.):
        target = 1/30+lam*pi**2/90
        observed = []
        for u in (.04, .02, .01, .005, .0025):
            b, cost = reliable(u, lam*u*u)
            observed.append((radius-cost-b)/b**3)
        extrap = 2*observed[-1]-observed[-2]
        assert abs(extrap-target) < .001
        assert abs(observed[-1]-target) < abs(observed[0]-target)
        print(f"l/B^2 -> {lam:.2f}  cubic={target:.9f}  extrapolated={extrap:.9f}")


if __name__ == "__main__":
    compare()
