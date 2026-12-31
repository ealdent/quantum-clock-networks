"""Reproduce the finite-resource calculations in the draft with NumPy.

Use m preparations and up to B disjoint comparisons per preparation.
full=True grants raw amplitudes on up to 2*B individual doublets.
The design radius is a bound up to constants, not a simulated error.
"""
from __future__ import annotations

from dataclasses import dataclass
import math

import numpy as np


@dataclass
class Design:
    k: np.ndarray
    d: np.ndarray
    eps: np.ndarray
    n: np.ndarray
    v: np.ndarray
    delta: float

    @property
    def w(self):
        return self.n * self.v


def allocate(u, d, m, b):
    """Solve the capped concave program using its scalar multiplier."""
    if b >= u.size:
        return np.full_like(u, float(m))
    if not np.any(d):
        n = np.zeros_like(u)
        n[np.argsort(-u, kind="stable")[:b]] = m
        return n
    if np.count_nonzero(u) <= b:
        return np.where(u > 0, float(m), 0.0)
    lo, hi = 0.0, u.max()
    for _ in range(90):
        tau = (lo + hi) / 2
        n = np.clip((u / tau - 1) / d, 0, m)
        if n.sum() > m*b:
            lo = tau
        else:
            hi = tau
    return np.clip((u / hi - 1) / d, 0, m)


def design(N, m, B, p, E, eta=0.0, s=0.0, *, full=False):
    if not (N >= 2 and m >= 1 and B >= 1 and p >= 0 and E >= 0 and 0 <= eta <= .5 and s >= 0):
        raise ValueError("outside the finite-design theorem")
    k = np.arange(1, N+1, dtype=float) if full else np.arange(1, N//2+1, 2, dtype=float)
    b = 2*B if full else B
    d, eps = E*k**(-float(p)), eta*k**(-float(s))

    def solve(delta):
        u = np.maximum(delta / k**2 - eps, 0)
        n = allocate(u, d, m, b)
        v = u / (1+d*n)
        return np.sum(n*u*v), n, v

    if eta == 0:
        value, n, v = solve(1.0)
        delta = 1 / math.sqrt(value)
        v = v * delta
    else:
        lo, hi = 0.0, 1.0
        while solve(hi)[0] < 1:
            hi *= 2
        for _ in range(65):
            mid = (lo+hi)/2
            if solve(mid)[0] < 1:
                lo = mid
            else:
                hi = mid
        delta = hi
        _, n, v = solve(delta)
    return Design(k, d, eps, n, v, delta)


def check_certificate(a, m, b):
    assert np.all((0 <= a.n) & (a.n <= m))
    assert a.n.sum() <= m*b*(1+1e-12)
    charge = np.sum(a.d*a.w**2)
    noise = np.sum(a.n*a.v**2)
    assert abs(charge + noise - 1) < 2e-10
    assert abs(a.delta*np.sum(a.w/a.k**2) - np.sum(a.w*a.eps) - 1) < 2e-9
    # The strongest permitted competitor uses the b largest residuals.
    competing = m*np.sum(np.sort(a.v**2)[-b:])
    assert charge + competing <= 1+2e-8, (charge, competing)


def check_lower(a, m, B, p, E):
    x, y = 1., 1.+min(1., a.delta)
    r, s = [np.sqrt(1+z/(4*a.k**2)) for z in (x, y)]
    g = np.minimum(s/r, 1+a.eps)
    z = np.maximum(g*r, s-a.d*a.w/8)
    # Use high-accuracy deficits rather than 1 minus a product near one.
    cost = np.sum(a.k**p*(s-z)**2/(s*z))
    deficit = ((z/g-r)/(r+z/g))**2
    loss = m * np.sum(np.sort(deficit)[-2*B:])
    assert cost <= E/64 + 1e-10, (cost, E)
    assert loss <= 1/256 + 1e-10, loss
    assert np.all((g >= 1) & (g <= 1+a.eps))


def meter(k, theta):
    """Analytic exponential average, with a series for nearly equal rates."""
    k = np.asarray(k, dtype=float)
    r, s = [np.sqrt(1+theta/(4*j**2)) for j in (k, 2*k)]
    d = (3*theta/(16*k**2))/(s*(r+s))
    out = np.empty_like(d)
    close = d < .01
    z = d[close]
    out[close] = .5 + sum((-1)**(i+1)*z**i/((i+1)*(i+2)) for i in range(1, 10))
    z = d[~close]
    out[~close] = (1+z)*(z-np.log1p(z))/z**2
    return out


def decode(a, L, score):
    """Clip by bisection. score is the sum over slots, not an average."""
    lo, hi = 0., L
    for _ in range(60):
        x = (lo+hi)/2
        if np.sum(a.w*meter(a.k, x)) < score:
            lo = x
        else:
            hi = x
    return (lo+hi)/2


def check_meter():
    rng = np.random.default_rng(24072006)
    k = np.array([1., 3., 5.])
    for x in (.25, 4., 20.):
        # Raw Gaussian doublets, no scaled-coordinate readout.
        r, s = [np.sqrt(1+x/(4*j**2)) for j in (k, 2*k)]
        u, v = [rng.standard_normal((200000, 3, 2))/np.sqrt(2*j*rate/math.sqrt(x))[:, None]
                for j, rate in [(k, r), (2*k, s)]]
        a = k*(u**2).sum(axis=2)
        b = 2*k*(v**2).sum(axis=2)
        assert np.max(abs((a <= b).mean(axis=0) - r/(r+s))) < .005
        assert np.max(abs((b/(a+b)).mean(axis=0) - meter(k, x))) < .004
        gain = np.exp(rng.uniform(-15, 15, size=(len(a), 1)))
        assert np.allclose(b/(a+b), b*gain/(a*gain+b*gain), rtol=2e-15, atol=0)
        assert np.all((a <= b) == (a*gain <= b*gain))
    a = design(24, 5000, 3, 4, 1)
    for x in (0, 1e-5, 2, 11, 20):
        assert abs(decode(a, 20, np.sum(a.w*meter(a.k, x))) - x) < 1e-10
    assert decode(a, 20, -1) < 1e-15 and decode(a, 20, 1e30) == 20


def main():
    check_meter()
    count = 0
    for N, m, B in [(2, 1, 1), (5, 250, 2), (26, 10000, 1), (111, 5000, 8), (48, 8000, 50)]:
        for p, E, eta, s in [(0., 1., 0., 0.), (3., 0., .3, 2.), (3., 2., 0., 0.),
                             (4., .5, 0., 0.), (4.5, 1., .1, 3.), (6., .01, .1, 1.)]:
            full = design(N, m, B, p, E, eta, s, full=True)
            pair = design(N, m, B, p, E, eta, s)
            check_certificate(full, m, 2*B)
            check_certificate(pair, m, B)
            check_lower(full, m, B, p, E)
            assert pair.delta <= 5**max(s, (1+max(p, 1))/2)*full.delta
            if s <= 2:
                assert full.delta >= eta
            count += 1
    print(f"PASS raw meter, arbitrary common gains, clipping, {count} paired designs and adversaries")
    print("p=4, E=1, large band. Full-data design radius vs preparation count")
    for b, exponent in [(1, -.1), (2**18, -.125)]:
        N = 2**18
        values = []
        for m in [2**40, 2**50, 2**60]:
            a = design(N, m, b, 4., 1., full=True)
            check_certificate(a, m, 2*b)
            values.append(a.delta)
        slope = math.log2(values[-1]/values[0])/20
        print(f"B={b}: {values[0]:.8f} {values[1]:.8f} {values[2]:.8f} slope {slope:.6f}")
        assert abs(slope-exponent) < .001
    print("PASS predicted exponents")


if __name__ == "__main__":
    main()
