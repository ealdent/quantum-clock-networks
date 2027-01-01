"""Two-mark Hamiltonian with one common decomposition of the clock.

This integrates exact finite-separation Bessel transfers. A search over
two-state decompositions is checked by a supporting plane on a fine
independent probability grid. The grid check is not an extremum proof.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from spread import pair


def measures(h, n):
    z, w = np.polynomial.legendre.leggauss(n)
    y = (z+1)/(1-z)
    k0 = np.sqrt(y*y+.25)/2
    k1 = np.sqrt(y*y+np.exp(-2*h)/4)/2
    d = np.array([float(pair(mp.mpf(t), mp.mpf(h))[0]) for t in y])
    weights = 4*w/(1-z)**2
    return k0, k1, k0*k1*d, weights


def test(h, a, r, n):
    k0, k1, excess, weights = measures(h, n)

    def price(q, c2):
        m = k1+(k0-k1)*q
        t = excess*c2
        return t/(np.sqrt(m*m+t)+m)@weights

    def single(q):
        return price(q, q*(1-q))

    def chord(s):
        b = r-s*a
        mid = (.5-b*s)/(1+s*s)
        dx = np.sqrt(mid*mid-b*b/(1+s*s))
        x, y = mid-dx, mid+dx
        p = (y-a)/(2*dx)
        assert 0 <= p <= 1
        assert abs(p*x+(1-p)*y-a) < 1e-13
        assert min(b+s*x, b+s*y) >= -1e-14
        return p*single(x)+(1-p)*single(y), x, y, p

    left, right = -r/(1-a), r/a
    grid = np.linspace(left, right, 253)
    j = np.argmin([chord(s)[0] for s in grid])
    assert 0 < j < len(grid)-1
    lo, hi = grid[j-1], grid[j+1]
    for _ in range(65):
        i, k = (2*lo+hi)/3, (lo+2*hi)/3
        if chord(i)[0] < chord(k)[0]:
            hi = k
        else:
            lo = i
    opt, x, y, p = chord((lo+hi)/2)
    mixed = np.array([x, y])
    off = np.sqrt(mixed*(1-mixed))
    assert abs(np.dot([p, 1-p], off)-r) < 2e-13

    def slope(q):
        m = k1+(k0-k1)*q
        return ((m*(k0-k1)+excess*(.5-q))/np.sqrt(m*m+excess*q*(1-q))-(k0-k1))@weights

    # Infer the dual from the common tangencies, then check it against
    # both contacts and many other pure states (including basis states).
    deriv = (.5-mixed)/off
    dual = (slope(x)-slope(y))/(deriv[0]-deriv[1])
    lin = slope(x)-dual*deriv[0]
    assert dual > 0
    lower = lambda q: opt+dual*(np.sqrt(q*(1-q))-r)+lin*(q-a)
    assert max(abs(single(q)-lower(q)) for q in mixed) < 1e-8
    knots = np.linspace(0, 1, 12001)
    slack = single(knots[:, None])-lower(knots)
    assert np.min(slack) > -1e-8

    relaxed = price(a, r*r)
    equal_off = chord(0)[0]
    assert relaxed < opt < equal_off < single(a)
    print(f"n={n}, diagonal {a}, coherence {r}, relaxed {relaxed:.10g}, "
          f"common {opt:.10g}, fixed off-diagonal {equal_off:.10g}, "
          f"contacts {x:.7g}, {y:.7g}, first weight {p:.7g}")
    return np.array([relaxed, opt, equal_off, x, y, p])


if __name__ == "__main__":
    mp.mp.dps = 110
    for a, r in ((.5, .28), (.75, .18)):
        coarse = test(np.log(3.), a, r, 72)
        dense = test(np.log(3.), a, r, 144)
        np.testing.assert_allclose(coarse, dense, rtol=2e-4)
    print("PASS collective price, common tangencies and independently sampled supporting plane")
