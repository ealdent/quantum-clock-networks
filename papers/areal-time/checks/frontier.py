"""Synthetic numerical checks for the sharp endpoint risk.

Enumerate extreme two-point laws for a linear moment constraint. In
addition, check the sharp probability against a family of decisions by
an independent finite minimax calculation on the endpoint experiment.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from normal import dual, threshold


def constrained_max(cost, value, budget=0.):
    """Maximize mean value at a bounded mean cost on the supplied grid."""
    cost = np.asarray(cost)-budget
    value = np.asarray(value)
    low = cost <= 0
    best = np.max(value[low])
    if np.all(low):
        return best
    left, right = cost[low, None], cost[None, ~low]
    mixed = (right*value[low, None]-left*value[None, ~low])/(right-left)
    return max(best, np.max(mixed))


def finite_game():
    # Both data symbols admit a different action. Optimize over those
    # actions without requiring reflection symmetry or affine shrinkage.
    grid = np.linspace(0, 1, 201)
    a, b = grid[:, None], grid[None, :]
    for p in [0., .015, .1, .155, .25, .375, .46, .5, .8, 1.]:
        risk0 = np.maximum(a*a, (1-p)*a*a+p*b*b)
        risk1 = np.maximum((1-b)**2, (1-p)*(1-b)**2+p*(1-a)**2)
        best = np.min(np.maximum(risk0, risk1))
        r = min(.5, p)
        np.testing.assert_allclose(best, r*(1-r), rtol=0, atol=1.e-14)
        # All possible true labels on the grid, arbitrary output law
        # subject to its conditional first absolute moment.
        actions = r+(1-2*r)*grid
        upper = max(constrained_max(abs(grid-x), (actions-x)**2, p) for x in grid)
        np.testing.assert_allclose(upper, best, rtol=0, atol=1.e-14)


def slopes(s, c):
    """Slope sum from trig functions, including the zero-frequency limit."""
    c = np.asarray(c)
    result = np.zeros_like(c)
    for t in (s, 1-s):
        pos, neg = c > 0, c < 0
        k = np.sqrt(c[pos])
        result[pos] += k/np.tan(k*t)
        k = np.sqrt(-c[neg])
        result[neg] += k/np.tanh(k*t)
        result[c == 0] += 1./t
    return result


def readout(s, e, d):
    p = dual(s, e, d)
    a, b, target = map(float, (p.alpha, p.beta, p.share))
    z = np.linspace(0., 1., 501)
    price = slopes(float(s), a-(a-b)*z*z)
    p2 = constrained_max(price, z*z)
    p1 = constrained_max(price, z)
    np.testing.assert_allclose(p2, target, atol=3.e-7, rtol=0)
    # The endpoint inequality on every absolute error bin.
    if b < 0:
        assert p1 <= target+np.sqrt(a/(a-b))+3.e-7
    assert p1 >= p2-1.e-12
    w = min(.5, target)
    risk = constrained_max(price, (w+(1-2*w)*z)**2)
    assert risk >= w*(1-w)-3.e-7
    return target, p1, risk, a-b


def moment_transition():
    s = mp.mpf(".1")
    limit = 16/(27*(2*mp.pi**2/(1-s)**3)**2)
    for factor in (mp.mpf(".09"), mp.mpf(1), mp.mpf(9)):
        for frac in ("1e-2", "1e-4", "1e-6"):
            gap = mp.mpf(frac)
            p, first, risk, _ = readout(s, factor*limit*gap**3, threshold(s)-gap)
        expected = float(mp.sqrt(factor)/(1+mp.sqrt(factor)))
        np.testing.assert_allclose([p, first], [expected, expected], atol=4.e-6, rtol=0)
        w = min(.5, expected)
        np.testing.assert_allclose(risk, w*(1-w), atol=3.e-6, rtol=0)
        print("ratio to transition, conditional probability, normalized MSE",
              float(factor), p, risk)
    # Approach a moving endpoint fast enough that the optimizer has
    # bounded spectral separation and the large-negative lemma need not apply.
    for s in map(mp.mpf, ("1e-3", "1e-5", "1e-7")):
        e, d = mp.sqrt(s), threshold(s)/4
        p, first, risk, t = readout(s, e, d)
    assert t < .01 and t/float(s) > 10.
    assert first-p < .04 and abs(risk-p*(1-p)) < .025
    print("small cut, dual parameter, first and second conditional moment bounds",
          float(s), t, first, p)


if __name__ == "__main__":
    with mp.workdps(56):
        finite_game()
        moment_transition()
    print("PASS sharp conditional risk and endpoint decisions")
