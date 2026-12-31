"""Exact ambiguity radii and a tail stress test for the clipped-power estimate.

The functions here specialize to the instantaneous frequency. For this
frequency the least costly pair of any given width ends at the upper label.
"""
from __future__ import annotations

import math
import numpy as np


def shifts(j, x, y):
    return .5 * np.log1p((y-x)/(4*j*j+x))


def prices(j, w, x, y, eps=None):
    """Costs for a calibrated unsheared reference and for raw positions."""
    ell = shifts(j, x, y)

    def bill(z):
        return np.sum(w * (2*np.sinh(z/4))**2)

    if eps is None:
        # The two big weighted sums can be nearly equal. Center their logs
        # by subtracting log(sum w) before evaluating the optimal offset.
        c = (np.log1p(np.sum(w*np.expm1(ell/2))/w.sum())
             - np.log1p(np.sum(w*np.expm1(-ell/2))/w.sum()))
        return bill(ell), bill(ell-c)
    h = 2*np.arctanh(eps)
    lo, hi = ell.min(), ell.max()
    for _ in range(75):
        c = (lo+hi)/2
        z = ell-c-np.clip(ell-c, -h, h)
        if np.sum(w*np.sinh(z/2)) > 0:
            lo = c
        else:
            hi = c
    return bill(ell), bill(np.maximum(abs(ell-(lo+hi)/2)-h, 0))


def radii(N, p, E, L, eps=None):
    j = np.arange(1, N+1, dtype=float)
    w = j**p
    result = []
    for i in (0, 1):
        lo, hi = 0., L
        for _ in range(58):
            delta = (lo+hi)/2
            if prices(j, w, L-delta, L, eps)[i] <= E:
                lo = delta
            else:
                hi = delta
        result.append(lo/2)
    return result


def verify_prices():
    rng = np.random.default_rng(842)
    for N in [1, 2, 9, 32]:
        j = np.arange(1, N+1, dtype=float)
        for p in (0, 3, 4, 7):
            w = j**p
            x, y = sorted(rng.uniform(.1, 8, 2))
            a, b = prices(j, w, x, y)
            z = prices(j, w, x, y, np.zeros_like(w))[1]
            assert math.isclose(b, z, rel_tol=3e-13, abs_tol=1e-25)
            assert 0 <= b <= a
            eps = rng.uniform(0., .1, N)/j**2
            a, b = prices(j, w, x, y, eps)
            for t in np.arange(1, 6):
                q, r = prices(j, w, x+t, y+t, eps)
                assert q <= a + 1e-16 and r <= b + 1e-16
            # Check the pairwise floor using the two common minimizing
            # physical powers in independent coordinates.
            ell = shifts(j, x, y)
            u = np.exp(-ell/2)
            assert math.isclose(a, np.sum(w*(1-u)**2/u), rel_tol=2e-11)
    print("PASS gain optimum, individual floors and endpoint contraction")
    print("instantaneous, E=1/8, L=4, p=4, ideal relative gains")
    print("      N   calibrated   raw gain     ratio      predicted asymptotic radii")
    for N in (8, 32, 128, 512, 2048, 8192, 32768):
        q, r = radii(N, 4, 1/8, 4)
        q0 = 8*math.sqrt(1/(8*N))
        print(f"{N:7}  {q:11.7f}  {r:10.7f}  {r/q:8.5f}       {q0:.7f}  {1.5*q0:.7f}")
    assert abs(q/q0-1) < .0002 and abs(r/q-1.5) < .0002
    for p in (3, 3.5, 4, 5, 7):
        j = np.arange(1, 120001, dtype=float)
        w = j**p
        W = np.sum(w/j**4)
        Wperp = W - np.sum(w/j**2)**2/w.sum()
        q, r = prices(j, w, .4, 2.2)
        # p=3 has slowly vanishing log remainders at the low end.
        err = abs(math.sqrt(q/r)/math.sqrt(W/Wperp)-1)
        assert err < {3: .005, 3.5: .001}.get(p, .0001), (p, err)
    print("PASS common-gain asymptotics at five exponents")


def tail_test():
    rng = np.random.default_rng(4004)
    n = 65536
    tau, rho = .15, 1.25
    alpha = tau**2/2
    # A mixture of reference and rare broad radial Gaussians.
    prob = 1/(2*n)
    means = np.array([1, 1+1/prob])/rho
    weights = np.array([1-prob, prob])
    P, Q = weights@means, weights@(1/means)
    K = rho*P + Q/rho
    assert abs(K-3) < .0001
    count = 0
    for scale in (1e-14, 1., 1e14):
        for _ in range(20):
            broad = rng.random(n) < prob
            canonical = rng.exponential(means[broad.astype(int)])
            u = np.sort(canonical*scale)
            V = u[math.ceil(n*(1-tau+alpha))-1]
            T = V/scale
            empirical = np.minimum(u, V).mean()/scale
            estimate = empirical + alpha*T
            cdf = lambda t: weights @ (-np.expm1(-t/means))
            M = (weights*means) @ (-np.expm1(-T/means))
            assert cdf(T)**2 <= M*Q
            assert cdf(T) >= 1-tau and 1-cdf(T) >= tau*(1-tau)
            assert abs(empirical-M) <= alpha*T
            assert M <= estimate <= P/(1-tau)
            assert rho*estimate + 1/(rho*estimate) <= K/(1-tau)**2
            if not np.any(broad):
                count += 1
                assert abs(canonical.mean()/P - 1) > .45
    assert 18 <= count <= 52
    print(f"PASS 60 rare-tail trials over 28 gain decades. "
          f"{count} missed the rare component with >45% sample-mean error.")


if __name__ == "__main__":
    verify_prices()
    tail_test()
