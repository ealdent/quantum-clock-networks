"""Local phase estimator. Sum the joint agreement-count probabilities in the Bell experiment."""
from math import comb, isqrt, sqrt

import numpy as np

from check_clock_decision import law, local_readings, questions
from check_clock_pairing import same


def success(m, n):
    p = law(m, local_readings())[:, ::2]
    centers = p-.5
    squares = np.sum(centers**2, axis=1)
    same(squares, np.full(len(p), 1/16))
    counts = np.arange(2*n+1)
    coeff = np.array([comb(2*n, i) for i in counts], dtype=float)
    masses = coeff*(p[:, :, None]**counts)*((1-p[:, :, None])**(2*n-counts))
    same(masses.sum(axis=2), np.ones_like(p))
    sums = (counts-n)/2
    # The candidate centers have the same length, so maximizing their
    # scalar product is equivalent to minimizing the Euclidean distance.
    result = 0.
    for d in range(1-m, m):
        idx = [a+b for a, b in questions(m) if a-b == d]
        dots = (centers[idx, 0, None, None]*sums[None, :, None]
                + centers[idx, 1, None, None]*sums[None, None, :])
        best = dots.max(axis=0)
        wins = dots >= best-1e-11
        unique = wins.sum(axis=0) == 1
        for i, k in enumerate(idx):
            joint = np.outer(masses[k, 0], masses[k, 1])
            result += joint[wins[i] & unique].sum()
    return result/m**2


def check():
    for r in (2, 4, 10, 100):
        for budget in range(32*r, 32*r+10000):
            m = isqrt(budget//(8*r))
            n = 2*r*m**2
            c = (2*m-1)/m**2
            assert 4*n <= budget < 8*r*(m+1)**2
            assert 2*budget*c**2 <= 81*r
            same_power = 1-2*m*m/n
            assert abs(same_power - (1-1/r)) < 1e-13
            assert same_power/(4*sqrt(budget)) <= c
    print("40,000 integer budget and power checks, including setting-count jumps.")
    print("Bell clock pairs     settings    guaranteed    computed     stationary ceiling")
    for m, n in [(4, 8), (4, 32), (4, 128), (5, 200), (6, 288), (8, 176)]:
        actual = success(m, n)
        bound = max(0, 1-2*m*m/n)
        assert bound <= actual <= 1+1e-12
        shown = f"{actual:.6f}" if actual < .9999995 else ">.999999"
        print(f"{4*n:16d}     {m:8d}    {bound:10.5f}    {shown:>8}     {(2*m-1)/m**2:8.6f}")


if __name__ == "__main__":
    check()
