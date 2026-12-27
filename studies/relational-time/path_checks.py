"""Finite checks of the growing-path bounds and convergence for a three-link path."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import comb, exp, sqrt


def test(k, length):
    weights = [comb(k, i) for i in range(k+1)]
    grouped = defaultdict(dict)
    for counts in product(range(k+1), repeat=length):
        w = 1
        for i in counts:
            w *= weights[i]
        y = tuple(z - counts[0] for z in counts[1:])
        grouped[y][counts[0]] = w
    dim = 2**(k*length)
    j = Fraction(0)
    avg = [0.] * (k+1)
    for by_index in grouped.values():
        count = sum(by_index.values())
        mean = sum(i*w for i, w in by_index.items())
        second = sum(i*i*w for i, w in by_index.items())
        j += 4 * Fraction(second*count - mean*mean, dim*count)
        for i, wi in by_index.items():
            for m, wm in by_index.items():
                if m > i:
                    avg[m-i] += sqrt(wi*wm) / dim
    gaussian = 0
    for s in range(1, k+1):
        h = sum(sqrt(a*b) for a, b in zip(weights, weights[s:])) / 2**k
        assert abs(h**length - avg[s]) < 1.e-10
        gaussian += 2*s*s*exp(-length*s*s/(2*k))
    assert avg[1]**2/(1-avg[1]**2) <= float(j) + 1.e-10
    assert float(j) <= gaussian + 1.e-10 and j <= Fraction(k, length)
    return j


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions are disabled. Run without -O.")
    for k in range(1, 6):
        for length in range(1, 7):
            test(k, length)
    print("Exact conditional variances and both finite bounds checked for K=1..5, L=1..6")
    for k in [1, 2, 4, 8, 16, 32]:
        print(f"L=3 K={k:2d} efficiency {float(test(k, 3)*3/k):.7f}")
