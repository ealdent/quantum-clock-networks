"""Exact nonvanishing minors for the finite real quadratic-field test.

A rank lower bound by reduction of a polynomial witness at sqrt(2) -> 439
modulo 1009. All entries used for row operations are kept in [0,p).
The bound is on the real rank by contraposition. No float data enter.
"""
from itertools import combinations_with_replacement
from math import isqrt
import numpy as np

p = 1009
root = 439
assert all(p%i for i in range(2, isqrt(p)+1)) and root**2 % p == 2


def fields(k):
    for a, b, c in combinations_with_replacement(range(k), 3):
        if a < b:
            yield b, a, c, a, b, c
        if b < c:
            yield c, a, b, a, b, c


def panel(n, weights):
    """Rational unit-circle parameters from a fixed integer recurrence.
    """
    k = 2*len(weights)
    basis = tuple(fields(k))
    assert len(basis) == k*(k*k-1)//3
    m = np.zeros((k*n, len(basis)+n), dtype=np.int64)
    seed = 29
    for h in range(n):
        x, y = [], []
        for w in weights:
            seed = (seed*16807) % 2147483647
            t = seed % 97
            while (1+t*t) % p == 0:
                t += 1
            d = pow(1+t*t, -1, p)
            a, b = (1-t*t)*d % p, 2*t*d % p
            x.extend([a, b])
            y.extend([-w*b % p, w*a % p])
        # B(x)=ell_x y: the additional column is private to that sample.
        for j, (r, a, b, s, c, e) in enumerate(basis):
            m[k*h+r, j] = x[a]*x[b] % p
            m[k*h+s, j] = -x[c]*x[e] % p
        m[k*h:k*(h+1), len(basis)+h] = y
    return m


def rank(m):
    rows = []
    cols = []
    idx = list(range(len(m)))
    for c in range(m.shape[1]):
        k = len(rows)
        choices = np.flatnonzero(m[k:, c])
        if not choices.size:
            continue
        r = k+int(choices[0])
        idx[k], idx[r] = idx[r], idx[k]
        m[[k, r]] = m[[r, k]]
        rows.append(idx[k])
        cols.append(c)
        scale = pow(int(m[k, c]), -1, p)
        m[k, c:] = (m[k, c:]*scale) % p
        # Absolute value before reduction is at most 1009^2.
        m[k+1:, c:] = (m[k+1:, c:]-m[k+1:, [c]]*m[k, c:]) % p
    return rows, cols


def certificate(weights):
    k = 2*len(weights)
    required = k*(k*k-4)//3
    n = (required+k-3)//(k-2)
    a = panel(n, weights)
    rows, cols = rank(a.copy())
    assert len(set(rows)) == len(set(cols)) == len(rows)
    print("dimension, settings, rank, target, squared radii",
          1+len(weights), n, len(rows)-n, required, weights)
    assert len(rows) == n+required
    b = a[np.ix_(rows, cols)]
    assert len(rank(b)[0]) == n+required


if __name__ == "__main__":
    for d in range(3, 8):
        certificate([1]*(d-1))
    certificate([1, 1, 2-root, 2+root])

