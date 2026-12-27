#!/usr/bin/env python3
"""Exact checks for the count of divisions. Integers and fractions only.

Complex numbers are pairs (real part, imaginary part) of fractions.
"""
from fractions import Fraction as F
from itertools import product
import random

random.seed(20261226)
ZERO, ONE, I = (F(0), F(0)), (F(1), F(0)), (F(0), F(1))


def add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conj(a):
    return (a[0], -a[1])


def inv(a):
    d = a[0] * a[0] + a[1] * a[1]
    return (a[0] / d, -a[1] / d)


def mm(a, b):
    out = []
    for row in a:
        new = []
        for j in range(len(b[0])):
            s = ZERO
            for k in range(len(b)):
                s = add(s, mul(row[k], b[k][j]))
            new.append(s)
        out.append(new)
    return out


def dagger(a):
    return [[conj(a[i][j]) for i in range(len(a))] for j in range(len(a[0]))]


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    w = [list(a[i]) + eye(n)[i] for i in range(n)]
    for c in range(n):
        p = next(r for r in range(c, n) if w[r][c] != ZERO)
        w[c], w[p] = w[p], w[c]
        s = inv(w[c][c])
        w[c] = [mul(s, x) for x in w[c]]
        for r in range(n):
            if r != c and w[r][c] != ZERO:
                f = w[r][c]
                w[r] = [sub(x, mul(f, y)) for x, y in zip(w[r], w[c])]
    return [row[n:] for row in w]


def rank(rows):
    rows = [list(r) for r in rows]
    rk = 0
    for c in range(len(rows[0]) if rows else 0):
        p = next((r for r in range(rk, len(rows)) if rows[r][c] != 0), None)
        if p is None:
            continue
        rows[rk], rows[p] = rows[p], rows[rk]
        for r in range(rk + 1, len(rows)):
            if rows[r][c] != 0:
                f = rows[r][c] / rows[rk][c]
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[rk])]
        rk += 1
    return rk


def small():
    return (F(random.randint(-4, 4)), F(random.randint(-4, 4)))


def vector(m, n):
    return [[small() for _ in range(n)] for _ in range(m)]


def generators(n):
    """A basis over the reals of the matrices K with K^dagger = -K."""
    out = []
    for k in range(n):
        g = [[ZERO] * n for _ in range(n)]
        g[k][k] = I
        out.append(g)
    for k in range(n):
        for l in range(k + 1, n):
            g = [[ZERO] * n for _ in range(n)]
            g[k][l], g[l][k] = ONE, (F(-1), F(0))
            out.append(g)
            g = [[ZERO] * n for _ in range(n)]
            g[k][l], g[l][k] = I, I
            out.append(g)
    return out


def real(a):
    return [part for row in a for x in row for part in x]


def unitary(n):
    """(1 - K)(1 + K)^-1 for a random K with K^dagger = -K. Exactly unitary."""
    k = [[ZERO] * n for _ in range(n)]
    for g in generators(n):
        c = F(random.randint(-3, 3), random.randint(1, 3))
        k = [[add(k[i][j], mul((c, F(0)), g[i][j])) for j in range(n)] for i in range(n)]
    one = eye(n)
    minus = [[sub(one[i][j], k[i][j]) for j in range(n)] for i in range(n)]
    plus = [[add(one[i][j], k[i][j]) for j in range(n)] for i in range(n)]
    u = mm(minus, inverse(plus))
    assert mm(u, dagger(u)) == one
    return u


def powers(a):
    """Traces of the powers of A A^dagger. They fix its characteristic polynomial."""
    g = mm(a, dagger(a))
    p, out = g, []
    for _ in range(len(g)):
        t = ZERO
        for i in range(len(g)):
            t = add(t, p[i][i])
        out.append(t)
        p = mm(p, g)
    return out


# --------------------------------------------------- dimension of one orbit
# The symmetries of one block move a vector A along X A + A Y with X, Y
# anti-Hermitian. For a typical A these directions span 2mn - min(m, n) real
# dimensions out of the 2mn of the block.
shapes = 0
for m, n in product(range(1, 5), repeat=2):
    best = 0
    for _ in range(3):
        a = vector(m, n)
        moves = [real(mm(x, a)) for x in generators(m)] + [real(mm(a, y)) for y in generators(n)]
        best = max(best, rank(moves))
    assert best == 2 * m * n - min(m, n), (m, n, best)
    shapes += 1

# ------------------------------------------------------------ the count
# Unit vectors of all blocks have 2 sum(mn) - 1 real dimensions. Removing the
# directions along the orbits leaves (B - 1) + sum(min(m, n) - 1).
lists = 0
for B in range(1, 4):
    for dims in product(product(range(1, 4), repeat=2), repeat=B):
        sphere = 2 * sum(m * n for m, n in dims) - 1
        orbit = sum(2 * m * n - min(m, n) for m, n in dims)
        assert sphere - orbit == (B - 1) + sum(min(m, n) - 1 for m, n in dims)
        lists += 1

# ---------------------------------------------------------- the labels
# The labels fill a polytope. Its corners put equal weight on the first t
# coefficients of one block. They are affinely independent, so the polytope
# has one dimension less than their number, which is the count again.
polytopes = 0
for B in range(1, 4):
    for r in product(range(1, 5), repeat=B):
        N = sum(r)
        corners = []
        for e, re in enumerate(r):
            start = sum(r[:e])
            for t in range(1, re + 1):
                corners.append([F(1, t) if start <= k < start + t else F(0) for k in range(N)])
        for c in corners:
            assert sum(c) == 1 and all(x >= 0 for x in c)
            for e, re in enumerate(r):
                block = c[sum(r[:e]):sum(r[:e]) + re]
                assert all(block[k] >= block[k + 1] for k in range(re - 1))
        diffs = [[x - y for x, y in zip(c, corners[0])] for c in corners[1:]]
        dim = rank(diffs) if diffs else 0
        assert dim == N - 1 == (B - 1) + sum(re - 1 for re in r)
        polytopes += 1

# ------------------------------------------------------- the invariants
# Unitaries on the two sides of a block leave the traces of the powers of
# A A^dagger as they are, and a diagonal vector moved by such unitaries gives
# back its squared coefficients.
moved = read = 0
for m, n in product(range(1, 4), repeat=2):
    for _ in range(3):
        a = vector(m, n)
        b = mm(mm(unitary(m), a), unitary(n))
        assert powers(a) == powers(b)
        moved += 1
    d = [F(random.randint(0, 5), random.randint(1, 5)) for _ in range(min(m, n))]
    diag = [[(d[i], F(0)) if i == j else ZERO for j in range(n)] for i in range(m)]
    b = mm(mm(unitary(m), diag), unitary(n))
    assert powers(b) == [(sum(x ** (2 * p) for x in d), F(0)) for p in range(1, m + 1)]
    read += 1

# ----------------------------------------------- two levels for clock and rest
# Blocks 00 and 11 with one level each: one free number. The vector
# (3/5)|00> + (4/5)|11> of the spectrum note and the vector |00> have
# different labels, so no symmetry that respects the division exchanges them.
assert (2 - 1) + (1 - 1) + (1 - 1) == 1
moving = (F(3, 5) ** 2, F(4, 5) ** 2)
still = (F(1), F(0))
assert sum(moving) == sum(still) == 1 and moving != still

print(f"orbits: {shapes} block shapes up to 4 by 4, the symmetries move a typical vector in "
      "2mn - min(m,n) real directions")
print(f"count: {lists} lists of up to three blocks, unit vectors minus orbits leave "
      "(B - 1) + sum(min(m,n) - 1)")
print(f"labels: {polytopes} polytopes of labels, corners affinely independent, dimension equal "
      "to the count")
print(f"invariants: {moved} vectors moved by exact unitaries keep the traces of all powers, "
      f"{read} diagonal vectors give back their coefficients")
print(f"two levels each: count 1, labels {moving[0]}, {moving[1]} and {still[0]}, {still[1]} "
      "differ")
