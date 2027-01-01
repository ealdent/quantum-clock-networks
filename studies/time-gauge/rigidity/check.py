#!/usr/bin/env python3
"""Exact checks for the rigidity of a finite clock. Integers and fractions only."""
from fractions import Fraction as F
from itertools import product


def mm(a, b, mod=None):
    n, m, r = len(a), len(b[0]), len(b)
    out = [[sum(a[i][k] * b[k][j] for k in range(r)) for j in range(m)] for i in range(n)]
    if mod:
        out = [[x % mod for x in row] for row in out]
    return out


def eye(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def free(h, s):
    """Clock matrix h on its own plus system matrix s on its own. Index (k, i) is k * n + i."""
    N, n = len(h), len(s)
    out = [[0] * (N * n) for _ in range(N * n)]
    for l, k, i, j in product(range(N), range(N), range(n), range(n)):
        out[l * n + i][k * n + j] = (h[l][k] if i == j else 0) + (s[i][j] if l == k else 0)
    return out


def frame(g):
    """One system matrix at each reading of the dial."""
    N, n = len(g), len(g[0])
    out = [[0] * (N * n) for _ in range(N * n)]
    for k, i, j in product(range(N), range(n), range(n)):
        out[k * n + i][k * n + j] = g[k][i][j]
    return out


def block(m, n, l, k):
    return [[m[l * n + i][k * n + j] for j in range(n)] for i in range(n)]


def scalar(b, mod=None):
    n = len(b)
    return all(((b[i][j] - (b[0][0] if i == j else 0)) % mod if mod else b[i][j] - (b[0][0] if i == j else 0)) == 0
               for i in range(n) for j in range(n))


def is_free(m, N, n, mod=None):
    """Some clock matrix on its own plus some system matrix on its own."""
    for l in range(N):
        for k in range(N):
            b = block(m, n, l, k)
            if l != k and not scalar(b, mod):
                return False
    d0 = block(m, n, 0, 0)
    for k in range(1, N):
        dk = block(m, n, k, k)
        if not scalar([[dk[i][j] - d0[i][j] for j in range(n)] for i in range(n)], mod):
            return False
    return True


def inv2(a, mod=None):
    det = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    if mod:
        di = pow(det % mod, -1, mod)
        return [[a[1][1] * di % mod, -a[0][1] * di % mod], [-a[1][0] * di % mod, a[0][0] * di % mod]]
    return [[F(a[1][1], det), F(-a[0][1], det)], [F(-a[1][0], det), F(a[0][0], det)]]


# ----------------------------------------------- every frame, over three elements
# Two readings joined by a clock matrix element, a two-level system, arithmetic
# modulo 3. All pairs of invertible frames are tried.
p = 3
mats = [[[a, b], [c, d]] for a, b, c, d in product(range(p), repeat=4)]
units = [m for m in mats if (m[0][0] * m[1][1] - m[0][1] * m[1][0]) % p]
assert len(units) == 48
h = [[0, 1], [1, 2]]
systems = [[[0, 1], [1, 0]], [[0, 0], [0, 1]], [[1, 1], [0, 1]], [[0, 1], [2, 0]], [[1, 0], [0, 1]]]
tried = kept = 0
for s in systems:
    H = free(h, s)
    s_is_number = scalar(s, p)
    for g0, g1 in product(units, repeat=2):
        W = frame([g0, g1])
        Wi = frame([inv2(g0, p), inv2(g1, p)])
        M = mm(mm(W, H, p), Wi, p)
        ratio = mm(g1, inv2(g0, p), p)
        aligned = scalar(ratio, p)
        tried += 1
        # Rigidity and its converse: the new constraint is free exactly when
        # the frame is the same at both readings up to a number.
        assert is_free(M, 2, 2, p) == aligned
        if aligned:
            kept += 1
            new_s = block(M, 2, 0, 0)
            old = mm(mm(g0, s, p), inv2(g0, p), p)
            # The system matrix is the old one in the new frame, plus a number.
            assert scalar([[new_s[i][j] - old[i][j] for j in range(2)] for i in range(2)], p)
            # It is a number only if it was one already.
            assert scalar(new_s, p) == s_is_number
assert tried == 5 * 48 * 48 and kept == 5 * 48 * 2

# ----------------------------------------------------- a chain of three readings
h3 = [[F(0), F(1), F(0)], [F(1), F(1), F(2)], [F(0), F(2), F(3)]]
s2 = [[F(0), F(1)], [F(1), F(2)]]
H3 = free(h3, s2)
g = [[F(2), F(1)], [F(1), F(1)]]
same = [[[x * cst for x in row] for row in g] for cst in (F(1), F(-3), F(1, 2))]
M = mm(mm(frame(same), H3), frame([inv2(x) for x in same]))
assert is_free(M, 3, 2)
bent = [g, [[F(1), F(1)], [F(0), F(1)]], g]
M = mm(mm(frame(bent), H3), frame([inv2(x) for x in bent]))
assert not is_free(M, 3, 2)

# Without clock matrix elements between readings nothing is fixed.
hd = [[F(0), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(3)]]
sd = [[F(0), F(0)], [F(0), F(1)]]
loose = [[[F(1), F(0)], [F(0), F(1)]], [[F(1), F(0)], [F(0), F(2)]], [[F(5), F(0)], [F(0), F(-1)]]]
Hd = free(hd, sd)
assert mm(frame(loose), Hd) == mm(Hd, frame(loose))

# ------------------------------------------------------------- loop obstruction
X = [[0, 1], [1, 0]]
Z = [[1, 0], [0, -1]]
I2 = [[1, 0], [0, 1]]
around = mm(Z, mm(X, I2))  # blocks met on the round trip 0 -> 1 -> 2 -> 0, latest on the left
assert around == [[0, 1], [-1, 0]] and not scalar(around)


def multiple(a, b):
    """a is a nonzero number times b, modulo 3."""
    return any(all((a[i][j] - cst * b[i][j]) % p == 0 for i in range(2) for j in range(2)) for cst in (1, 2))


# Every triple of frames over three elements: none gives these three blocks the
# form (number) * (frame at the later reading)^-1 * (frame at the earlier one).
inverse = {tuple(map(tuple, u)): inv2(u, p) for u in units}
triples = 0
for g0, g1, g2 in product(units, repeat=3):
    i0, i1, i2 = (inverse[tuple(map(tuple, u))] for u in (g0, g1, g2))
    ok = multiple(I2, mm(i1, g0, p)) and multiple(X, mm(i2, g1, p)) and multiple(Z, mm(i0, g2, p))
    assert not ok
    triples += 1
assert triples == 48 ** 3

# ------------------------------------------- the ideal finite clock is connected
# N levels 0 .. N-1 in units of 2 pi / period. Between two different readings
# the clock matrix element is (1/N) * sum_j j w^(j m), w a primitive N-th root
# of one. Arithmetic in the integers with w adjoined, N prime.


def reduce(poly, N):
    """Polynomial in w modulo 1 + w + ... + w^(N-1), from exponents modulo N."""
    top = poly[N - 1]
    return [x - top for x in poly[:N - 1]]


def polymul(a, b, N):
    out = [0] * N
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[(i + j) % N] += x * y
    return out


connected = 0
for N in (2, 3, 5, 7, 11):
    for m in range(1, N):
        element = [0] * N
        for j in range(N):
            element[(j * m) % N] += j
        step = [0] * N
        step[m % N] += 1
        step[0] -= 1  # w^m - 1
        prod = reduce(polymul(element, step, N), N)
        # (sum_j j w^(j m)) (w^m - 1) = N, so the element is not zero.
        assert prod == [N] + [0] * (N - 2)
        connected += 1

# ------------------------------------------------- the ideal-clock frame, finite
# Energy basis of the clock, eigenbasis of the system. The frame raises the
# clock level by the system level. It is built from the clock-level shift and
# system projectors, so it commutes with every reading of the dial in which the
# shift is diagonal.
wrapped = 0
for N in (2, 3, 4, 5, 6):
    idx = {(j, n): j * N + n for j in range(N) for n in range(N)}
    D = N * N
    W = [[0] * D for _ in range(D)]
    shift = [[0] * D for _ in range(D)]
    frozen = [[0] * D for _ in range(D)]
    moving = [[0] * D for _ in range(D)]
    wrap = [[0] * D for _ in range(D)]
    for (j, n), a in idx.items():
        W[idx[((j + n) % N, n)]][a] = 1
        shift[idx[((j + 1) % N, n)]][a] = 1
        frozen[a][a] = j
        moving[a][a] = j - n
        wrap[a][a] = N if j < n else 0
    Wt = [[W[j][i] for j in range(D)] for i in range(D)]
    assert mm(W, Wt) == eye(D)
    assert mm(W, shift) == mm(shift, W)
    carried = mm(mm(W, frozen), Wt)
    assert carried == [[moving[i][j] + wrap[i][j] for j in range(D)] for i in range(D)]
    # Same physical vectors, different constraint.
    assert [i for i in range(D) if carried[i][i] == 0] == [i for i in range(D) if moving[i][i] == 0]
    assert carried != moving
    wrapped += sum(1 for i in range(D) if wrap[i][i])

print(f"two readings over three elements: {tried} frames tried, {kept} keep the clock free, "
      "always exactly the frames equal at both readings up to a number")
print("chain of three readings: proportional frames keep the constraint free, a bent frame does not")
print("no clock matrix elements between readings: unequal frames commute with the constraint")
print(f"round trip 1, X, Z gives [[0, 1], [-1, 0]], not a number; {triples} frame triples over three elements, none frees the clock")
print(f"ideal finite clock: {connected} matrix elements between different readings, none zero")
print(f"ideal-clock frame at N = 2..6: frozen becomes moving plus N on {wrapped} wrapped pairs")
