#!/usr/bin/env python3
"""Exact checks for the physical projector as a propagator. Fractions only."""
from fractions import Fraction as F
from itertools import permutations, product


def mm(a, b):
    n, m, r = len(a), len(b[0]), len(b)
    return [[sum(a[i][k] * b[k][j] for k in range(r)) for j in range(m)] for i in range(n)]


def add(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def scale(c, a):
    return [[c * x for x in row] for row in a]


def zero(n):
    return [[F(0)] * n for _ in range(n)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def kron_right(a, N):
    """The system matrix a at every reading."""
    n = len(a)
    out = zero(N * n)
    for k, i, j in product(range(N), range(n), range(n)):
        out[k * n + i][k * n + j] = a[i][j]
    return out


def reading(k, N, n):
    out = zero(N * n)
    for i in range(n):
        out[k * n + i][k * n + i] = F(1)
    return out


def block(m, n, l, k):
    return [[m[l * n + i][k * n + j] for j in range(n)] for i in range(n)]


def power(u, e):
    r = eye(len(u))
    for _ in range(e):
        r = mm(u, r)
    return r


def checks(P, Q, c, a, b):
    """The identities proved in Propagator.lean, on explicit matrices."""
    N = len(Q)
    D = len(P)
    assert mm(P, P) == P
    total = zero(D)
    for q in Q:
        total = add(total, q)
    assert total == eye(D)
    link = [[mm(mm(Q[l], P), Q[k]) for k in range(N)] for l in range(N)]
    for k in range(N):
        assert mm(mm(P, Q[k]), P) == scale(c, P)  # neutral dial
    for m, l, k in product(range(N), repeat=3):
        assert mm(link[m][l], link[l][k]) == scale(c, link[m][k])  # through any third reading
    for l, k in product(range(N), repeat=2):
        s = zero(D)
        for m in range(N):
            s = add(s, mm(link[l][m], link[m][k]))
        assert s == link[l][k]  # sum over all intermediate readings, in no order
        two = mm(mm(Q[l], b), mm(Q[k], a))
        if l != k:
            assert two == zero(D)  # two readings in succession, nothing between
        assert mm(mm(mm(Q[l], b), P), mm(Q[k], a)) == mm(mm(b, link[l][k]), a)
    return link


# ------------------------------------------------------------ four-reading dial
U = [[F(0), F(-1)], [F(1), F(0)]]  # one tick; four ticks return
assert power(U, 4) == eye(2) and power(U, 2) != eye(2)
N, n = 4, 2
P = zero(N * n)
for l, k, i, j in product(range(N), range(N), range(n), range(n)):
    P[l * n + i][k * n + j] = power(U, (l - k) % N)[i][j] / N
Q = [reading(k, N, n) for k in range(N)]
A = kron_right([[F(1), F(2)], [F(0), F(1)]], N)
B = kron_right([[F(0), F(1)], [F(3), F(1)]], N)
link = checks(P, Q, F(1, N), A, B)
for l, k in product(range(N), repeat=2):
    assert block(link[l][k], n, l, k) == scale(F(1, N), power(U, (l - k) % N))
# Physical vectors are exactly the histories x, Ux, U^2 x, U^3 x.
for x in ([F(1), F(0)], [F(2), F(-5)]):
    hist = []
    v = [[x[0]], [x[1]]]
    for k in range(N):
        hist += [v[0][0], v[1][0]]
        v = mm(U, v)
    col = [[t] for t in hist]
    assert mm(P, col) == col

# ---------------------------------------------------- a dial that is not abelian
G = list(permutations(range(3)))


def gmul(a, b):
    return tuple(a[b[i]] for i in range(3))


def ginv(a):
    r = [0, 0, 0]
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def rho(g):
    return [[F(int(g[j] == i)) for j in range(3)] for i in range(3)]


for g, h in product(G, repeat=2):
    assert mm(rho(g), rho(h)) == rho(gmul(g, h))
N, n = 6, 3
pos = {g: i for i, g in enumerate(G)}
P = zero(N * n)
for l, k in product(G, repeat=2):
    r = rho(gmul(l, ginv(k)))
    for i, j in product(range(n), repeat=2):
        P[pos[l] * n + i][pos[k] * n + j] = r[i][j] / N
Q = [reading(k, N, n) for k in range(N)]
A = kron_right([[F(1), F(2), F(0)], [F(0), F(1), F(0)], [F(1), F(0), F(1)]], N)
B = kron_right([[F(0), F(1), F(0)], [F(3), F(1), F(1)], [F(0), F(0), F(2)]], N)
checks(P, Q, F(1, N), A, B)
# Frozen form: a physical vector is one fixed vector seen through the group.
x = [[F(2)], [F(-1)], [F(5)]]
f = {g: mm(rho(g), x) for g in G}
col = [row for g in G for row in f[g]]
assert mm(P, col) == col
assert all(mm(rho(ginv(g)), f[g]) == x for g in G)

# ---------------------------------------- one physical space, two dials
# Clock energies 1, -1 and system energies -1, 1: physical vectors 00 and 11.
Hc = [[F(1), F(0)], [F(0), F(-1)]]
P = zero(4)
P[0][0] = P[3][3] = F(1)
H = zero(4)
for a in range(2):
    for i in range(2):
        H[a * 2 + i][a * 2 + i] = Hc[a][a] - Hc[i][i]
assert mm(H, P) == zero(4) and sum(1 for i in range(4) if H[i][i] == 0) == 2


def on_clock(q):
    out = zero(4)
    for a, b, i in product(range(2), range(2), range(2)):
        out[a * 2 + i][b * 2 + i] = q[a][b]
    return out


half = F(1, 2)
plus = on_clock([[half, half], [half, half]])
minus = on_clock([[half, -half], [-half, half]])
up = on_clock([[F(1), F(0)], [F(0), F(0)]])
down = on_clock([[F(0), F(0)], [F(0), F(1)]])
# The dial that does not commute with the clock energy is neutral.
assert mm(mm(P, plus), P) == scale(half, P) and mm(mm(P, minus), P) == scale(half, P)
# The energy dial is not: its readings tell the physical vectors apart.
assert mm(mm(P, up), P) != scale(mm(mm(P, up), P)[0][0], P)
weights = []
for v in ([F(1), F(0), F(0), F(0)], [F(0), F(0), F(0), F(1)], [F(3, 5), F(0), F(0), F(4, 5)]):
    col = [[t] for t in v]
    w_plus = sum(t[0] ** 2 for t in mm(plus, col))
    w_up = sum(t[0] ** 2 for t in mm(up, col))
    weights.append((w_plus, w_up))
assert [w[0] for w in weights] == [half, half, half]
assert [w[1] for w in weights] == [F(1), F(0), F(9, 25)]

print("four-reading dial: projector, neutrality, composition, path sum, "
      "zero without reprojection, propagator with it")
print("six-reading dial on all permutations of three points: the same identities, "
      "blocks rho(l k^-1) / 6")
print("two-level clock: the +/- dial is neutral with weight 1/2 for every physical vector")
print("the energy dial is not neutral: weights 1, 0, 9/25")
