#!/usr/bin/env python3
"""Exact checks of the spacetime study that do not use the Lean proofs. Standard library only.

They solve for things that the proofs derive, in small cases and in exact fractions."""
from fractions import Fraction as F
from itertools import combinations, product
import random

random.seed(4)


def rank(rows):
    """Rank of a list of sparse rows {column: value}."""
    pivots = {}
    for row in rows:
        row = {c: v for c, v in row.items() if v}
        while row:
            c = min(row)
            if c not in pivots:
                lead = row[c]
                pivots[c] = {k: v / lead for k, v in row.items()}
                break
            f = row[c]
            for k, v in pivots[c].items():
                row[k] = row.get(k, F(0)) - f * v
                if not row[k]:
                    del row[k]
    return len(pivots)


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0)) for j in range(len(b[0]))] for i in range(len(a))]


def sub(a, b):
    return [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]


def com(a, b):
    return sub(mul(a, b), mul(b, a))


def turns(eta):
    """Matrices of the moves that keep the quadratic form with the numbers eta."""
    n = len(eta)
    out = {}
    for i, j in combinations(range(n), 2):
        m = [[F(0)] * n for _ in range(n)]
        m[i][j] = F(eta[j])
        m[j][i] = F(-eta[i])
        out[i, j] = m
    return out


def forced_table(eta):
    """Dimension of all commutators [P_i,P_j] that the idle constraints allow, before and after the Jacobi identity
    for three P. Unknown: [P_i,P_j] = sum of c L_ab + sum of e P_k."""
    n = len(eta)
    L = turns(eta)
    pairs = list(L)
    var = {}
    for p in pairs:
        for q in pairs:
            var[p, q] = len(var)
        for k in range(n):
            var[p, k] = len(var)

    def unknown(i, j):  # coefficients of [P_i,P_j] as {output: {var: value}}
        if i == j:
            return {}
        s, p = (1, (i, j)) if i < j else (-1, (j, i))
        return {o: {var[p, o]: F(s)} for o in pairs + list(range(n))}

    def add(acc, vec, f):
        for o, row in vec.items():
            t = acc.setdefault(o, {})
            for v, x in row.items():
                t[v] = t.get(v, F(0)) + f * x

    def coords(m):  # a turn as a combination of the L
        return {(i, j): m[i][j] / eta[j] for i, j in pairs}

    rows = []
    for a in pairs:                     # [L,[P_i,P_j]] = [[L,P_i],P_j] + [P_i,[L,P_j]]
        for i, j in pairs:
            acc = {}
            for o, row in unknown(i, j).items():
                if isinstance(o, tuple):
                    image = coords(com(L[a], L[o]))
                else:
                    image = {k: L[a][k][o] for k in range(n)}
                for t, x in image.items():
                    if x:
                        add(acc, {t: row}, x)
            for k in range(n):
                if L[a][k][i]:
                    add(acc, unknown(k, j), -L[a][k][i])
                if L[a][k][j]:
                    add(acc, unknown(i, k), -L[a][k][j])
            rows += list(acc.values())
    before = len(var) - rank(rows)
    linear = []                         # the part of Jacobi for three P that is linear: the P part of [[P,P],P]
    for i, j, k in combinations(range(n), 3):
        acc = {}
        for x, y, z in ((i, j, k), (j, k, i), (k, i, j)):
            for o, row in unknown(x, y).items():
                if isinstance(o, tuple):
                    for t in range(n):
                        if L[o][t][z]:
                            add(acc, {t: row}, L[o][t][z])
        linear += list(acc.values())
    # For n >= 4 the P part of [P,P] vanishes already, so the condition is linear.
    vanish = [{var[p, k]: F(1)} for p in pairs for k in range(n)]
    if rank(rows + vanish) == rank(rows):
        return before, len(var) - rank(rows + linear)
    return before, None


def positive_motions(N):
    """Dimension of the linear motions of Hermitian N x N matrices that keep the positive ones. Such a motion A has
    <p, A(ss*) p> = 0 whenever p and s are orthogonal (Schneider, Vidyasagar). Exact Gaussian fractions."""
    basis = []
    for i in range(N):
        basis.append({(i, i): (F(1), F(0))})
    for i, j in combinations(range(N), 2):
        basis.append({(i, j): (F(1), F(0)), (j, i): (F(1), F(0))})
        basis.append({(i, j): (F(0), F(1)), (j, i): (F(0), F(-1))})
    n = N * N

    def cm(x, y):
        return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]

    def expect(v, b):  # <v, b v>
        t = F(0)
        for (i, j), z in b.items():
            t += cm(cm((v[i][0], -v[i][1]), z), v[j])[0]
        return t

    def entries(s):  # coordinates of ss*
        out = []
        for i in range(N):
            out.append(s[i][0] ** 2 + s[i][1] ** 2)
        for i, j in combinations(range(N), 2):
            z = cm(s[i], (s[j][0], -s[j][1]))
            out += [z[0], z[1]]
        return out

    rows = []
    r = lambda: (F(random.randint(-3, 3)), F(random.randint(-3, 3)))
    while len(rows) < 3 * n * n:
        s = [r() for _ in range(N)]
        q = [r() for _ in range(N)]
        size = sum(a * a + b * b for a, b in s)
        if not size:
            continue
        dot = (F(0), F(0))
        for a, b in zip(s, q):
            z = cm((a[0], -a[1]), b)
            dot = dot[0] + z[0], dot[1] + z[1]
        p = []
        for a, b in zip(s, q):
            z = cm(a, dot)
            p.append((b[0] - z[0] / size, b[1] - z[1] / size))
        if not any(a or b for a, b in p):
            continue
        x = entries(s)
        y = [expect(p, b) for b in basis]
        rows.append({i * n + j: y[i] * x[j] for i in range(n) for j in range(n)})
    return n * n - rank(rows)


def cone_motions(m):
    """The same for the light cone with m dimensions of space: <x, A x> = 0 on light rays."""
    n = m + 1
    rows = []
    while len(rows) < 3 * n * n:
        t = [F(random.randint(-4, 4)) for _ in range(m - 1)]
        d = 1 + sum(x * x for x in t)
        v = [F(1)] + [2 * x / d for x in t] + [(2 - d) / d]
        assert sum(x * x for x in v[1:]) == 1
        rows.append({i * n + j: (1 if i == 0 else -1) * v[i] * v[j] for i in range(n) for j in range(n)})
    return n * n - rank(rows)


def space_check(eta, lam):
    """The motions of the points (v, s): commutators, the kept form, the kept point and its opposite."""
    n = len(eta)
    L = {p: [r + [F(0)] for r in m] + [[F(0)] * (n + 1)] for p, m in turns(eta).items()}
    P = []
    for a in range(n):
        m = [[F(0)] * (n + 1) for _ in range(n + 1)]
        m[a][n] = F(1)
        m[n][a] = lam * eta[a]
        P.append(m)
    for i, j in L:
        assert com(P[i], P[j]) == [[lam * x for x in r] for r in L[i, j]]
        for k in range(n):
            want = [[(eta[j] * (j == k)) * x - (eta[i] * (i == k)) * y for x, y in zip(r, s)]
                    for r, s in zip(P[i], P[j])]
            assert com(L[i, j], P[k]) == want
    form = [-lam * e for e in eta] + [F(1)]
    for m in list(L.values()) + P:
        for i, j in product(range(n + 1), repeat=2):
            assert form[i] * m[i][j] + form[j] * m[j][i] == 0
        for i, j in product(range(n), repeat=2):
            assert eta[i] * m[i][j] + eta[j] * m[j][i] == 0
        assert sum(m[i][i] for i in range(n + 1)) == 0
    # only the multiples of the point are kept by all turns
    rows = [{j: x for j, x in enumerate(r)} for m in L.values() for r in m]
    assert n + 1 - rank(rows) == 1
    # every direction in the space at a point is that of a constraint
    for _ in range(5):
        w = [F(random.randint(-3, 3)) for _ in range(n)] + [F(random.randint(1, 3))]
        if sum(f * x * x for f, x in zip(form, w)) == 0:
            continue
        vel = [{i: sum(m[i][j] * w[j] for j in range(n + 1)) for i in range(n + 1)} for m in list(L.values()) + P]
        assert rank(vel) == n


class G:
    """Complex numbers with rational parts."""
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): return G(s.a + o.a, s.b + o.b)
    def __sub__(s, o): return G(s.a - o.a, s.b - o.b)
    def __mul__(s, o): return G(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    def __eq__(s, o): return s.a == o.a and s.b == o.b
    def bar(s): return G(s.a, -s.b)


def gmul(a, b):
    out = []
    for r in a:
        row = []
        for j in range(len(b[0])):
            t = G(0)
            for k, x in enumerate(r):
                t = t + x * b[k][j]
            row.append(t)
        out.append(row)
    return out


def exchange_check(lam):
    """Two parts with two levels: 4 x 4 matrices whose blocks are fixed by the four numbers of the exchange."""
    eta = (1, -1, -1, -1)
    L = turns(eta)

    def her(v): return [[G(v[0] + v[3]), G(v[1], -v[2])], [G(v[1], v[2]), G(v[0] - v[3])]]
    def opposite(v): return her([v[0], -v[1], -v[2], -v[3]])
    scale = lambda f, m: [[G(f) * x for x in r] for r in m]
    star = lambda m: [[m[j][i].bar() for j in range(2)] for i in range(2)]
    e = [[F(int(i == j)) for j in range(4)] for i in range(4)]
    minus = lambda a, b: [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]
    block = lambda a, b, c, d: [r + s for r, s in zip(a, b)] + [r + s for r, s in zip(c, d)]
    zero = [[G(0)] * 2 for _ in range(2)]
    turn = {}
    for i, j in L:
        g = scale(F(1, 4), minus(gmul(her(e[i]), opposite(e[j])), gmul(her(e[j]), opposite(e[i]))))
        turn[i, j] = block(g, zero, zero, scale(-1, star(g)))
    shift = [block(zero, her(v), scale(lam / 4, opposite(v)), zero) for v in e]
    gcom = lambda a, b: minus(gmul(a, b), gmul(b, a))
    for i, j in L:
        assert gcom(shift[i], shift[j]) == scale(lam, turn[i, j])
        for k in range(4):
            assert gcom(turn[i, j], shift[k]) == minus(scale(eta[j] * (j == k), shift[i]),
                                                       scale(eta[i] * (i == k), shift[j]))


def main():
    for eta in ((1, -1, -1, -1), (1, -1, -1, -1, -1), (1, 1, 1, 1), (1, 1, -1, -1)):
        before, after = forced_table(eta)
        assert before == (2 if len(eta) == 4 else 1) and after == 1, (eta, before, after)
    print("Commutators of two interacting constraints: one free number is left, in 4 and 5 dimensions")
    for m in (3, 4):
        assert cone_motions(m) == (m + 1) * m // 2 + 1
    print("Motions that keep a light cone: n(n-1)/2 and one rescaling, for n = 4 and 5")
    two, three = positive_motions(2), positive_motions(3)
    assert two == 7 == 4 * 3 // 2 + 1 and three == 17 < 9 * 8 // 2 + 1
    print("Motions that keep positive operators: 7 of 7 possible for two levels, 17 of 37 for three")
    for eta in ((1, -1, -1, -1), (1, -1, -1, -1, -1)):
        for lam in (F(0), F(3), F(-2, 5)):
            space_check(eta, lam)
    print("The space: commutators, kept form and interval, kept point and all directions, for three curvatures")
    for lam in (F(0), F(3), F(-2, 5)):
        exchange_check(lam)
    print("Two parts with two levels: the same commutators for three curvatures")


if __name__ == "__main__":
    main()
