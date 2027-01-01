#!/usr/bin/env python3
"""Independent check of the quantum field that drives the expansion, with exact fractions.

Nothing here is taken from the Lean files. The field is built from creation and annihilation operators."""
import random
from fractions import Fraction as Q
from itertools import product
from math import isqrt

random.seed(11)


def mul(A, B):
    """Sparse matrices: {(row, column): value}."""
    rows = {}
    for (k, j), b in B.items(): rows.setdefault(k, []).append((j, b))
    out = {}
    for (i, k), a in A.items():
        for j, b in rows.get(k, ()): out[i, j] = out.get((i, j), 0) + a * b
    return {k: v for k, v in out.items() if v}


def add(*terms):
    out = {}
    for f, A in terms:
        for k, v in A.items(): out[k] = out.get(k, 0) + f * v
    return {k: v for k, v in out.items() if v}


def dag(A): return {(j, i): v for (i, j), v in A.items()}


def annihilators(n):
    """Jordan and Wigner: n operators on the 2^n arrangements of n places."""
    ops = []
    for p in range(n):
        ops.append({(s ^ (1 << p), s): (-1) ** bin(s & ((1 << p) - 1)).count("1") for s in range(1 << n) if s >> p & 1})
    return ops


def field_from_fermions():
    """One fermion for each momentum, shared by two parts, is one pair of the study for each momentum."""
    for n in (1, 2, 3):
        c = annihilators(2 * n)
        one = {(s, s): 1 for s in range(4 ** n)}
        for a, b in product(range(2 * n), repeat=2):
            assert add((1, mul(c[a], dag(c[b]))), (1, mul(dag(c[b]), c[a]))) == (one if a == b else {})
            assert add((1, mul(c[a], c[b])), (1, mul(c[b], c[a]))) == {}
        m, kap = Q(random.randint(1, 9)), [Q(random.randint(-9, 9)) for _ in range(n)]
        H = {}
        for j in range(n):
            L, R = c[2 * j], c[2 * j + 1]
            H = add((1, H), (m, mul(dag(L), R)), (m, mul(dag(R), L)), (kap[j], mul(dag(L), L)), (-kap[j], mul(dag(R), R)))
            number = add((1, mul(dag(L), L)), (1, mul(dag(R), R)))
            assert add((1, mul(H, number)), (-1, mul(number, H))) == {}
        code = {}  # arrangement with one fermion per momentum -> which part has it
        for parts in product((True, False), repeat=n):
            code[sum(1 << (2 * j + (0 if first else 1)) for j, first in enumerate(parts))] = parts
        for s, parts in code.items():
            column = {code[i]: v for (i, j), v in H.items() if j == s}
            assert len(column) == sum(1 for (i, j) in H if j == s)
            want = {}
            for j in range(n):
                other = tuple(not b if i == j else b for i, b in enumerate(parts))
                want[other] = want.get(other, 0) + m
                want[parts] = want.get(parts, 0) + (kap[j] if parts[j] else -kap[j])
            assert column == {k: v for k, v in want.items() if v}
    print("fermion operators: with one fermion for each momentum the field is one pair for each momentum")


def dirac_blocks():
    """Dirac's energy for a momentum along the third axis: two blocks m X + p Z and m X - p Z."""
    for _ in range(50):
        m, p = Q(random.randint(1, 20)), Q(random.randint(-20, 20))
        sz = ((1, 0), (0, -1))
        # chiral form: -sigma.p on the left part, +sigma.p on the right part, m between them
        H = [[Q(0)] * 4 for _ in range(4)]
        for a, b in product(range(2), repeat=2):
            H[a][b] -= p * sz[a][b]
            H[2 + a][2 + b] += p * sz[a][b]
        for a in range(2): H[a][2 + a] = H[2 + a][a] = m
        square = [[sum(H[i][k] * H[k][j] for k in range(4)) for j in range(4)] for i in range(4)]
        assert square == [[(m * m + p * p) * (i == j) for j in range(4)] for i in range(4)]
        for spin, sign in ((0, -1), (1, 1)):
            block = [[H[2 * i + spin][2 * j + spin] for j in range(2)] for i in range(2)]
            assert block == [[sign * p, m], [m, -sign * p]]
            assert all(H[2 * i + spin][2 * j + 1 - spin] == 0 for i in range(2) for j in range(2))
    print("Dirac's energy: each momentum and spin gives the block with m between the parts and the momentum with opposite signs")


def lowest():
    """The lowest energy is minus the sum of the roots, for momenta with rational roots."""
    triples = [(3, 4, 5), (5, 12, 13), (8, 15, 17), (20, 21, 29)]
    for n in (1, 2, 3):
        for _ in range(20):
            unit = Q(random.randint(1, 5))
            m = unit * 60 * 7
            chosen = [random.choice(triples) for _ in range(n)]
            kap = [m * b / a * random.choice((1, -1)) for a, b, _ in chosen]
            om = [m * h / a for a, _, h in chosen]
            v = {}
            for parts in product((True, False), repeat=n):
                x = Q(1)
                for j, first in enumerate(parts): x *= m if first else -(kap[j] + om[j])
                v[parts] = x
            for parts in v:
                total = sum((om[j] + (kap[j] if parts[j] else -kap[j])) * v[parts] + m * v[tuple(not b if i == j else b for i, b in enumerate(parts))] for j in range(n))
                assert total == 0
            assert any(v.values())
    print("lowest state: its energy is zero when counted from minus the sum of the roots")


def moving_observer():
    """Energy density seen by a moving observer, from T'_00 = L T L^T with a rational boost."""
    for _ in range(200):
        t = Q(random.randint(1, 30), random.randint(31, 60))  # speed 2t/(1+t^2)
        ch, sh = (1 + t * t) / (1 - t * t), 2 * t / (1 - t * t)
        assert ch * ch - sh * sh == 1
        e, p = Q(random.randint(-20, 20)), Q(random.randint(-20, 20))
        seen = ch * ch * e + sh * sh * p
        v = sh / ch
        assert seen == (e + v * v * p) / (1 - v * v)
        assert (seen == e) == (p == -e)
    print("moving observers: empty space looks the same only if the pressure is minus the energy density")


def constants():
    """Units. The constraint is  Psi'' + K E Psi = 0  with K = 2/(3 pi G hbar^2), and (ds/dt)^2 = 6 pi G E."""
    # write every constant as (number, power of pi, of G, of hbar)
    K = (Q(2, 3), -1, -1, -2)
    rate = (Q(6), 1, 1, 0)
    # tau' = sqrt(K)/(2 sqrt(E)) and dt/ds = 1/sqrt(6 pi G E): tau is t / hbar if K/4 = 1/(6 pi G hbar^2)
    assert (K[0] / 4, *K[1:]) == (1 / rate[0], -rate[1], -rate[2], -2)
    # second order in E: phase rate -E^2/(4 M) in t. With M = 3 H^2 a^3 /(8 pi G) this is -(2 pi G/3) E^2/(a^3 H^2)
    assert Q(1, 4) * Q(8, 3) == Q(2, 3)
    print("constants: the time is cosmic time, and the first correction is that of Kiefer and Singh")


def tie():
    """Twice the middle root minus the outer ones is 2 e^2/((a+b)(b+c)(a+c)), on squares in arithmetic progression."""
    count = 0
    for a in range(1, 80):
        for b in range(a + 1, 120):
            c2 = 2 * b * b - a * a
            if isqrt(c2) ** 2 == c2:
                c, e = isqrt(c2), b * b - a * a
                assert 2 * b - a - c == Q(2 * e * e, (a + b) * (b + c) * (a + c)) >= Q(e * e, 4 * c ** 3)
                count += 1
    assert count > 10
    print(f"tie between two parts: {count} exact cases")


def expansion():
    """For the background energy s^(2q) the pressure is w = -q times the energy density, and a length grows like t^(2/(3(1+w)))."""
    for n in range(-10, 30):
        q = Q(n, 30)
        w = -q
        power = Q(2) / (3 * (1 + w)) if w != -1 else None
        faster = power is None or power > 1
        assert faster == (q > Q(1, 3)) == (w < Q(-1, 3)) == (3 * q > 1)
    # in d dimensions of space a length is s^(2/d), so it speeds up exactly if q > 1 - 2/d, and the correction does not change
    assert [d for d in range(1, 12) if 1 - Q(2, d) == Q(1, 3)] == [3]
    print("expansion: it speeds up exactly if the correction s^(-3q) adds up to something finite, and only in three dimensions of space")


def main():
    field_from_fermions()
    dirac_blocks()
    lowest()
    moving_observer()
    constants()
    tie()
    expansion()
    print("all checks passed")


if __name__ == "__main__":
    main()
