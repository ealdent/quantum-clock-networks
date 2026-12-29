#!/usr/bin/env python3
"""A clock that two commuting symmetries of the universe move. The state of the rest at the reading (0,0) is compared with its state at (s,t) by asking questions along two routes.
Floating-point numbers, standard library only."""
from cmath import exp
from math import sqrt
from random import Random

RNG = Random(11)
CLOCK, REST = 4, 2


def gauss():
    return complex(RNG.gauss(0, 1), RNG.gauss(0, 1))


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, c)) for c in cols] for row in a]


def dagger(m):
    return [[x.conjugate() for x in c] for c in zip(*m)]


def add(a, b, z=1):
    return [[x + z * y for x, y in zip(p, q)] for p, q in zip(a, b)]


def one(n):
    return [[complex(i == j) for j in range(n)] for i in range(n)]


def kron(a, b):
    return [[x * y for x in p for y in q] for p in a for q in b]


def hermitian(n):
    a = [[gauss() for _ in range(n)] for _ in range(n)]
    return [[(a[i][j] + a[j][i].conjugate()) / 2 for j in range(n)] for i in range(n)]


def norm(m):
    """Largest singular value, by power iteration."""
    p = mul(dagger(m), m)
    v = [[gauss()] for _ in p]
    s = 0.0
    for _ in range(400):
        v = mul(p, v)
        s = sqrt(sum(abs(x[0]) ** 2 for x in v))
        if s < 1e-28:
            return 0.0
        v = [[x[0] / s] for x in v]
    return sqrt(s)


def evolve(h, t):
    """exp(-i t h) by scaling and squaring."""
    k, big = 0, sum(abs(x) for row in h for x in row)
    while big * abs(t) / 2 ** k > 0.1:
        k += 1
    step = [[-1j * t / 2 ** k * x for x in row] for row in h]
    out = term = one(len(h))
    for n in range(1, 12):
        term = [[x / n for x in row] for row in mul(term, step)]
        out = add(out, term)
    for _ in range(k):
        out = mul(out, out)
    return out


def pair(n):
    """Two energies that commute, as a square and a cube of one random matrix, and scaled."""
    a = hermitian(n)
    b = mul(a, a)
    z = 1 / norm(b)
    return [[x / norm(a) for x in row] for row in a], [[z * x for x in row] for row in b]


def asked(put, legs, n):
    """Ask n questions on each leg, one after the other. `legs` are pairs of an energy and a time. The answer is what this does to the rest, in the terms of the last question."""
    here, out = put, one(REST)
    for h, t in legs:
        step = evolve(h, t / n)
        for _ in range(n):
            there = mul(step, here)
            out = mul(mul(dagger(there), here), out)
            here = there
    return out


Tx, Ty = pair(CLOCK)
Sx, Sy = pair(REST)
B = hermitian(CLOCK * REST)
B = [[x / norm(B) for x in row] for row in B]
a = [[gauss()] for _ in range(CLOCK)]
length = sqrt(sum(abs(x[0]) ** 2 for x in a))
put = kron([[x[0] / length] for x in a], one(REST))
P = mul(put, dagger(put))
N = 400

print("A clock with 4 states and a rest with 2 states. Two commuting energies X and Y of the universe move one question to the questions E(s,t).")
print("The rest at (0,0) is compared with the rest at (s,t) by asking questions first along s and then along t, and in the other order.")
print("curvature: size of [h,k], where h and k are X and Y averaged over the clock. speeds: the bound 2ab from the speeds of the question.")
print("apart: distance of the two comparisons. asked: the same from 400 questions on each leg. limit: curvature times s times t.")
print(f"{'g':>5} {'curvature':>10} {'speeds':>8} {'s=t':>5} {'apart':>10} {'asked':>10} {'limit':>10}")
for g in (0, 0.01, 0.1, 1):
    turn = evolve(B, g)
    X = mul(mul(turn, add(kron(Tx, one(REST)), kron(one(CLOCK), Sx))), dagger(turn))
    Y = mul(mul(turn, add(kron(Ty, one(REST)), kron(one(CLOCK), Sy))), dagger(turn))
    assert norm(add(mul(X, Y), mul(Y, X), -1)) < 1e-10
    h, k = (mul(dagger(put), mul(m, put)) for m in (X, Y))
    bend = norm(add(mul(h, k), mul(k, h), -1))
    leave = [norm(add(mul(m, put), mul(put, q), -1)) for m, q in ((X, h), (Y, k))]
    fast = 2 * leave[0] * leave[1]
    assert bend <= fast + 1e-12
    # The curvature is made of the parts that leave the question.
    out_x, out_y = add(mul(X, put), mul(put, h), -1), add(mul(Y, put), mul(put, k), -1)
    made = add(mul(dagger(out_y), out_x), mul(dagger(out_x), out_y), -1)
    assert norm(add(add(mul(h, k), mul(k, h), -1), made, -1)) < 1e-10
    for s in (0.3, 1.0, 3.0):
        # What a state at (0,0) is called at (s,t) along each route: the laws, in the order of the route.
        first, second = mul(evolve(h, s), evolve(k, s)), mul(evolve(k, s), evolve(h, s))
        gap = norm(add(first, second, -1))
        away = norm(add(asked(put, ((X, s), (Y, s)), N), asked(put, ((Y, s), (X, s)), N), -1))
        assert gap <= bend * s * s + 1e-10
        assert abs(gap - away) < 0.02 + 0.02 * g
        print(f"{g:5} {bend:10.2e} {fast:8.3f} {s:5} {gap:10.2e} {away:10.2e} {bend * s * s:10.2e}")
        if g == 0:
            assert gap < 1e-10 and away < 1e-10
        elif s == 1.0:
            assert gap > 0
