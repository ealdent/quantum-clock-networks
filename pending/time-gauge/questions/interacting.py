#!/usr/bin/env python3
"""A small universe in which the clock and the rest act on each other. The rest at one reading is compared with the rest at another by asking the questions in between, one after the other.
Floating-point numbers, standard library only."""
from cmath import exp
from math import sqrt
from random import Random

RNG = Random(5)
CLOCK, REST = 4, 2
SIZE = CLOCK * REST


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


def size(m):
    return sqrt(sum(abs(x) ** 2 for row in m for x in row))


def hermitian(n):
    a = [[gauss() for _ in range(n)] for _ in range(n)]
    return [[(a[i][j] + a[j][i].conjugate()) / 2 for j in range(n)] for i in range(n)]


def kron(a, b):
    return [[x * y for x in p for y in q] for p in a for q in b]


def evolve(h, t):
    """exp(-i t h) by scaling and squaring."""
    k = 0
    while size(h) * abs(t) / 2 ** k > 0.1:
        k += 1
    step = [[-1j * t / 2 ** k * x for x in row] for row in h]
    out = term = one(len(h))
    for n in range(1, 14):
        term = [[x / n for x in row] for row in mul(term, step)]
        out = add(out, term)
    for _ in range(k):
        out = mul(out, out)
    return out


def zero_state(h):
    """Shift the energy so that one state has the energy zero, and return both. The state is found by inverse iteration."""
    n = len(h)
    v = [[gauss()] for _ in range(n)]
    shift = 0.1
    for step in range(200):
        # The first steps keep the shift, so that the later ones start near one state.
        m = [list(row) + v[i] for i, row in enumerate(add(h, one(n), -shift))]
        for i in range(n):
            p = max(range(i, n), key=lambda r: abs(m[r][i]))
            m[i], m[p] = m[p], m[i]
            if abs(m[i][i]) < 1e-14:
                m[i][i] = 1e-14
            for r in range(n):
                if r != i:
                    f = m[r][i] / m[i][i]
                    m[r] = [x - f * y for x, y in zip(m[r], m[i])]
        w = [[m[i][n] / m[i][i]] for i in range(n)]
        c = size(w)
        w = [[x[0] / c] for x in w]
        level = mul(dagger(w), mul(h, w))[0][0].real
        v = w
        if step > 20:
            shift = level + 1e-9
        if size(add(mul(h, v), v, -level)) < 1e-11:
            return add(h, one(n), -level), v
    raise SystemExit("no state of energy zero found")


def freedom(ops, n):
    """Number of independent matrices that commute with all of `ops`."""
    rows = []
    for a in ops:
        for i in range(n):
            for j in range(n):
                row = [0j] * (n * n)
                for k in range(n):
                    row[i * n + k] += a[k][j]
                    row[k * n + j] -= a[i][k]
                rows.append(row)
    rank = 0
    for c in range(n * n):
        p = max(range(rank, len(rows)), key=lambda r: abs(rows[r][c]), default=None)
        if p is None or abs(rows[p][c]) < 1e-7:
            continue
        rows[rank], rows[p] = rows[p], rows[rank]
        for r in range(rank + 1, len(rows)):
            f = rows[r][c] / rows[rank][c]
            if f:
                rows[r] = [x - f * y for x, y in zip(rows[r], rows[rank])]
        rank += 1
    return n * n - rank


free_c, free_s, both = hermitian(CLOCK), hermitian(REST), hermitian(SIZE)
a = [[gauss()] for _ in range(CLOCK)]
a = [[x[0] / size(a)] for x in a]
put = kron(a, one(REST))
T = 1.5

print("A clock with 4 states, a rest with 2 states, and an interaction of the strength g between them. The time is 1.5.")
print("loop: how far asking 0, 1.5, 0 is from a number. free: how many numbers a change of description may still choose.")
print("moved: how far the rest has moved. The last columns compare the rest at the readings 0 and 1.5 by asking n questions")
print("in between, and give the distance from Schrödinger's equation with the averaged energy.")
print(f"{'g':>5} {'loop':>8} {'free':>5} {'moved':>8} {'n=10':>10} {'n=100':>10} {'n=1000':>10} {'n=10000':>10}")
for g in (0, 0.1, 1, 3):
    h, state = zero_state(add(add(kron(free_c, one(REST)), kron(one(CLOCK), free_s)), both, g))
    v = evolve(h, T)
    assert size(add(mul(v, state), state, -1)) < 1e-9
    mean = mul(dagger(put), mul(h, put))
    start = mul(dagger(put), state)
    start = [[x[0] / size(start)] for x in start]
    law = mul(evolve(mean, T), start)
    # What asking 0, t, 0 does to the rest, for several t.
    loops = [mul(dagger(b), b) for b in (mul(dagger(put), mul(evolve(h, t), put)) for t in (0.4, 0.9, T))]
    back = loops[-1]
    number = (back[0][0] + back[1][1]) / 2
    errors = []
    for n in (10, 100, 1000, 10000):
        # The questions at T/n, 2T/n, ..., T applied to the rest at 0 give V(T) (c† V(-T/n) c)^n.
        step = mul(dagger(put), mul(evolve(h, -T / n), put))
        carried, k = one(REST), n
        while k:
            if k & 1:
                carried = mul(carried, step)
            step = mul(step, step)
            k >>= 1
        # The rest at T, compared with the carried states. The state of the universe is unchanged, so it reads V(T) c start.
        seen = mul(dagger(carried), start)
        errors.append(size(add(seen, law, -1)))
    print(f"{g:>5} {size(add(back, one(REST), -number)):>8.1e} {freedom(loops, REST):>5} {size(add(law, start, -1)):>8.3f} " + " ".join(f"{e:>10.1e}" for e in errors))
    assert errors[-1] < 1e-2 and errors[-1] < errors[0] / 100
    assert freedom(loops, REST) == (REST ** 2 if g == 0 else 1)
print("PASS")
