#!/usr/bin/env python3
"""Checks for clocks whose readings overlap. The counts are exact, the last two tables use floating-point numbers."""
from cmath import exp
from fractions import Fraction as F
from math import exp as rexp, sin, sqrt
from random import Random

RNG = Random(5)


def rank(rows):
    rows = [r[:] for r in rows]
    n, k = 0, 0
    while n < len(rows) and k < len(rows[0]):
        i = next((i for i in range(n, len(rows)) if rows[i][k]), None)
        if i is None:
            k += 1
            continue
        rows[n], rows[i] = rows[i], rows[n]
        p = rows[n][k]
        rows[n] = [x / p for x in rows[n]]
        for j in range(len(rows)):
            if j != n and rows[j][k]:
                q = rows[j][k]
                rows[j] = [x - q * y for x, y in zip(rows[j], rows[n])]
        n, k = n + 1, k + 1
    return n


def freedom(readings, n):
    """Number of free entries of a map on clock and rest that keeps every reading. Computed from the definition."""
    N = len(readings[0])
    d = N * n
    eqs = []
    for c in readings:
        E = [[c[a // n] * c[b // n] if a % n == b % n else F(0) for b in range(d)] for a in range(d)]
        for i in range(d):
            for j in range(d):
                row = [F(0)] * (d * d)
                for k in range(d):
                    row[i * d + k] += E[k][j]
                    row[k * d + j] -= E[i][k]
                if any(row):
                    eqs.append(row)
    return d * d - rank(eqs)


def groups(readings):
    left, count = set(range(len(readings))), 0
    while left:
        todo, count = [left.pop()], count + 1
        while todo:
            r = todo.pop()
            for s in list(left):
                if sum(x * y for x, y in zip(readings[r], readings[s])):
                    left.remove(s)
                    todo.append(s)
    return count


def counts():
    """If the readings span the clock, the freedom is one map of the rest for each group of linked readings."""
    done = []
    for N, n in ((2, 1), (2, 2), (3, 1), (3, 2), (4, 1)):
        for _ in range(12):
            while True:
                rs = [[F(RNG.choice((-1, 0, 0, 0, 0, 0, 1, 2))) for _ in range(N)] for _ in range(RNG.randint(N, N + 1))]
                if all(any(r) for r in rs) and rank(rs) == N:
                    break
            g = groups(rs)
            assert freedom(rs, n) == g * n * n, (rs, n)
            done.append(g)
    sharp = [[F(i == j) for j in range(3)] for i in range(3)]
    assert freedom(sharp, 2) == 12
    tilted = [[F(1), F(0), F(0)], [F(3, 5), F(4, 5), F(0)], [F(0), F(3, 5), F(4, 5)]]
    assert freedom(tilted, 2) == 4
    return len(done), done.count(1)


def seen_on_clock():
    """The state sum c_m |m>|m> of a clock and the rest. The product of the states of the rest at two readings is a ratio of two numbers of the clock alone."""
    N, M = 9, 4
    c = [0.5, 0.4 + 0.3j, -0.5j, 0.5]
    size = sqrt(sum(abs(x) ** 2 for x in c))
    c = [x / size for x in c]
    worst = 0
    for a, b in ((0.0, 0.3), (0.2, 1.1), (1.0, 2.9)):
        ra = [exp(-1j * k * a) / sqrt(N) for k in range(N)]
        rb = [exp(-1j * k * b) / sqrt(N) for k in range(N)]
        overlap = sum(x.conjugate() * y for x, y in zip(ra, rb))
        clock = sum(abs(c[m]) ** 2 * ra[m] * overlap * rb[m].conjugate() for m in range(M))
        rest = sum((ra[m].conjugate() * c[m]).conjugate() * (rb[m].conjugate() * c[m]) for m in range(M))
        worst = max(worst, abs(clock / overlap - rest))
    assert worst < 1e-12
    return worst


def price():
    """A clock with a bell-shaped reading of width w, and a rest with two levels whose energies differ by e. The map that stops the rest turns the reading x by exp(i e x).
    Its disturbance of a reading is known exactly, and the theorem gives a lower limit."""
    rows = []
    for ew in (0.01, 0.1, 0.5, 1.0, 3.0):
        cost = sqrt(1 - rexp(-ew * ew))
        least = max(rexp(-(d * d) / 8) * abs(sin(ew * d / 2)) for d in (k / 200 for k in range(1, 4000)))
        assert least <= cost + 1e-12
        # The same from a grid.
        n, L = 4001, 12.0
        xs = [-L + 2 * L * k / (n - 1) for k in range(n)]
        p = [rexp(-x * x / 2) for x in xs]
        t = sum(p)
        mean = sum(q * exp(1j * ew * x) for q, x in zip(p, xs)) / t
        assert abs(sqrt(max(0.0, 1 - abs(mean) ** 2)) - cost) < 1e-6
        rows.append((ew, cost, least))
    return rows


def main():
    n, one = counts()
    print(f"Freedom counted exactly for {n} clocks: one map of the rest for each group of linked readings. In {one} of them all readings are linked and one map is left.")
    print("Three sharp readings leave 12 free numbers for a rest with two levels. Three overlapping ones leave 4.")
    worst = seen_on_clock()
    print(f"The change of the rest, computed from the clock alone, is right up to {worst:.0e}.")
    print("energy x width   price of stopping   lower limit from the theorem")
    for ew, cost, least in price():
        print(f"{ew:14.2f} {cost:19.4f} {least:30.4f}")


if __name__ == "__main__":
    main()
