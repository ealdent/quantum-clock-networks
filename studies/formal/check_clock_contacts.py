"""Static comparisons of legal pairs, with no assignment of occupations.

All rank calculations concern a *single fixed* set of flags read from
one pair. The cut example enumerates integer tables independently of
the real-valued optimization proof.
"""
from itertools import combinations, product

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def fault(a, i):
    return (a[i] == a[i-1]) == (i == 0)


def allowed(a, b):
    n = len(a)
    d = [fault(a, i) for i in range(n)]
    m = [x != y for x, y in zip(a, b)]
    return all((not m[i] or d[i] != d[(i+1) % n])
               and (not d[i] or m[i] != m[i-1]) for i in range(n))


def miss(a, b, i):
    return (a[i-1] ^ b[i]) != (i == 0)


def access(a, i):
    return a[i] or (i == 0 and a[1]) or (i == len(a)-1 and a[-2])


def test(n):
    cells = range(n)
    masks = list(product((0, 1), repeat=n))
    flags = [a for a in masks if sum(fault(a, i) for i in cells) == 1]
    pairs = [(a, b) for a in flags for b in masks if allowed(a, b)]
    assert len(pairs) == 4*n and all((b, a) in pairs for a, b in pairs)

    # XOR differences of two candidate lamp strings with identical
    # visible pads, marks and parity. No choice of lamps is privileged.
    hidden = {a: {q for q in masks if not sum(q) % 2 and
                  not any(u and v for u, v in zip(q, a))} for a in flags}
    for a, b in pairs:
        for i in cells:
            gain = (hidden[a] <= hidden[b] and any(q[i] for q in hidden[b])
                    and not any(q[i] for q in hidden[a]))
            assert gain == (access(a, i) and not access(b, i))
            if 0 < i < n-1:
                assert gain == (a[i] == 1 and b[i] == 0)

    neg = []
    for a, b in pairs:
        k, = [i for i in cells if a[i] != b[i]]
        neg.append(fault(b, k))
    diag = np.array([[miss(a, b, i) for a, b in pairs] for i in cells], dtype=int)
    np.testing.assert_array_equal(diag.sum(axis=0), 2*np.array(neg))
    for length in range((n+1)//2):
        for sites in combinations(cells, length):
            assert any(z and not any(diag[i, j] for i in sites) for j, z in enumerate(neg))
    np.testing.assert_array_equal(diag[::2].any(axis=0), neg)
    assert np.linalg.matrix_rank(diag) == n - int(n % 2 == 0)

    # Incidence matrices applied to an arbitrary vector of pair weights.
    def matrix(read):
        labels = [read(a, b) for a, b in pairs]
        return [[v == z for v in labels] for z in sorted(set(labels))]

    def rank(*rows):
        return np.linalg.matrix_rank(np.vstack(rows).astype(float))

    banks = matrix(lambda a, b: a) + matrix(lambda a, b: b)
    unordered = matrix(lambda a, b: tuple(sorted((a, b))))
    assert rank(banks) == 4*n-2
    assert rank(banks, unordered) == 4*n-1
    corners = []
    for k in cells:
        here = matrix(lambda a, b: (a[k-1], a[k], b[k]))
        corners.extend(here)
        assert rank(banks, here) == 4*n
        assert rank(banks, unordered, diag[k]) == 4*n
        for j in cells:
            assert rank(banks, matrix(lambda a, b: (a[k], b[j]))) < 4*n
    assert rank(corners) == 4*n
    if n == 6:
        print("Six cells: ranks from bank marginals, plus unordered pairs, plus one corner")
        print(rank(banks), rank(banks, unordered), rank(banks, matrix(lambda a, b: (a[0], a[1], b[1]))))
        stationary(pairs, np.array(neg), diag)


def stationary(pairs, neg, diag):
    def adjacent(a, b, c, d):
        u = [i for i in range(6) if a[i] != c[i]]
        v = [i for i in range(6) if b[i] != d[i]]
        return (len(u) == len(v) == 1 and (u[0]-v[0]) % 6 in (1, 5)
                and any(a[i] != b[i] for i in u+v))

    links = np.array([[adjacent(*x, *y) for x in pairs] for y in pairs], dtype=int)
    np.testing.assert_array_equal(links, links.T)
    assert np.all(links.sum(axis=0) == 2)
    twice_h = 2*np.eye(len(links), dtype=int) - links
    profile = [2 if fault(a, 0) or fault(a, 3) else -1 for a, _ in pairs]
    wave = neg * profile
    assert np.all(twice_h @ neg.astype(int) == 0)
    np.testing.assert_array_equal(twice_h @ wave, 3*wave)
    np.testing.assert_array_equal(diag @ (wave**2), [10, 4, 10, 10, 4, 10])
    assert sum(wave**2) == sum(wave[neg]**2) == 24
    # Even the complete two-flag histogram at cell 2 is shared
    # with a ground wave equally weighted on both orientations.
    for x, y in product((0, 1), repeat=2):
        take = [a[0] == x and b[1] == y for a, b in pairs]
        assert sum(wave[take]**2) == sum(take)
    print("Stationary mode: reverse weight 24/24, mismatch 4/24, estimate 1/2")


def cuts():
    # Edges are listed once each. The two weights are opposite orders.
    edges = [(0, 1, 4, 2), (1, 2, 2, 0), (2, 4, 2, 0),
             (1, 3, 2, 2), (3, 4, 2, 2), (4, 0, 4, 2)]

    def rows(t):
        weight = [0]*5
        for (u, v, a, b), x in zip(edges, t):
            weight[u] += x
            weight[v] += a+b-x
        return weight

    base = tuple(a for _, _, a, _ in edges)
    candidates = [t for t in product(*(range(a+b+1) for _, _, a, b in edges))
                  if rows(t) == rows(base)]

    def fee(fixed, yes):
        def cost(s):
            def side(i, j):
                return (j == yes) if i == 0 else s[i-1]
            return sum((b if side(u, v) else a)
                       for i, (u, v, a, b) in enumerate(edges)
                       if i not in fixed and side(u, v) != side(v, u))
        return min(map(cost, product((False, True), repeat=4)))

    print("Fixed contacts: possible yes weights out of six")
    for fixed, interval in [((), (0, 6)), ((1,), (2, 6)), ((3,), (2, 4)), ((1, 3), (4, 4))]:
        y = {t[0] for t in candidates if all(t[i] == base[i] for i in fixed)}
        bounds = base[0]-fee(fixed, 4), base[0]+fee(fixed, 1)
        assert interval == bounds and y == set(range(bounds[0], bounds[1]+1))
        print(f"{fixed!s:6}  {min(y)} to {max(y)}")


for size in range(2, 10):
    test(size)
print("Verified 2..9 cells, all pairs, all sites and all smaller diagonal sets")
cuts()
