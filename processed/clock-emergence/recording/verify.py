#!/usr/bin/env python3
"""Exact scalar checks for the graph recording frontier. Python 3.10+, stdlib."""
from fractions import Fraction as Q
from itertools import combinations
from math import isqrt


def eye(n):
    return [[Q(i == j) for j in range(n)] for i in range(n)]


def inverse(a):
    n = len(a)
    work = [r[:] + s for r, s in zip(a, eye(n))]
    for i in range(n):
        d = work[i][i]
        assert d > 0
        work[i] = [x / d for x in work[i]]
        for j in range(n):
            if i != j:
                w = work[j][i]
                work[j] = [x - w*y for x, y in zip(work[j], work[i])]
    assert [r[:n] for r in work] == eye(n)
    return [r[n:] for r in work]


def shifted_laplacian(n, edges, s):
    a = [[s*d for d in r] for r in eye(n)]
    for x, y in edges:
        a[x][x] += 1
        a[y][y] += 1
        a[x][y] -= 1
        a[y][x] -= 1
    return a


def positive_semidefinite(a):
    """Exact pivots, including singular positive semidefinite cases."""
    work = [r[:] for r in a]
    for i, row in enumerate(work):
        if row[i] < 0:
            return False
        if not row[i]:
            if any(row[i:]):
                return False
            continue
        for j in range(i + 1, len(a)):
            w = work[j][i] / row[i]
            for k in range(i + 1, len(a)):
                work[j][k] -= w * row[k]
    return True


def sqrt_exact(x):
    r = Q(isqrt(x.numerator), isqrt(x.denominator))
    assert r*r == x
    return r


def decode(table):
    # Given only a joint table in unknown column order, recover L / s.
    n = len(table)
    labels = [max(range(n), key=lambda x: table[x][m]) for m in range(n)]
    assert len(set(labels)) == n
    # Column-max normalization keeps all scalars rational and gives R/a.
    shape = [[sqrt_exact(row[m]/table[x][m]) for x in range(n)
              for m in [labels.index(x)]] for row in table]
    mat = inverse(shape)
    row_sum = sum(mat[0])
    return [[z/row_sum - int(x == y) for y, z in enumerate(row)]
            for x, row in enumerate(mat)]


def check(n, edges, s):
    mat = shifted_laplacian(n, edges, s)
    r = inverse(mat)
    a, b = r[0][0], sum(z*z for z in r[0])
    coupling = 1/a
    for m in range(n):
        assert r[m][m] == a
        assert all(a > z > 0 for i, z in enumerate(r[m]) if i != m)
        assert sum(z*z for z in r[m]) == b
        h = [row[:] for row in mat]
        h[m][m] -= coupling
        assert positive_semidefinite(h)
        assert all(sum(z*w for z, w in zip(row, r[m])) == 0 for row in h)
        assert all(r[m][i] == r[i][m] for i in range(n))
    p = [[z*z/(n*b) for z in row] for row in r]
    assert all(sum(row) == Q(1,n) for row in p)
    assert all(sum(col) == Q(1,n) for col in zip(*p))
    # Use a nonuniform, strictly positive pointer prior, permute all columns,
    # then decode. Neither the shift nor the network is passed to decode().
    shuffled = [[2*(i+1)*row[i]/(n+1) for i in reversed(range(n))] for row in p]
    assert sum(map(sum,shuffled)) == 1
    assert decode(shuffled) == [[z/s for z in row] for row in shifted_laplacian(n,edges,Q(0))]
    guess = sum(p[i][i] for i in range(n))
    energy = sum((row[x]-row[y])**2 for row in r for x,y in edges)/(n*b)
    assert guess == a*a/b == a*(energy+s)
    assert energy == a/b-s
    assert energy - coupling*guess == -s
    # Every pairwise overlap is attained in the static pointer mixture.
    q = sum(sum(row)**2 for row in r)/(n*b)
    assert q == 1/(s*s*b)
    # The squared version of q <= (sqrt(G)+sqrt((n-1)(1-G)))^2.
    t = (n-1)*(1-guess)
    assert max(Q(), q-guess-t)**2 <= 4*guess*t
    if len(edges) == n*(n-1)//2:
        assert q >= guess+t and (q-guess-t)**2 == 4*guess*t
        assert energy == n-q
    return coupling, guess, energy, q/n


def main():
    cases = []
    for n in range(3, 11):
        cases.append((n, [(i,(i+1)%n) for i in range(n)]))
        cases.append((n, list(combinations(range(n),2))))
    cases.append((8, [(x,y) for x,y in combinations(range(8),2) if (x^y).bit_count() == 1]))
    shifts = (Q(1,20), Q(1), Q(3), Q(19,2))
    for n, edges in cases:
        rows = [check(n, edges, s) for s in shifts]
        for prev, cur in zip(rows, rows[1:]):
            assert all(prev[k] < cur[k] for k in (0,1,2))
            assert prev[3] > cur[3]
    print(f"{len(cases)*len(shifts)} exact graph/shift cases passed")
    n = 6
    edges = [(i,(i+1)%n) for i in range(n)]
    coupling, guess, energy, occupancy = check(n,edges,Q(1))
    print(f"C6, s=1: lambda={coupling}, guess={guess}, old energy={energy}, "
          f"neighbor overlap={1-energy/2}, ground weight={occupancy}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required. Run without -O.")
    main()
