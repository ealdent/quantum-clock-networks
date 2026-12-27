"""Rational verification of the two-contact dial and record-distance examples."""

from fractions import Fraction as F
from itertools import combinations, product


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def mv(a, x):
    return tuple(dot(row, x) for row in a)


def mm(a, b):
    return tuple(mv(tuple(zip(*b)), row) for row in a)


def scale(f, a):
    return tuple(tuple(f*x for x in row) for row in a)


def add(a, b):
    return tuple(tuple(x+y for x, y in zip(row, col, strict=True))
                 for row, col in zip(a, b, strict=True))


def sub(a, b):
    return add(a, scale(-1, b))


def outer(x, y):
    return tuple(tuple(a*b for b in y) for a in x)


def projector(x):
    return scale(F(1, dot(x, x)), outer(x, x))


def unit(n):
    return tuple(tuple(F(i == j) for i in range(n)) for j in range(n))


def trace(a):
    return sum(row[i] for i, row in enumerate(a))


def corner(a):
    return add(a[0, 0], a[1, 1]) == add(a[0, 1], a[1, 0])


def phases(o, s):
    return (1, (-1)**(o*s), (-1)**o)


def bare(t):
    blocks, plus, hidden, gaps = {}, {}, {}, []
    eps = t*t/(2+t*t)
    for o, s in product(range(2), repeat=2):
        # Only the first term sees o and only the second sees s.
        p = projector((-t*(-1)**o, 0, F(1)))
        q = projector((-(1-s)*t, t, -s))
        a = add(p, q)
        x = (1, (-1)**(o*s), t*(-1)**o)
        assert mv(a, x) == (0, 0, 0)
        # On the complement of the dark vector: (H-I)^2 = overlap^2 I.
        u = sub(unit(3), projector(x))
        off = sub(a, u)
        overlap2 = trace(mm(p, q))
        assert overlap2 < 1 and mm(off, off) == scale(overlap2, u)
        assert trace(off) == 0
        assert overlap2 == (1/(1+t*t)**2 if s else t*t/(2*(1+t*t)))
        blocks[o, s] = a
        gaps.append(overlap2)
        plus[o, s] = dot((1, 1, 0), mv(a, (1, 1, 0)))/2
        hidden[o, s] = a[2][2]
        if not (o and s):
            assert (1-eps)*plus[o, s] == eps*hidden[o, s]
    assert corner(blocks)
    # Direct check of the upper bound on the live expectation.
    assert (1-eps)*plus[1, 1] == eps*hidden[1, 1]
    if t <= 1:
        overlap = 1/(1+t*t)
        assert max(gaps) == overlap**2
        assert (1-overlap)/(1+overlap) == eps


def copied(t):
    # Order (dial, flag) = 00,01,10,11,20,21. Flag 1 singles out dial 1.
    pair, full = {}, {}
    n = 2+t*t
    w = 1/n
    for o, s in product(range(2), repeat=2):
        a, b = (-1)**o, (-1)**(o*s)
        v = (1, 0, 0, b, a*t, 0)
        w0, w1, w2 = 1/n, w, t*t/n
        # Pair part. On mismatched flags the diagonal is 2.
        g = [list(row) for row in scale(2, unit(6))]
        g[0][0], g[3][3], g[4][4] = 1-w0, 1-w1, 1-w2
        for flag in (0, 1):
            g[flag][4+flag] = g[4+flag][flag] = -a*t/n
        g = tuple(tuple(row) for row in g)
        r, z = (1, 0, 0, 0, a*t, 0), (0, 0, 0, b, 0, 0)
        k = scale(-1/n, add(outer(r, z), outer(z, r)))
        h = add(g, k)
        pair[o, s], full[o, s] = g, h
        assert mv(h, v) == (0,)*6
        assert mm(k, k) == scale(w*(1-w), add(projector(r), projector(z)))
        # On the matched sector H = I - |v><v|/n. On its complement
        # every row has diagonal two and off-diagonal sum at most one.
        match = (0, 3, 4)
        expected = sub(unit(6), projector(v))
        assert all(h[i] == expected[i] for i in match)
        assert all(h[i][i]-sum(abs(x) for j, x in enumerate(h[i]) if j != i) >= 1
                   for i in (1, 2, 5))
        # Tracing a copy out of the bare code loses exactly 2w(1-w).
        assert 1 - (dot(r, r)**2 + dot(z, z)**2)/n**2 == 2*w*(1-w)
    assert pair[0, 0] == pair[0, 1] and pair[1, 0] == pair[1, 1]
    assert not corner(full)
    # Any singleton cut has a pair of opposite relative sign patterns.
    for i in range(3):
        table = [phases(*p) for p in product(range(2), repeat=2)]
        assert any(all(a[i]*a[j] == -b[i]*b[j] for j in range(3) if i != j)
                   for a, b in combinations(table, 2))


def many_copies(m):
    # Basis coordinates D, observer, carrier, and m binary flags.
    # Trace the difference of the two off-diagonal tests to each support.
    n, checked = m+3, 0
    for i, (p, q) in enumerate([((0, 0), (1, 1)), ((1, 0), (1, 1)), ((0, 0), (1, 0))]):
        degrees = set()
        for mask in range(2**n):
            keep = tuple(k for k in range(n) if mask & (1 << k))
            entries = {}
            for z, sign in ((p, 1), (q, -1)):
                x = (i, *z) + (1,)*m
                for j in range(3):
                    if j == i:
                        continue
                    y = (j, *z) + (0,)*m
                    if any(x[k] != y[k] for k in range(n) if k not in keep):
                        continue
                    entry = tuple((x[k], y[k]) for k in keep)
                    amp = sign*phases(*p)[i]*phases(*p)[j]
                    entries[entry] = entries.get(entry, 0) + amp
            if any(entries.values()):
                degrees.add(len(keep))
            checked += 1
        assert min(degrees) == m+2
    return checked


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    ratios = sorted({F(i, j) for i in range(1, 16) for j in range(1, 16)})
    for t in ratios:
        bare(t)
        copied(t)
    print(f'PASS: {len(ratios)} exact amplitude ratios, {4*len(ratios)} sectors per model, '
          f'{sum(t <= 1 for t in ratios)} sharp bare gaps, all sharp copy distances.')
    supports = sum(many_copies(m) for m in range(1, 9))
    print(f'PASS: {supports} support tests across the three cuts for 1–8 copies.')
