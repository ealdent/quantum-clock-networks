"""Exact checks using only the standard library. Run with assertions enabled."""

from fractions import Fraction as F
from itertools import permutations, product
from math import factorial
from random import Random

if not __debug__:
    raise SystemExit("Run Python without -O so assertions are enabled.")

ZERO = (0, 0)


def shift(v):
    """One maximum-delay step multiplied by 25, on Gaussian integers."""
    (x, y), (u, v_im) = v[-2:]
    # z=(3+4i)/5. First compute 5*z times the last coordinate.
    r, s = 3 * u - 4 * v_im, 4 * u + 3 * v_im
    first = (15 * x + 4 * r, 15 * y + 4 * s)
    last = (20 * x - 3 * r, 20 * y - 3 * s)
    return [first, *((25 * a, 25 * b) for a, b in v[:-2]), last]


def inner(x, y):
    """Complex inner product, first argument conjugated."""
    real = imag = 0
    for (a, b), (c, d) in zip(x, y):
        real += a * c + b * d
        imag += a * d - b * c
    return real, imag


def grams(d):
    """Build the actual states through lag 2t, check unitarity and the signal."""
    basis = [[(int(i == j), 0) for i in range(d)] for j in range(d)]
    columns = [shift(x) for x in basis]
    for i, x in enumerate(columns):
        for j, y in enumerate(columns):
            assert inner(x, y) == (625 * (i == j), 0)
    t = d - 1
    states = [basis[0]]
    for _ in range(2 * t):
        states.append(shift(states[-1]))
    # f_t is real and nonzero, so nonzero Im f_2t certifies maximum delay.
    assert states[t][0] == (3 * 25**t // 5, 0)
    assert states[2 * t][0][1] != 0
    n = 2 * t - 1
    out = []
    for i in range(n):
        row = []
        for j in range(n):
            a, b = inner(states[i], states[j])
            denom = 25 ** (i + j)
            row.append((F(a, denom), F(b, denom)))
        out.append(row)
    return out


def score(z):
    a, b = z
    return a * a + b * b


def has_same_lags(table, p):
    """Allow ANY lag values, not just those of the planted unitary."""
    n = len(p)
    for k in range(1, n - 1):
        val = table[p[0]][p[k]]
        if any(table[p[j]][p[j + k]] != val for j in range(1, n - k)):
            return False
    return True


def recover(bands):
    """Recover a candidate order from an unordered path and one isolate."""
    n = len(bands)
    m = n // 2
    neighbors = [{j for j, val in enumerate(row) if val} for row in bands]
    (middle,) = [i for i, nb in enumerate(neighbors) if not nb]
    ends = [i for i, nb in enumerate(neighbors) if len(nb) == 1]
    assert len(ends) == 2
    v = ends[0]  # arbitrary orientation
    order = [None] * n
    order[m] = middle
    seen = {middle}
    for r in range(2 * m):
        # Traversal alternates the left and right halves, both descending.
        pos = (m - 1 if r % 2 == 0 else 2 * m) - r // 2
        order[pos] = v
        seen.add(v)
        if r + 1 < 2 * m:
            (v,) = neighbors[v] - seen
    assert len(seen) == n
    return tuple(order)


def exercise(d, rng):
    g = grams(d)
    n = len(g)
    m = d - 2
    t = m + 1
    f = [[score(z) for z in row] for row in g]
    x = F(9, 25)
    full = [[False] * n for _ in range(n)]
    bands = [[False] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            lag = abs(i - j)
            if not lag:
                assert g[i][j] == (1, 0)
                continue
            pred = 0 if lag < t else x if lag == t else (1 - x)**2 * x ** (lag-t-1)
            assert f[i][j] == pred
            full[i][j] = f[i][j] > 0
            signal = lag in (t, t + 1)
            # Adversarial 0.1 absolute error, directed toward the threshold.
            noisy = f[i][j] + (-1 if signal else 1) * F(1, 10)
            bands[i][j] = noisy > F(1, 4)
            assert bands[i][j] == signal

    for k in range(3, n):
        a = max(0, k-t)
        p = list(range(k))
        p[a], p[a+1] = p[a+1], p[a]
        assert p not in (list(range(k)), list(reversed(range(k))))
        assert all(g[i][j] == g[p[i]][p[j]] for i in range(k) for j in range(k))

    indices = tuple(range(n))
    acceptable = {indices, indices[::-1]}
    for _ in range(10):
        p = rng.sample(indices, n)
        shuffled = [[bands[i][j] for j in p] for i in p]
        assert tuple(p[i] for i in recover(shuffled)) in acceptable
    if n <= 9:
        for table in (full, bands):
            fits = {p for p in permutations(indices) if has_same_lags(table, p)}
            assert fits == acceptable
        return 2 * factorial(n)
    return 0


def line_fits():
    """Exhaust all integer fits at tolerance one, translated to y[0]=0."""
    def orders(table):
        n = len(table)
        options = [[0]] + [[j for j in range(-a-1, a+2) if abs(abs(j)-a) <= 1]
                          for a in table[0][1:]]
        for y in product(*options):
            if all(abs(table[i][j] - abs(y[i]-y[j])) <= 1
                   for i in range(n) for j in range(i)):
                yield tuple(sorted(range(n), key=lambda i: y[i]))

    # From anchor 0 the observed radii are 0,3,7,12 with a residual of one.
    distances = ((0, 3, 7, 12), (3, 0, 5, 10), (7, 5, 0, 6), (12, 10, 6, 0))
    assert set(orders(distances)) == {(0, 1, 2, 3), (3, 2, 1, 0)}
    boundary = ((0, 2, 4), (2, 0, 3), (4, 3, 0))
    assert {(0, 1, 2), (1, 0, 2)} <= set(orders(boundary))


def unrestricted_gaps():
    """One fixed, nonperiodic qubit orbit (1,z^j)/sqrt(2), z=(3+4i)/5."""
    # For a gap q, Euclidean distance squared to the target is 1-Re(z^q).
    # Select a near period with enough margin to add it five times.
    re, im, den = 1, 0, 1
    for q in range(1, 10001):
        re, im, den = 3*re - 4*im, 4*re + 3*im, 5*den
        if q > 4 and 25 * 10000 * (den-re) < den:
            break
    else:
        raise AssertionError("near period not found")
    # Check each actual return exactly, independent of the triangle bound.
    errors = []
    r, s, scale = 1, 0, 1
    for _ in range(5):
        r, s, scale = r*re-s*im, s*re+r*im, scale*den
        assert 10000 * (scale-r) < scale
        errors.append(F(scale-r, scale))
    for p in permutations(range(5)):
        times = [v + (i+1)*q for i, v in enumerate(p)]
        assert all(a < b for a, b in zip(times, times[1:]))
        assert all(t - v == (i+1)*q and errors[i] < F(1,10000)
                   for i, (t, v) in enumerate(zip(times, p)))
    return q


if __name__ == "__main__":
    line_fits()
    rng = Random(42001)
    count = sum(exercise(d, rng) for d in list(range(3, 15)) + [20, 32])
    print("Exact orbit, Gram swaps, path and 0.1 noise checks passed for d=3..14,20,32.")
    print(f"Exhaustive d=3..6: {count:,} permutation tests across both graphs.")
    q = unrestricted_gaps()
    print(f"All 120 orders on a single nonperiodic orbit at vector error <0.01, q={q}.")
