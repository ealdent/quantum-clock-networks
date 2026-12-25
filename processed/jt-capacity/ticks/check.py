"""Exact witness checks. No floating-point operations or third-party packages."""
from fractions import Fraction as F


def pair_root_overlap(p, q, t, i):
    """Root overlap when ratio is t² to left of cut and inverse on right."""
    result = F(0)
    for j, (x, y) in enumerate(zip(p, q)):
        root = t * (x if j <= i else y)
        assert root >= 0 and root**2 == x*y
        result += root
    return result


def witness(n, t):
    a = t*t
    s = (1-a)/(1+a)
    c = 2*t/(1+a)
    assert 0 <= min(c, s) and s*s+c*c == 1
    weight = [1/(1+a)]+[s]*(n-2)+[1/(1+a)]
    rows = [[weight[j]*a**abs(i-j) for j in range(n)] for i in range(n)]
    for i, row in enumerate(rows):
        assert sum(row) == 1 and min(row) >= 0
        assert row[i] == max(r[i] for r in rows)
        if i+1 < n:
            assert sum(row[:i+1]) == 1/(1+a)
            assert pair_root_overlap(row, rows[i+1], t, i) == c
            assert sum(abs(x-y) for x, y in zip(row, rows[i+1])) == 2*s
    diag = sum(rows[i][i] for i in range(n))
    assert diag == 1+(n-1)*s
    # An input-independent white mixture makes the entire family full rank.
    for eta in (F(1, 100), F(1, 4), F(1)):
        total = sum((1-eta)*rows[i][i]+eta/n for i in range(n))
        assert total == 1+(1-eta)*(n-1)*s


def bernoulli_series(s):
    # Relative entropy of ((1+s)/2,(1-s)/2) from fair in nats.
    # Positive even powers give rigorous partial and tail bounds.
    k = 8
    partial = sum(s**(2*j)/(2*j*(2*j-1)) for j in range(1, k+1))
    upper = partial+s**(2*k+2)/((2*k+2)*(2*k+1)*(1-s*s))
    # For 0<s<1 the squared arc length (asin s)^2 is in [s²,s²/(1-s²)].
    return partial*(1-s*s)/s**2, upper/s**2


def main():
    count = 0
    for n in (2, 3, 4, 5, 9, 13, 21, 32):
        for step in range(17):
            witness(n, F(step, 16))
            count += 1
    lo, hi = bernoulli_series(F(1, 1000))
    assert F(499999, 10**6) < lo < hi < F(500001, 10**6)
    print(f'{count} exact fixed-decoder extremizers including endpoints and mixed limits.')
    print('Small-arc binary example: 0.499999 < I/L² < 0.500001 (nats).')


if __name__ == '__main__':
    main()
