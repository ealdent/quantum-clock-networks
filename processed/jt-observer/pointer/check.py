"""Independent exact checks. Run with Python 3.10 or newer."""
from fractions import Fraction as F
from math import comb


def mul(a, b):
    aa, ab = a
    ba, bb = b
    return aa * ba + c2 * ab * bb, aa * bb + ab * ba


def dot(u, v):
    return tuple(sum(terms) for terms in zip(*(mul(x, y) for x, y in zip(u, v))))


def comparator(i, j, r, d):
    # a + b*c where c=sqrt(r/d). Rows 0,...,r-1 have designated bit 1.
    if i < r and j >= r:
        return 0, F(1, r)
    if i >= r and j < r:
        return 0, F(-1, r)
    size = r if i < r else d - r
    return int(i == j) - F(1, size), F(1, size)


def sectors():
    global c2
    blocks = 0
    for n in range(1, 7):
        D = 2 ** n
        keep = 1  # all ones
        rank = 1
        error = 0
        for k in range(1, n):
            d = comb(n, k)
            r = comb(n-1, k-1)
            assert F(r, d) == F(k, n)
            c2 = F(r, d)
            cols = [[comparator(i, j, r, d) for i in range(d)] for j in range(d)]
            W = range(d)
            for i in W:
                for j in W:
                    assert dot(cols[i], cols[j]) == (int(i == j), 0)
            # Q = R* P R is rational even when the orthogonal R is irrational.
            def Q(i, j):
                return F(1, d) + ((int(i == j)-F(1, r)) if i < r and j < r else 0)
            for i in W:
                for j in W:
                    assert dot(cols[i][:r], cols[j][:r]) == (Q(i, j), 0)
                    assert sum(Q(i, l)*Q(l, j) for l in W) == Q(i, j)
            assert all(sum(Q(i, j) for j in W) == 1 for i in W)
            rank += sum(Q(i, i) for i in W)
            keep += sum(Q(i, j) for i in W for j in W)
            cost = sum((1-Q(i, i) if i < r else Q(i, i)) for i in W)
            assert cost == 2*(1-c2)
            error += cost
            # Check exact polynomial in c for total sharp-string disturbance.
            squares = [mul(col[i], col[i]) for i,col in enumerate(cols)]
            inv = F(1, r)+F(1, d-r)
            assert d-sum(p[0] for p in squares) == 4-(1+c2)*inv
            assert -sum(p[1] for p in squares) == 2*inv-4
            blocks += 1
        assert rank == D//2 and keep == D-1 and error == n-1
        for k in range(11):
            vis = F(k, 10)
            yes = (vis*keep+(1-vis)*rank)/D
            assert (yes+1-rank/D)/2 == F(1, 2)+vis*(F(1, 4)-F(1, 2*D))
    print(f"{blocks} nontrivial blocks through 6 slots: exact orthogonality, readout, "
          "two calibration costs and 66 visibility cases.")


def upper_bounds():
    count = 0
    for n in range(1, 65):
        D = 2 ** n
        for k in range(1, n):
            assert F(comb(n-1, k-1), comb(n, k)) == F(k, n)
        assert sum(2*(1-F(k, n)) for k in range(1,n)) == n-1
        assert sum(comb(n,k)-1 for k in range(n+1)) == D-n-1
        for radius in range((n+1)//2):
            # Allow rotations on [radius+1,n-radius-1] only.
            s = range(radius+1, n-radius)
            gain = sum(comb(n-1,k) for k in s)
            assert 2*gain == sum(comb(n,k) for k in s)
            assert sum(2*(1-F(k,n)) for k in s) == len(s)
            assert all(min(comb(n-1,k-1),comb(n-1,k)) >= comb(n-1,radius)
                       for k in s)
            count += 1
    print(f"{count} symmetric block selections through 64 slots: exact gain and "
          "calibration combinatorics.")


def collective():
    """Spectrum and display costs for m disjoint exchange operators."""
    from math import isqrt
    count = 0
    for m in (1, 2, 8, 32, 64, 128, 256):
        # Tail ranks in a sector containing h groups with unlike letters.
        # Spectral signs there are independent ±1 for every calibration.
        # Coherent probabilities on ±1,0 are (1±eta²)/4, 1/2.
        eta = F(4, 5)
        # ceil(m*eta²/4) for rational eta
        cut = -((-m*eta**2)//4)
        miss = 0
        for h in range(m+1):
            d = 1 << h
            top = (h+cut+1)//2
            r = sum(comb(h,j) for j in range(top,h+1))
            assert r <= d
            if r:
                t = isqrt(r*d-1)+1
                assert (t-1)**2 < r*d <= t*t
                assert r <= t <= d and t*t <= 4*r*d
            # Conditional on h, the number of positive signs is binomial.
            pos = (1+eta**2)/2
            low = sum(comb(h,j)*pos**j*(1-pos)**(h-j) for j in range(min(top,h+1)))
            assert 0 <= low <= 1
            miss += F(comb(m,h),2**m)*low
            count += 1
        assert 0 <= miss <= 1
        if m == 256:
            assert miss < F(1, 100)
    print(f"{count} collective subblocks: exact spectral ranks, rounding, "
          "and noisy exchange tails.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    sectors()
    upper_bounds()
    collective()

