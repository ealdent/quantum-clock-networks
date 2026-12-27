"""Exact Gaussian-rational controlled rotations of 8 by 8 densities."""
from fractions import Fraction as F
from itertools import product

I = range(8)  # binary spectator, marker, memory
sign = lambda i, mask: -1 if i & mask else 1
c = b = t = F(3, 5)
r = F(12, 25)


def source(which, i, j):
    m, a, s = [sign(i, mask) for mask in (1, 2, 4)]
    if which == "parity":  # separate fair spectator
        return (1+c*a*m)*((i == j)+b*(i ^ 3 == j))/8
    if which == "extra":
        return (1+t*s*m)*((1+c*a)*(i == j)+b*m*(i ^ 2 == j))/8
    if which == "shared":
        return (1+r*m*(a+s))*(i == j)/8
    raise ValueError(which)


def make(which, dephase):
    def entry(i, j):
        x = source(which, i, j)
        return (x + source(which, i ^ 2, j ^ 2))/2 if dephase else x
    return [[entry(i, j) for j in I] for i in I]


def rotate(d, phases):
    # Entries of U d U† with U_j = u_j I - i v_j X.
    def entry(i, j):
        u, v = phases[(i >> 1) & 1]
        w, z = phases[(j >> 1) & 1]
        return (u*w*d[i][j]+v*z*d[i ^ 1][j ^ 1],
                u*z*d[i][j ^ 1]-v*w*d[i ^ 1][j])
    return [[entry(i, j) for j in I] for i in I]


def test():
    n = 0
    phases = [(F(1), F(0)), (F(0), F(1))]
    for u, v, w in [(3, 4, 5), (5, 12, 13), (8, 15, 17)]:
        phases.extend((F(u, w), F(k*v, w)) for k in (-1, 1))
    for which in ["parity", "extra", "shared"]:
        sources = [make(which, d) for d in (False, True)]
        for d in sources:
            assert all(sum(d[i+m][i+k] for i in range(0, 8, 2))
                       == F(m == k, 2) for m, k in product(range(2), repeat=2))
        for pair in product(phases, repeat=2):
            assert all(u*u+v*v == 1 for u, v in pair)
            x, y = [u*u-v*v for u, v in pair]
            a, f = (x+y)/2, (x-y)/2
            for erased, src in enumerate(sources):
                out = rotate(src, pair)
                assert all(out[i][j][0] == out[j][i][0] and
                           out[i][j][1] == -out[j][i][1] for i, j in product(I, I))
                assert sum(out[i][i][0] for i in I) == 1
                z = sum(sign(i, 1)*out[i][i][0] for i in I)
                old = sum(sign(i, 1)*sign(i, 4)*out[i][i][0] for i in I)
                if which == "extra":
                    assert old == t*(a+(1-erased)*c*f)
                    for u, v in product(range(2), repeat=2):
                        for h in (0, 1):
                            assert sum(out[i+u][i+v][h] for i in range(0, 8, 2)) == F(u == v and not h, 2)
                elif which == "parity":
                    assert (z, old) == ((1-erased)*c*f, 0)
                    off = sum(out[i][i+1][1] for i in range(0, 8, 2))
                    (u, v), (w, g) = pair
                    assert z*z+4*off*off == (1-erased)*c*c*(u*g-v*w)**2
                else:
                    assert (z, old) == ((1-erased)*r*f, r*a)
                    assert (1-abs(z)-abs(old))**2 >= 4*abs(z*old)
                n += 1
    print(n, "exact complex density comparisons, three observer encodings.")


if __name__ == "__main__":
    test()
