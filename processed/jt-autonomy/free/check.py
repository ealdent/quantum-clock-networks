"""Exact controls for the free massless diamond port calculation."""
from fractions import Fraction as Q
from itertools import product


def profile(b, q):
    return (1+b*b)*q/(1+b*b*q)


def odds(x):
    return x/(1-x)


def chart():
    trials = 0
    for x, y, z in product(range(1, 20), repeat=3):
        b, q, v = Q(x, 5), Q(y, 20), Q(z, 20)
        upper = profile(b, q)
        assert 0 < upper < 1
        assert odds(upper) == (1+b*b)*odds(q)
        assert 1-profile(b, 1-upper) == q
        assert (upper > v) == ((1+b*b)*odds(q) > odds(v))
        assert upper == 1 - (b-b*q)/(1+b*b*q)/b
        trials += 1
    print(trials, "fractional receiver, involution and separation checks.")


def currents():
    # Discrete d_x d_y = 0. Compare slopes on opposite oriented sides
    # even for nonzero and unequal corner values and old profiles.
    trials = 0
    for f in product(range(-1, 2), repeat=4):
        for g in product(range(-1, 2), repeat=4):
            field = [[f[i]+g[j] for j in range(4)] for i in range(4)]
            for i in range(3):
                assert field[i+1][0]-field[i][0] == field[i+1][3]-field[i][3]
                assert field[0][i+1]-field[0][i] == field[3][i+1]-field[3][i]
            trials += 1
    print(trials, "current transports with independent zero offsets.")


def records():
    # Four amplitudes are indexed by (signal, memory). The X-pinch is a
    # mixture of identity and the signal bit flip. Port exchange leaves
    # the other marginal in the vacated port for either candidate.
    n = 0
    for v in product(range(-3, 4), repeat=4):
        size = sum(x*x for x in v)
        if not size:
            continue
        r = [[Q(x*y, size) for y in v] for x in v]
        def bit(A, i):
            return sum(A[j][j] for j in range(4) if not j&i)
        alt = [[(r[i][j]+r[i^2][j^2])/2 for j in range(4)] for i in range(4)]
        def swap(A):
            perm = [0, 2, 1, 3]
            return [[A[i][j] for j in perm] for i in perm]
        assert bit(alt, 1) == bit(r, 1)
        assert bit(alt, 2) == Q(1,2)
        assert bit(swap(alt), 2) == bit(swap(r), 2)
        assert bit(swap(r), 1) == bit(r, 2)
        score = (bit(swap(r), 1)+1-bit(swap(alt), 1))/2
        assert score == Q(1, 2)+(2*bit(r, 2)-1)/4
        n += 1
    print(n, "material-port comparisons with arbitrary real joint amplitudes.")


if __name__ == "__main__":
    chart()
    currents()
    records()
