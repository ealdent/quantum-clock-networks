"""Exact rational checks of the logical crossing sector, never a simulation of JT."""
from fractions import Fraction as Q
from itertools import product

I = range(4)


def matrix(f):
    return [[f(i, j) for j in I] for i in I]


def state(c, b, old=False):
    # Basis marker, memory. X_A X_M is off diagonal across both bits.
    def entry(i, j):
        base = int(i == j) + b * int(i ^ j == 3)
        signal = c * (-1)**(i//2) * int(i ^ j == (0 if old else 1))
        return (base + signal)/4
    return matrix(entry)


def projected(m):
    return matrix(lambda i, j: (m[i][j] + m[i ^ 2][j ^ 2])/2)


def crossed_x(m, twice_phase, invariant=False):
    # Phase in units of pi/2. The cosine is all that the real report sees.
    # Memory X_M swaps the two logical cells. Re D_2 compresses to X_M/2.
    cosines = (1, 0, -1, 0)
    def phase(i):
        return twice_phase * 2**(i//2+i%2)
    return sum(m[i][i ^ 1] * cosines[(phase(i)-phase(i ^ 1)) % 4]
               for i in I)/(2 if invariant else 1)


def score(a, b):
    # Guess 'unprojected' on minus, 'projected' on plus.
    return Q(1,2) + (b-a)/4


def run():
    count = 0
    cases = 0
    for x, y in product(range(10), repeat=2):
        c, b = Q(x,10), Q(y,10)
        if c*c + b*b >= 1:
            continue
        count += 1
        a = state(c, b)
        z = state(c, b, old=True)
        assert projected(a) == projected(z) == state(Q(0), b)
        for i,j in product(range(2),repeat=2):
            assert a[i][j]+a[i+2][j+2] == Q(int(i==j), 2)
            assert a[2*i][2*j]+a[2*i+1][2*j+1] == Q(int(i==j), 2)
        assert sum(a[i][i ^ 3] for i in I) == b
        for n in range(-5, 6):
            # Four phases are theta,2 theta,2 theta,4 theta with theta=n pi.
            m = crossed_x(a, 2*n)
            d = crossed_x(projected(a), 2*n)
            assert d == 0 and m == (-c if n%2 else 0)
            assert crossed_x(z, 2*n) == crossed_x(projected(z), 2*n) == 0
            assert score(m,d) == Q(1,2)+c*(n%2)/4
            # A marker shift by either one of the two log cells.
            u = crossed_x(a, 2*n, True)
            v = (crossed_x(a, n, True) + crossed_x(a, 4*n, True))/2
            if n%2:
                assert (u,v) == (-c/2,c/8)
                assert score(u,v) == Q(1,2) + 5*c/32
                assert score(m/2,d/2) == Q(1,2)+c/8
                assert score(u/2,v/2) == Q(1,2)+5*c/64
            cases += 1
    assert Q(1,2)+Q(3,5)/4 == Q(13,20)
    assert Q(1,2)+5*Q(3,5)/32 == Q(19,32)
    print(count, "full-rank logical states and", cases, "exact phase and dilation comparisons.")


if __name__ == "__main__":
    run()
