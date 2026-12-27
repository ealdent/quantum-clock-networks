"""Rational certificates for the readout crossover, no third-party dependencies."""
from fractions import Fraction as Q
from math import factorial


def trig(x, offset):
    """Enclose sin (offset 1) or cos (offset 0) by alternating sums."""
    assert 0 <= x <= Q(3, 2) and offset in (0, 1)
    s = sum((-1) ** k * x ** (2*k+offset) /
            factorial(2*k+offset) for k in range(12))
    return s, s + x ** (24+offset) / factorial(24+offset)


def atanh(x):
    assert 0 < x < 1
    n = 125
    partial = sum((x ** (2*k+1) / (2*k+1) for k in range(n)), Q(0))
    return partial, partial + x ** (2*n+1) / ((2*n+1) * (1-x*x))


def crossover(x):
    c0, c1 = trig(x, 0)
    s0, s1 = trig(x, 1)
    h0, h1 = trig(x/2, 1)
    return (c0*atanh(s0)[0] - Q(11, 10)*h1,
            c1*atanh(s1)[1] - Q(11, 10)*h0)


if __name__ == '__main__':
    assert __debug__
    assert crossover(Q(11852508, 10**7))[0] > 0
    assert crossover(Q(11852509, 10**7))[1] < 0
    print('PASS: 1.1852508 < readout slope crossover < 1.1852509 (rational enclosures)')
