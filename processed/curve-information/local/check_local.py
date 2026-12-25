"""Enclose the crossing of the two relaxed entropies by rational intervals."""

from fractions import Fraction as Q


def positive_log(x):
    """For x>=1, bound log(x) by the atanh expansion with geometric tail."""
    assert 1 <= x <= 3
    z = (x-1)/(x+1)
    n = 24
    acc = sum(2*z**(2*k+1)/(2*k+1) for k in range(n))
    return acc, acc + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def crossing(a):
    """Return an enclosure of (2+a)/a times H_1(a)-H_2(a)."""
    u, v = positive_log((1+a)/(1+a/2))
    p, q = positive_log(1/a)
    g, h = positive_log(Q(2))
    return (2+a)*u/a + p/(1+a)-2*h, (2+a)*v/a + q/(1+a)-2*g


def atan(x):
    """Alternating arctangent series, bounding by consecutive partial sums."""
    assert 0 < x < 1
    n = 54
    low = sum((-1)**k*x**(2*k+1)/(2*k+1) for k in range(n))
    return low, low + x**(2*n+1)/(2*n+1)


def main():
    if not __debug__:
        raise SystemExit("Run without Python optimization.")
    assert crossing(Q("0.49"))[0] > 0
    assert crossing(Q("0.5"))[1] < 0
    left, right = Q("0.70210075237919"), Q("0.70210075237920")
    assert crossing(left**2)[0] > 0
    assert crossing(right**2)[1] < 0
    assert Q("1.2242689485617") < 2*atan(left)[0]
    assert 2*atan(right)[1] < Q("1.2242689485619")
    assert Q("1.2214519287783") < 2*atan(Q("0.7"))[0]
    assert 2*atan(Q("0.7"))[1] < Q("1.2214519287785")
    print("PASS: 1.2242689485617 < relaxed crossing < 1.2242689485619 radians")
    print("PASS: 1.2214519287783 < 2 atan(0.7) < 1.2214519287785 radians")


if __name__ == "__main__":
    main()
