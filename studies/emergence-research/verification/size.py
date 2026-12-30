"""Compressed exact certificate for a finite calibration counterexample.
No tensor of size N is allocated. The rational grid accounts for every modified slot.
"""
from fractions import Fraction as Q
from math import ceil, isqrt


def rate(x):
    return 1 / (2+x)


def chain(x, y, rho, m):
    k, d = rate(Q(x)), rate(Q(y))
    n = ceil((k-d)/rho)
    return [round(m*(1/(k+(d-k)*i/n)-2)) for i in range(n+1)]


def root_upper(x, bits=90):
    k = isqrt(x.numerator * (1 << (2*bits)) // x.denominator)
    return Q(k+1, 1 << bits)


def certificate(eps):
    rho = eps/10
    D = ceil(4/eps**2)
    count = 2+ceil((rate(Q(1))-rate(Q(2)))/rho)+ceil((rate(Q(4))-rate(Q(D)))/rho)
    m = ceil(count*(30/eps)**2)
    h = Q(1, m)
    a = chain(1, 2, rho, m)
    b = chain(4, D, rho, m)
    assert a[0] == m and a[-1] == 2*m and b[0] == 4*m and b[-1] == D*m
    assert len(set(a+b)) == len(a+b) == count
    N = 2*(1+m*D)
    assert N*h >= 4 and 2*(1+max(a+b)) <= N
    drop = max(rate(x*h)-rate(y*h) for row in (a, b) for x, y in zip(row, row[1:]))
    assert drop <= rho+h/4
    leg = 2*drop + Q(1, 3)*root_upper(Q(4, D)) + Q(2, D)
    omega = 2*root_upper(h*count)
    cross = 4*root_upper(8*h*count/2)
    upper = leg+omega*(2+omega)+cross
    assert upper < eps and (1+h+4+h)/2 <= 4
    return D, count, m, N+1, upper


if __name__ == "__main__":
    for den in (10, 30, 100, 300, 1000, 10000):
        eps = Q(1, den)
        D, count, m, levels, upper = certificate(eps)
        print(f"epsilon=1/{den}, D={D}, moved={count}, 1/h={m}, "
              f"levels={levels}, upper={float(upper):.10g}")

