"""Interval and noncommuting checks. All assertions use exact arithmetic."""
from fractions import Fraction as F
from math import isqrt
from itertools import product


def root(x):
    scale = 10**12
    n = isqrt(x.numerator * scale**2 // x.denominator)
    a, b = F(n, scale), F(n+1, scale)
    assert a*a <= x < b*b
    return a, b


def phase(center):
    l, h = center-F('0.0000005'), center+F('0.0000005')
    assert 0 < l < h and h**2 * F('2.75')**2 < F('.144')
    low = high = 0
    step = F(1,2048)
    # Separate upper and lower bounds for the constant and quartic terms.
    for n in range(1024):
        u = F('2.25')+step*n
        v = u+step
        wl = F('.144')**2/(4*h*h)-1+F('.088')*u*u+l*l*u**4/4
        wh = F('.144')**2/(4*l*l)-1+F('.088')*v*v+h*h*v**4/4
        assert 0 < wl <= wh
        low += step*root(1/wh)[0]
        high += step*root(1/wl)[1]
    return low, high


def sin2(bounds):
    x, y = (t/2 for t in bounds)
    assert 0 < x <= y < 1
    l = x-y**3/6
    h = y-x**3/6+y**5/120
    assert 0 < l <= h
    return l*l, h*h


def report():
    p, q = sin2(phase(F('.001'))), sin2(phase(F('.0596')))
    l, h = ((x+y)/2 for x, y in zip(p, q))
    assert F('.029') < l < h < F('.031')
    assert l*(F(2)/F('3.142'))**2 > F('.0117')
    # An arbitrary number of extra degrees of freedom cannot reverse
    # the squared-norm compression inequality.
    print(f"Ideal disagreement in [{(10**6*l)//1}, {-((-10**6*h)//1)}]/10^6.")
    print("Sharp extension of angle sign exceeds 1.17% disagreement.")


def mul(p, q):
    a, b, c, d = p
    e, f, g, h = q
    return (a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h)


def sub(p, q):
    return tuple(x-y for x, y in zip(p, q))


def test_sharp():
    one = (F(1), F(0), F(0), F(1))
    projections = [(1-x*x, x*y, x*y, x*x) for i in range(-13,14)
                   for x, y in [(F(2*i,1+i*i), F(1-i*i,1+i*i))]]
    for p, q in product(projections, repeat=2):
        assert mul(p,p) == p
        d = sub(p,q)
        f = mul(mul(p,sub(one,q)),p)
        g = mul(mul(sub(one,p),q),sub(one,p))
        assert sub(mul(d,d),f) == g
        assert mul(d,d) == mul(sub(q,p),sub(q,p))
    print(f"{len(projections)**2} sharp disagreement comparisons.")


if __name__ == '__main__':
    test_sharp()
    report()
