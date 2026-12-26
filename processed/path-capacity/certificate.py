"""Rational lower certificate. Python standard library. No floats for decisions."""
from fractions import Fraction as Q
from math import factorial, isqrt

D = 10**16

def cos_interval(x):
    assert 0 <= x <= 3
    s = sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(12))
    return Q(s*D//1,D), Q((s+x**24/factorial(24))*D//1+1,D)

def log12(x):
    assert 1 <= x <= 2
    y = (x-1)/(x+1)
    a = sum(2*y**(2*i+1)/(2*i+1) for i in range(12))
    return a, a+2*y**25/(25*(1-y*y))

def log_interval(x):
    assert x > 0
    n = 0
    while x < 1:
        n -= 1
        x *= 2
    while x > 2:
        n += 1
        x /= 2
    a,b = log12(x)
    c,d = log12(Q(2))
    return a+min(n*c,n*d), b+max(n*c,n*d)

def sqrt_interval(x):
    assert x > 0
    y = isqrt(x*D*D//1)
    return Q(y,D), Q(y+1,D)

def check(i,p100,r100):
    L = Q(i,100)
    x,y = cos_interval(L)
    if p100 == 0:
        eig = [((1+x)/2,(1+y)/2),((1-y)/2,(1-x)/2)]
    else:
        p,r = Q(p100,100),Q(r100,100)
        a = (1-p)/2
        assert -1 < x <= y < r < 1
        u = a*(1-r)
        s = 1-u
        z = sqrt_interval(s*s-4*a*p*(r-x))[0]
        w = sqrt_interval(s*s-4*a*p*(r-y))[1]
        eig = [(u,u),((s-w)/2,(s-z)/2),((s+z)/2,(s+w)/2)]
    assert all(0 < a <= b < 1 for a,b in eig)
    H = -sum(a*log_interval(b)[1] for a,b in eig)
    # pi > 3.14. Verify absolute slack .04 including right end of cell.
    assert H > log_interval(1+2*(L+Q(1,100))/Q(314,100)+Q(4,100))[1], i

def ternary_crossing():
    L = Q(144036603428,10**11)
    x,y = cos_interval(L)
    p,r = Q(139297634,10**9),Q(270853333,10**9)
    a = (1-p)/2
    assert 0 < x <= y < r < 1
    u = a*(1-r)
    s = 1-u
    z = sqrt_interval(s*s-4*a*p*(r-x))[0]
    w = sqrt_interval(s*s-4*a*p*(r-y))[1]
    eig = [(u,u),((s-w)/2,(s-z)/2),((s+z)/2,(s+w)/2)]
    assert all(0 < a <= b < 1 for a,b in eig)
    ternary_lo = -sum(a*log_interval(b)[1] for a,b in eig)
    binary_hi = -sum(b*log_interval(a)[0] for a,b in [
        ((1+x)/2,(1+y)/2),((1-y)/2,(1-x)/2)])
    assert ternary_lo > binary_hi + Q(1,10**13)
    print('PASS explicit ternary advantage > 1e-13 nats at L=1.44036603428')

def run():
    if not __debug__:
        raise RuntimeError('Assertions required')
    ternary_crossing()
    for i in range(120,278):
        p,r = next((p,r) for stop,p,r in [
            (144,0,0),(153,17,27),(165,21,26),(180,24,23),
            (195,27,19),(215,29,15),(240,31,9),(278,32,5)] if i < stop)
        check(i,p,r)
    print('PASS 158 rational cells from 1.20 to 2.78, W > 1 + 2L/pi + 0.04')
    # Tile length 1.50 + pi/2. Remainder in [1.2,2.7+pi/2).
    assert Q(4,100) > (1+2*Q(3,2)/Q(314,100))/100
    assert Q(4,100) > (2+2*Q(27,10)/Q(314,100))/100
    print('PASS orthogonal extension and tile margins for factor 1.01')
if __name__ == '__main__':
    run()
