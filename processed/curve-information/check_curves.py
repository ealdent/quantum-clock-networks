"""Outward rational enclosures. No external packages, no floating point decisions."""
from fractions import Fraction as Q
from math import factorial, isqrt

def cosine(x):
    assert 0 <= x <= Q(3, 2)
    s = sum((-1)**k * x**(2*k) / factorial(2*k) for k in range(12))
    return s, s + x**24/factorial(24)

def root(x):
    assert x > 0
    m = 10**20
    n = isqrt(int(x*m*m))
    return Q(n,m), Q(n+1,m)

def log1to2(x):
    assert 1 <= x <= 2
    v = (x-1)/(x+1)
    s = sum(2*v**(2*k+1)/(2*k+1) for k in range(23))
    return s, s+2*v**47/(47*(1-v*v))

def minus_log(x):
    assert 0 < x <= 1
    k=0
    while x<1:
        k+=1
        x*=2
    a,b=log1to2(x)
    c,d=log1to2(Q(2))
    return k*c-b,k*d-a

def entropy(intervals):
    lo=hi=Q(0)
    for a,b in intervals:
        assert 0 < a <= b <= 1
        lo+=a*minus_log(b)[0]
        hi+=b*minus_log(a)[1]
    return lo,hi

def ternary():
    # Equal angles. The two outer probabilities are a, inner probability p.
    p,r=Q(1393,10000),Q(2705,10000)
    a=(1-p)/2
    x0,x1=cosine(Q(144037,100000))
    assert 0 < x0 <= x1 < Q(131,1000) < r
    u=a*(1-r)
    s=1-u
    d0,d1=a*p*(r-x1),a*p*(r-x0)
    z0,z1=root(s*s-4*d1)[0],root(s*s-4*d0)[1]
    tern=entropy([(u,u),((s-z1)/2,(s-z0)/2),((s+z0)/2,(s+z1)/2)])
    binary=entropy([((1+x0)/2,(1+x1)/2),((1-x1)/2,(1-x0)/2)])
    lo,hi=tern[0]-binary[1],tern[1]-binary[0]
    assert Q(8,10**7) < lo <= hi < Q(81,10**8)
    assert 2*a*p/s > x1/(1-x1*x1)
    print("PASS ternary beats binary at L=1.44037 by (8.0,8.1) x 10^-7 nats")
    print("PASS slope comparison covers 1.44037 through pi/2")

def bessel(m,x):
    # Positive series for I_m, geometric majorant after the last term.
    assert m in (0,1) and 0<x<2
    term=(x/2)**m
    s=term
    for k in range(1,14):
        term *= (x/2)**2/(k*(k+m))
        s += term
    return s,s+term/100

def asymptote():
    b=Q(2039,2000)
    z0,z1=bessel(0,b)
    t0,t1=bessel(1,b)
    c0,c1=t0/z1,t1/z0
    angle=Q(1100381,1000000)
    assert cosine(angle)[1]<c0
    x=b*c1
    assert 0<x<1
    e=sum((-x)**k/factorial(k) for k in range(14))
    assert z0*e/angle > Q(73119,100000)
    print("PASS large-length lim exp(C(L))/L > 0.73119")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Enable assertions")
    ternary()
    asymptote()
