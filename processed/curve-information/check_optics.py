"""A finite, outward rational enclosure for the full peak-limited channel at t=1/20."""
from fractions import Fraction as Q
from math import factorial

S = 10**90

def floor(x):
    return Q((x*S).__floor__(),S)

def ceil(x):
    return -floor(-x)

def exp_minus(x):
    assert 0 < x < 128
    z = -x/128
    a = sum(z**k/factorial(k) for k in range(57))
    lo,hi = floor(a + z**57/factorial(57)),ceil(a)
    for _ in range(7):
        lo,hi = floor(lo*lo),ceil(hi*hi)
    return lo,hi

def logsmall(x):
    assert 1 <= x <= 2
    v = (x-1)/(x+1)
    y = sum(2*v**(2*k+1)/(2*k+1) for k in range(70))
    return floor(y),ceil(y+2*v**141/(141*(1-v*v)))

def logpos(x):
    assert x >= 1
    k = 0
    while x > 2:
        k+=1
        x/=2
    lo,hi=logsmall(x)
    a,b=logsmall(Q(2))
    return lo+k*a,hi+k*b

def test():
    if not __debug__:
        raise SystemExit("Enable assertions")
    t=Q(1,20)
    x,y=exp_minus(t)
    a0,a1=(1+x*x)/2,(1+y*y)/2
    b0,b1=1-a1,1-a0
    r0,r1=1-2*y/(1+y*y),1-2*x/(1+x*x)
    assert 0 < r0 < r1 < b0 < b1 < a0 < a1 < 1
    B0,B1=logpos(a0/b1)[0],logpos(a1/b0)[1]
    k0,k1=floor(b0*B0/r1),ceil(b1*B1/r0)
    d0,d1=a0*exp_minus(k1)[0],a1*exp_minus(k0)[1]
    e=d1/r0
    assert 0 < e < 1 and a0-e*r1 > Q(1,2)
    s=2*e*e*r1
    loss=k1*s+(e*b1+s)**2/a0+e*e*b1+s*s/d0
    tail=(b1/a0)**200
    lo,hi=d0-loss,d1+tail/(1-tail)
    l2,h2=logsmall(Q(2))
    hlo=a0*logpos(1/a1)[0]+b0*logpos(1/b1)[0]
    hhi=a1*logpos(1/a0)[1]+b1*logpos(1/b0)[1]
    assert Q("0.2760322234973004") < hlo/h2 < hhi/l2 < Q("0.2760322234973006")
    assert Q("2.45305588836e-50")<lo<hi<Q("2.45305588837e-50")
    assert Q("3.53900e-50")<lo/h2<hi/l2<Q("3.53902e-50")
    assert Q("1.96448e-47") < d0/r1 < e < Q("1.96450e-47")
    print("PASS t=0.05: binary in (0.2760322234973004,0.2760322234973006) bits")
    print("PASS full gain in (2.45305588836,2.45305588837) x 10^-50 nats")
    print("PASS full gain in (3.53900,3.53902) x 10^-50 bits")
    print("PASS test vacuum weight in (1.96448,1.96450) x 10^-47")

if __name__ == "__main__":
    test()
