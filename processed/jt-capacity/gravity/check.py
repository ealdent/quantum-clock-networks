"""Rational enclosure of two actual phase integrals, plus algebra checks."""
from fractions import Fraction as Q
from math import isqrt

D, B, eps = Q(144, 1000), Q(88, 1000), Q(1, 10**6)
h, marker = Q(1342913047, 10**12), Q(511037034, 10**12)
assert 0 < h < D/8 and 0 < marker < 2*h
assert 3*D / (512 * eps) > 2*Q(22,7)
scale = 10**19

def bound(j,u,upper):
    # p/u^2 = 2 atanh(y)/u^2, y = j²u²/(D+sqrt(K)).
    # For 0<y<1, 1 <= atanh(y)/y <= 1/(1-y²).
    K = D*D-4*(1-B*u*u)*j*j + j**4*u**4
    q = isqrt((K.numerator*scale**2)//K.denominator)
    root = Q(q if upper else q+1, scale)
    t = j*j/(D+root)
    y = u*u*t
    assert 0 < y < 1
    return 2*t/(1-y*y) if upper else 2*t

def low(u):
    x = max(0,1/(2*u)-1)
    return h*(1+x*x*(3-2*x))/2

def phase(a,n=8192):
    # p/u² integrates W^(-1/2) from 0 to j, so decreases in u.
    # The low action is nonincreasing in u. Enclose each term separately.
    step = Q(3,4*n)
    lower = upper = 0
    for i in range(n):
        u = Q(1,4)+i*step
        v = u+step
        p = bound(h+a,v,False)-bound(low(u)+a,u,True)
        q = bound(h+a,u,True)-bound(low(v)+a,v,False)
        assert p <= q
        lower += int(p*scale//1)
        upper += int(q*scale//1)+1
    return lower*step/(eps*scale),upper*step/(eps*scale)

# Independent enclosure of pi by alternating Machin series.
def atan(x):
    z = sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(12))
    return z,z+x**25/25
s,t = atan(Q(1,5))
u,v = atan(Q(1,239))
pimin,pimax = 16*s-4*v,16*t-4*u
for a,n in [(0,2),(marker,3)]:
    l,r = phase(a)
    print('phase enclosure in millionths:', l*10**6//1, r*10**6//1+1)
    assert l > n*pimax-Q(1,500) and r < n*pimin+Q(1,500)
e = Q(1,500)
assert Q(1,2)+Q(3,20)*(1-e*e/2) > Q(649999,10**6)
assert Q(1,2)+(Q(3,5)*(1-e*e/2)-e)/4 > Q(64949,100000)

# Mixed second differences and optimal local subtraction.
def f(x):
    return x*x + x**4
for n in range(1,13):
    for m in range(1,13):
        F = lambda i,j: f(Q(i+2,23)+Q(j,17))
        c = F(n,m)-F(0,m)-F(n,0)+F(0,0)
        corners = sum(F(i,j) for i in (0,n) for j in (0,m))
        vals = [abs(4*F(i,j)-2*(F(i,0)+F(i,m)+F(0,j)+F(n,j))+corners)
                for i in range(n+1) for j in range(m+1)]
        assert max(vals) == c
assert 1 + D//(2048*eps) == 71
assert (1-Q(1,50))*(1-Q(1,16)) == Q(147,160)
print('PASS: fixed-parameter recorder, 144 local subtractions, label constants')

# Spectral layers and a real two-plane realization, even and odd dimensions.
for n in range(1,65):
    p = [Q(2*(n-i),n*(n+1)) for i in range(n)] + [Q(0)]
    assert sum(p) == 1
    g = sum(p[i]-p[n-1-i] for i in range(n//2))
    assert g == sum((p[i]-p[i+1])*min(i+1,n-i-1) for i in range(n))
    for k in range(9):
        # Rotate the old eigenaxes by plus/minus alpha; sin(2 alpha) = s.
        t = Q(k,20)
        c, v = (1-t*t)/(1+t*t), 2*t/(1+t*t)
        s = 2*c*v
        assert c*c+v*v == 1
        # Difference of the two conjugated matrices is off-diagonal.
        # Measure along (1,1)/sqrt 2 separately in each plane.
        def prob(i,y):
            return (p[i]*(c+y)**2+p[n-1-i]*(c-y)**2)/2
        assert sum(prob(i,v)-prob(i,-v) for i in range(n//2)) == g*s
print('PASS: 576 exact spectral saturation tests, including odd dimensions')

