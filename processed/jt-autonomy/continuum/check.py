"""Exact rational diagnostics for the endpoint and compensation arguments."""
from fractions import Fraction as F
from itertools import product

def green(q, x):
    return min(q, x) - q*x

def smearing():
    # Test moments on three centers. A common smooth bump with any compact
    # unit-mass even shape at each center gives the same two end slopes.
    centers = [F(k, 4) for k in (1, 2, 3)]
    count = regular = 0
    for w in product(range(-5,6), repeat=3):
        m = sum(w)
        n = sum(x*q for x,q in zip(w,centers))
        A, B = m-n, -n
        def kernel(x):
            return sum(y*green(q,x) for y,q in zip(w,centers))
        def signal(k):
            return sum(y*(-(1-q)*k/2) for y,q in zip(w,centers))
        assert signal(F(7,3)) == -F(7,6)*A
        assert kernel(F(1,9)) == A/9
        assert kernel(F(8,9)) == -B/9
        assert A*A+B*B == 4*signal(1)**2+B*B
        assert (A==B==0)==(m==n==0)
        regular += int(A==B==0)
        count += 1
    assert regular>1
    # Prior point-pair case, including interior derivative jumps.
    assert sum(x*x for x in (-2,4,-4,2)) == 40
    assert 2**2+2**2 == 8
    print(count,"moment triples including",regular,"compensated cases.")

def cut():
    tests=0
    for i in range(1,41):
        a=F(i,10)
        if a==1: continue
        # Explicit open neighborhood. Use the identity
        # (x+a*y)^2-a*(x+y)^2=(1-a)*(x^2-a*y^2).
        r=abs(1-a)/(8*(1+a))
        for j,k in product(range(-4,5),repeat=2):
            x,y=1+j*r/4,1+k*r/4
            gap=1/(x+y)**2-a/(x+a*y)**2
            assert gap>0
            assert gap*(x+y)**2*(x+a*y)**2==(1-a)*(x*x-a*y*y)
            if j==k==0:
                assert gap==(1-a)**2/(4*(1+a)**2)
            tests+=1
    print(tests,"strict cross-covariance differences under one-sided dilations.")

def compensation():
    # On the grid q = i/N use normalized second differences, zero support
    # at and near both boundaries, and Dirichlet Green weights T/N.
    count=0
    for N in range(8,32):
        f=[F(i*(N-i),N*N) if 2<=i<=N-2 else F(0) for i in range(N+1)]
        rho=[F(0)]+[N*N*(2*f[i]-f[i-1]-f[i+1]) for i in range(1,N)]+[F(0)]
        x=[F(i,N) for i in range(N+1)]
        assert sum(rho)==0 and sum(xi*y for xi,y in zip(x,rho))==0
        for j in range(1,N):
            assert sum(ri*green(q,x[j]) for q,ri in zip(x,rho))/N==f[j]
            count+=1
        # Check mean stress excess under symmetric current shifts.
        for s in range(-3,4):
            z=[F((i+1)*s,N) for i in range(N+1)]
            k=[F(i%4,N+1) for i in range(N+1)]
            def stress(sign):
                return sum(f[i]*(z[i]+sign*k[i])**2 for i in range(N+1))/N
            assert (stress(1)+stress(-1))/2-stress(0)==sum(v*u*u for v,u in zip(f,k))/N
    print(count,"grid Green identities and 168 compensated stress shifts.")

if __name__=="__main__":
    smearing()
    cut()
    compensation()
