"""Rational tests of geometric probes, spectral sectors and selective blindness."""
from fractions import Fraction as Q
from itertools import product

def geometry():
    # Discrete constraint. Exact summation by parts, including arbitrary homogeneous data.
    count=0
    for n in range(12,34):
        h=[Q(max(0,min(i-1, n-1-i, 3))) for i in range(n+1)]
        def diff(v,i):
            return v[i+1]-2*v[i]+v[i-1]
        for a,b,t in product(range(-2,3),repeat=3):
            P=[Q(a),Q(b)]
            T=[Q(i%3-1,3)+Q(t*t if 5<=i<=n-5 else 0) for i in range(n+1)]
            for i in range(1,n):
                P.append(2*P[i]-P[i-1]-T[i])
            assert all(diff(h,i)==0 for i in range(5,n-4))
            assert -sum(P[i]*diff(h,i) for i in range(1,n))==sum(T[i]*h[i] for i in range(1,n))
            count+=1
    print(count,"discrete dilaton constraints with separated source and sampling bands.")

def code():
    labels=list(product((0,1),repeat=2))
    count=0
    for c,b in product((Q(i,10) for i in range(-9,10)),repeat=2):
        def rho(i,j):
            z=(-1)**sum(i)
            return (1+c*z)*(int(i==j)+b*int(i==(1-j[0],1-j[1])))/4
        flip=lambda i:(1-i[0],i[1])
        E=lambda i:(sum(i)-1)**2
        D=lambda i,j:(rho(i,j)+rho(flip(i),flip(j)))/2
        assert sum(rho(i,i) for i in labels)==1
        assert sum(E(i)*rho(i,i) for i in labels)==(1+c)/2
        assert sum(E(i)*D(i,i) for i in labels)==Q(1,2)
        for R in [rho,D]:
            assert sum(R(i,(1-i[0],1-i[1])) for i in labels)==b
            for j,k in labels:
                assert sum(R((a,j),(a,k)) for a in [0,1])==Q(int(j==k),2)
                assert sum(R((j,a),(k,a)) for a in [0,1])==Q(int(j==k),2)
        for s,t in product((-1,1),repeat=2):
            pair=[i for i in labels if (-1)**sum(i)==s]
            v={pair[0]:1,pair[1]:t}
            lam=(1+s*c)*(1+t*b)/4
            assert lam>0
            assert all(sum(rho(i,j)*v[j] for j in pair)==lam*v.get(i,0) for i in labels)
        count+=1
    print(count,"full-rank parity mixtures, both local marginals, spectrum and two geometric scores.")

def test_bound():
    count=0
    for x,y,j,k,a in product(range(-2,3),range(-2,3),range(-3,4),range(-2,3),range(1,10)):
        q=Q(a*a,2)
        p0=int(x>q)
        p1=int(y+a*k+a*a>q)
        score=Q(1,2)+Q(p1-p0,4)
        assert score>=Q(3,4)-Q(x*x+2*y*y+2*a*a*k*k,a**4)
        assert (j+a*k)**2+(j-a*k)**2==2*j*j+2*a*a*k*k
        count+=1
    print(count,"spectral threshold reductions and symmetric current shifts.")

if __name__=="__main__":
    geometry()
    code()
    test_bound()
