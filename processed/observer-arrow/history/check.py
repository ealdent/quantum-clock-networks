"""Exact checks. Bit 1 means a negative sign. Requires only Python 3.10+."""
from fractions import Fraction as F
from itertools import permutations, product
from math import factorial


def bit(k, i):
    return k >> i & 1


def sign(k):
    return 1-2*(k & 1)


def bell():
    # Physical computational amplitudes of one unnormalized Bell cell.
    for k,h in product(range(2),repeat=2):
        def state(k,h,s,m):
            return sign(k*s)*int(s^m==h)
        for s,m in product(range(2),repeat=2):
            v=state(k,h,s,m)
            assert state(k,h,1-s,1-m)==sign(k)*v
            assert sign(s+m)*v==sign(h)*v
            assert sign(s)*v==state(1-k,h,s,m)
            assert sign(m)*v==sign(h)*state(1-k,h,s,m)


def inversion(path):
    return sum(1<<i for i in range(len(path)-1) if path.index(i+1)<path.index(i))


def quadratic(edges,x):
    return (edges & x & (x>>1)).bit_count() & 1


def mask(edges,z):
    return (edges & z)<<1 ^ (edges & (z>>1))


def walsh(n,edges,h):
    return sum(sign(quadratic(edges,x)+(x & h).bit_count()) for x in range(1<<n))


def projected(order,k,h,a,b):
    # Direct projective branches on the X-parity coordinates. h are
    # the ZZ bits. k includes two guard cells never acted on.
    n=len(order)
    vecs=[[1]+[0]*((1<<n)-1)]
    for i in order:
        out=[]
        for v in vecs:
            op=[0]*len(v)
            for x,value in enumerate(v):
                physical=(x<<1)^k
                control=(a*bit(physical,i+2))^(b*bit(physical,i))
                op[x^(1<<i)]=sign(control)*value
            for t in (1,-1):
                out.append([p+t*q for p,q in zip(v,op)])
        vecs=out
    size=1<<n
    for i,v in enumerate(vecs):
        assert sum(x*x for x in v)==size
        assert not any(sum(p*q for p,q in zip(v,u)) for u in vecs[:i])
    # Apply the joint record projector. It is rank one on this block.
    values=set()
    for i,v in enumerate(vecs):
        outcome=sum(bit(i,n-1-t)<<j for t,j in enumerate(order))
        overlap=sum(p*sign(((outcome^h)&x).bit_count()) for x,p in enumerate(v))
        values.add(overlap)
    assert len(values)==1
    return values.pop()


def compare():
    count=0
    for n in range(2,5):
        all_edges=(1<<(n-1))-1
        for order in permutations(range(n)):
            d=inversion(order)
            for a,b in product(range(2),repeat=2):
                for k in range(1<<(n+2)):
                    h=(7*k+3) % (1<<n)
                    edges=(a*d)^(b*(all_edges^d))
                    lin=h ^ ((a*(k>>2)^b*k)&((1<<n)-1))
                    actual=projected(order,k,h,a,b)
                    expected=walsh(n,edges,lin)
                    assert actual==expected
                    count+=1
    print(count,"full branch calculations, all outcome vectors orthogonal with uniform norms.")


def survival(n,edges,r):
    return sum((r**z.bit_count() for z in range(1<<n) if mask(edges,z)==0),F(0))/(1<<n)


def scores():
    # k parity and h agreement have polarization 4/5 each.
    r=F(16,25)
    x,z=F(15,34),F(3,5)
    f,g=(1-x)*(1+z)/4,(1+x)*(1-z)/4
    assert f-g==(z-x)/2
    assert (f-g)*((1+r)**2-1)/4==F(1782,53125)
    cnt=0
    for n in range(2,10):
        all_edges=(1<<(n-1))-1
        weights=[survival(n,m,r) for m in range(1<<(n-1))]
        assert weights[0]==((1+r)/2)**n
        for m,w in enumerate(weights):
            if m==0:
                continue
            rev=weights[all_edges^m]
            assert w+rev<=weights[0]+weights[-1]
            assert f*(weights[0]-w)+g*(weights[-1]-rev)>=(f-g)*r/(1<<n)
            assert w*(1+r)**2 <= weights[0]
            assert survival(n,m,F(1))<=F(1,4)
            for u in range(1<<n):
                if mask(m,u)==0:
                    assert quadratic(m,u)==0
            if n<=6:
                # Direct averaging over independent binary errors.
                u=F(0)
                for h in range(1<<n):
                    j=h.bit_count()
                    u+=((1-r)/2)**j*((1+r)/2)**(n-j)*F(walsh(n,m,h)**2,4**n)
                assert u==w
            cnt+=1
        if n<=7:
            hist=[inversion(o) for o in permutations(range(n))]
            assert len(hist)==factorial(n)
            assert set(hist)==set(range(1<<(n-1)))
            assert hist.count(0)==hist.count(all_edges)==1
    print(cnt, "nonempty path reversals on 2..9 events, all permutations through seven.")
    print("Thermal pair advantage",F(1782,53125), "with x=15/34, z=3/5, r=16/25.")


def reader():
    # H/(log 2) = -XX - ZZ - sqrt(3) ZL on C,B and a polarity label.
    # Polynomial arithmetic in sqrt(3). Verify block factorization,
    # the two clock correlations and the display contrast from physical entries.
    def mul(x,y):
        return (x[0]*y[0]+3*x[1]*y[1],x[0]*y[1]+x[1]*y[0])
    def add(x,y):
        return (x[0]+y[0],x[1]+y[1])
    def mm(a,b):
        return [[tuple(map(sum,zip(*(mul(a[i][k],b[k][j]) for k in range(8)))))
                 for j in range(8)] for i in range(8)]
    def unit(f):
        return [[f(i,j) for j in range(8)] for i in range(8)]
    def tr(a):
        return tuple(map(sum,zip(*(a[i][i] for i in range(8)))))
    def diag(bits):
        return unit(lambda i,j: (int(i==j)*sign((i&bits).bit_count()),0))
    X=unit(lambda i,j: (int((i^j)==6),0))
    Z,L=diag(6),diag(5)
    V=unit(lambda i,j:(X[i][j][0],L[i][j][0]))
    assert mm(Z,V)==mm(V,Z)
    assert mm(V,V)==unit(lambda i,j:(4*int(i==j),0))
    def factor(a,w):
        return unit(lambda i,j:add((int(i==j),0),mul((w,0),a[i][j])))
    rho=mm(factor(Z,F(3,5)),factor(V,F(15,34)))
    assert tr(rho)==(8,0)
    assert tr(mm(X,rho))==(8*F(15,34),0)
    assert tr(mm(Z,rho))==(8*F(3,5),0)
    assert tr(mm(L,rho))==(0,8*F(15,34))
    for i in (4,2,1):
        assert tr(mm(diag(i),rho))==(0,0)
    print("Eight-dimensional stationary reader: physical Pauli products, square, traces and biases.")


if __name__=='__main__':
    bell()
    reader()
    compare()
    scores()
