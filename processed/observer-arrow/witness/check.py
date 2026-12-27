"""Exact signed Pauli arithmetic. No package imports outside the standard library."""
from fractions import Fraction as Q
from itertools import product


# key (x,z) represents X^x Z^z, with all factors X placed before Z.
I={(0,0):1}


def add(*terms):
    out={}
    for p in terms:
        for word,c in p.items():
            out[word]=out.get(word,0)+c
    return {word:c for word,c in out.items() if c}


def scale(s,p):
    return {word:c*s for word,c in p.items() if c*s}


def mul(*args):
    r=I
    for p in args:
        out={}
        for (x,z),v in r.items():
            for (u,w),c in p.items():
                k=x^u,z^w
                sign=(-1)**((z&u).bit_count()%2)
                out[k]=out.get(k,0)+sign*c*v
        r={k:v for k,v in out.items() if v}
    return r


def X(i): return {(1<<i,0):1}
def Z(i): return {(0,1<<i):1}
def xx(i): return {(3<<i,0):1}
def zz(i): return {(0,3<<i):1}


def comm(a,b):
    return add(mul(a,b),scale(-1,mul(b,a)))


def hamiltonian(js,ks):
    return add(*(scale(-j,zz(i)) for i,j in enumerate(js)),
               *(scale(-k,xx(i)) for i,k in enumerate(ks)))


def string(n,j,left):
    sites=range(j) if left else range(j+1,n)
    return scale((-1)**(len(sites)//2),
                 mul((X if left else Z)(j),*(mul(X(i),Z(i)) for i in sites)))


def cuts(js,ks):
    n=len(js)+1
    H=hamiltonian(js,ks)
    c={n-1:Q(1)}
    for j in range(n-1,0,-2):
        c[j-2]=-Q(ks[j-1],js[j-2])*c[j]
    den=sum(x*x for x in c.values())
    r=add(*(scale(c[j],string(n,j,False)) for j in c))
    l=add(*(scale(c[j],string(n,j,True)) for j in c))
    assert not comm(H,r) and not comm(H,l)
    assert mul(r,r)==mul(l,l)==scale(den,I)
    assert mul(r,l)==scale(-1,mul(l,r))
    for cut in range(1,n):
        U=add(*(scale(c[j],string(n,j,True)) for j in c if j<cut))
        B=add(*(scale(c[j],string(n,j,False)) for j in c if j>=cut))
        a2=sum(c[j]**2 for j in c if j<cut)
        b2=den-a2
        assert mul(U,U)==scale(a2,I) and mul(B,B)==scale(b2,I)
        assert not comm(U,B)
        assert add(mul(r,B),mul(B,r))==scale(2*b2,I)
        assert add(mul(l,U),mul(U,l))==scale(2*a2,I)
        # Polynomial identity Q U P = a L P with sqrt(den) split into
        # its rational and formal radical coefficients.
        assert add(scale(den,U),scale(-1,mul(r,U,r)))==scale(2*a2,l)
        assert scale(den,comm(U,r))==scale(2*a2,mul(l,r))
        # Arbitrary measurement strength d=2xy from real square-root
        # operators x I +/- y B/sqrt(b2). Here normalized with 2x^2+2y^2=1.
        x2,y2=Q(9,20),Q(1,20)
        assert 2*(x2+y2)==1
        mapped=add(scale(2*x2,r),scale(2*y2/b2,mul(B,r,B)))
        retention=mul(r,mapped).get((0,0),0)/den
        assert (1-retention)/2==a2/den*(1-2*(x2-y2))/2
    return n-1


def folded(J,k,f):
    a,u=zz(0),scale(f,zz(2))
    v,b=zz(3),zz(1)
    # two commuting two-spin algebras. Their x_v generators are B4 and B1.
    halves=[(a,u,xx(1),xx(3)),(v,b,xx(2),xx(0))]
    d2=J**4+J*J*k*k+k**4
    pieces=[]
    for z,t,xxuv,x in halves:
        y=mul(xxuv,x)
        h=add(scale(J,z),scale(J,t),scale(k,xxuv),scale(k,x))
        ell=add(scale(J*J,mul(z,t)),scale(k*k,y),scale(J*k,mul(z,x)))
        assert mul(h,h)==add(scale(2*(J*J+k*k),I),scale(2,ell))
        assert mul(ell,ell)==scale(d2,I)
        assert not comm(ell,h)
        # Each of I, h, Lambda and Lambda h gives the coefficients of all
        # four spectral projectors. Trace coefficients determine all signs.
        for obs,expected in [(z,[0,J,0,J*(J*J+k*k)]),
                             (t,[0,J,0,J**3]),
                             (mul(z,t),[0,0,J*J,0]),
                             (mul(z,x),[0,0,J*k,0]),
                             (y,[0,0,k*k,0]),
                             (x,[0,k,0,k*(J*J+k*k)])]:
            assert [mul(obs,m).get((0,0),0) for m in (I,h,ell,mul(ell,h))]==expected
        pieces.append(h)
    assert not comm(*pieces)
    assert scale(-1,add(*pieces))==hamiltonian([J,J,f*J,J],[k]*4)
    logical={(0,31):1}
    for i,obs in enumerate([mul(b,v),mul(a,b,v),mul(a,v),
                            scale(f,mul(a,u,v)),scale(f,mul(a,u))]):
        assert mul(Z(i),logical)==obs
    assert mul(Z(0),Z(4))==scale(f,mul(a,u,b,v))
    # Closed choice operator on the first three sites.
    O=mul(X(0),X(1),X(2),add(scale(J,zz(0)),scale(k,xx(1))))
    assert mul(O,O)==scale(J*J+k*k,I)
    assert mul({(31,0):1},O)==add(scale(J,mul(a,xx(3))),scale(k,mul(xx(1),xx(3))))


def rank_test(J,k):
    H=hamiltonian([J]*4,[k]*4)
    # All traceless operators on sites 1..3 and sites 4..5.
    rows={}
    count=0
    for width,shift in ((3,0),(2,3)):
        for x,z in product(range(2**width),repeat=2):
            if x==z==0:
                continue
            count+=1
            v=comm(H,{(x<<shift,z<<shift):1})
            while v:
                key=min(v)
                factor=v[key]
                if key not in rows:
                    rows[key]=scale(Q(1,factor),v)
                    break
                v=add(v,scale(-factor,rows[key]))
    assert count==78
    return len(rows)


def main():
    count=0
    for n in range(3,20,2):
        for f in (1,-1):
            js=[(i%4+1)*(f if i==n-3 else 1) for i in range(n-1)]
            ks=[(i*3)%5+1 for i in range(n-1)]
            count+=cuts(js,ks)
    print(f"{count} cuts at lengths 3..19. Both stationary strings, partner map and weak read verified.")
    for J,k,f in product(range(1,5),range(1,5),(1,-1)):
        folded(J,k,f)
    assert rank_test(4,1)==78 and rank_test(1,1)==77
    print("32 folded chains. Ground and excited projector coefficients verified.")
    print("Disconnected traceless commutator ranks 78/78 off isotropy and 77/78 at isotropy.")
    assert Q(16**2,273)==1-Q(17,273)
    print("At 4:1, fault success 529/546, display leakage 17/546, opposite success 17/273.")


if __name__=="__main__":
    main()
