"""Small exact checks. The Fourier grid is a diagnostic, not a time axis."""
from fractions import Fraction as R
from itertools import product
from random import Random

G = range(4)
labels = range(2)
root = [(1,0), (0,1), (-1,0), (0,-1)]
def mul(z,w):
    return (z[0]*w[0]-z[1]*w[1], z[0]*w[1]+z[1]*w[0])
def bar(z):
    return (z[0], -z[1])
def total(it):
    p,q = zip(*it)
    return (sum(p),sum(q))
def i(k):
    return root[k%4]
def kernel(vectors):
    return {(s,j,t,k): total(mul(v[s,j],bar(v[t,k])) for v in vectors)
            for s,j,t,k in product(G,labels,G,labels)}
def gain(rho, boost):
    # Undo the known matter-frame phase. The discrete gain eigenvectors
    # are i^(-g*s), so the bra in the transform has the opposite sign.
    out=[]
    for g in G:
        re,im=total(mul(rho[s,j,t,j],i((g-boost[j])*(s-t)))
                    for s,t,j in product(G,G,labels))
        assert im==0 and re>=0
        out.append(re)
    return [R(x,sum(out)) for x in out]
def fourier():
    rng=Random(3905)
    count=0
    for _ in range(9):
        boost=[rng.randrange(4),rng.randrange(4)]
        vs=[{(s,j):(rng.randrange(-4,5),rng.randrange(-4,5))
             for s,j in product(G,labels)} for _ in range(3)]
        rho=kernel(vs)
        mu=gain(rho,boost)
        for w in product(range(5),repeat=4):
            if sum(w)!=4:
                continue
            # A normal dephasing multiplier built from the kick law w/4.
            D=[total(mul((w[q],0),i(-q*r)) for q in G) for r in G]
            pin={(s,j,t,k):mul(a,D[(s-t)%4]) for (s,j,t,k),a in rho.items()}
            assert all(pin[s,j,s,k]==mul((4,0),rho[s,j,s,k])
                       for s,j,k in product(G,labels,labels))
            new=gain(pin,boost)
            assert new==[sum(R(w[q],4)*mu[(g-q)%4] for q in G) for g in G]
            if w==(0,2,0,2):
                assert D[1]==(0,0) and D[2]==(-4,0)
            count+=1
    print(count,"exact cyclic dephasings. Matter-frame blocks and gain convolution verified.")

def shift():
    # Integer square-root densities on a compact support. The comparison
    # translates on the whole line, with zero extension, not cyclically.
    rng=Random(211)
    count=0
    for _ in range(60):
        f={(x,j):rng.randrange(1,10) for x,j in product(range(-4,5),labels)}
        m={j:R(rng.randrange(-6,7),3) for j in labels}
        n=sum(y*y for y in f.values())
        avg=sum((x-m[j])*y*y for (x,j),y in f.items())/n
        e=sum((x-m[j]-avg)**2*y*y for (x,j),y in f.items())/n
        for a in (1,2,3,5,8,10):
            b=R(sum(y*f.get((x+a,j),0) for (x,j),y in f.items()),n)
            assert b*b*(4*e+a*a)<=4*e
            count+=1
    print(count,"nonperiodic record comparisons passed the finite-shift inequality.")

def instrument():
    # A unit vector of real amplitudes m at an interior point, with
    # independent phase velocities in the derivative.
    count=0
    for r,spin,a,b in product(range(1,10),range(-2,3),range(-3,4),range(-3,4)):
        t=R(r,10)
        x,y=(1-t*t)/(1+t*t),2*t/(1+t*t)
        m=(x,y)
        dm=((-spin*y,a*x),(spin*x,b*y))
        beta=a*x*x + b*y*y
        metric=sum(u*u+v*v for u,v in dm)-beta*beta
        assert metric == spin*spin + x*x*y*y*(a-b)**2
        # Scalar components of F and H from the derivative-norm argument.
        f=(R(3,5), R(4,5))
        h=(R(2,3),R(7,9))
        def norm2(z):
            return z[0]**2+z[1]**2
        actual=sum(norm2(total([mul((p,0),h),mul(v,f)])) for p,v in zip(m,dm))
        predicted=norm2(total([h,mul((0,beta),f)]))+metric*norm2(f)
        assert actual==predicted
        count+=1
    print(count,"complex response derivative identities checked.")


if __name__=="__main__":
    fourier()
    shift()
    instrument()
