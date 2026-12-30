"""Checks of the short noisy tests on explicit finite matrices, without simulation noise."""
from itertools import product
from math import pi, cos, sin, sqrt
import numpy as np
from markov_depth import build, op, records, law, table, close, volume

if not __debug__:
    raise RuntimeError("Use Python without -O")


def split(a,b,p,theta):
    # Even levels g, d, h and odd levels a, b, c. R exchanges the two triples.
    A,B=sqrt(p),sqrt(1-p)
    x,y,z=np.eye(3)
    x,z=cos(theta)*x+sin(theta)*z,-sin(theta)*x+cos(theta)*z
    v=-B*x+A*y
    phi=np.arctan2(sin(theta),B*cos(theta))
    V=np.stack([A*x+B*y,cos(phi)*v+sin(phi)*z,sin(phi)*v-cos(phi)*z])
    I=np.zeros_like(V)
    R=np.block([[I,V],[V.T,I]])
    close(R@R,np.eye(6))
    return np.array([0,a+b,b-a,a,b,-a]),R


def axes(e,p,dates):
    phase=np.outer(dates,e)
    return np.hstack([np.cos(phase)*np.sqrt(p),np.sin(phase)*np.sqrt(p)])


def n2(x):
    return np.vdot(x,x).real


def act(m,t,x,sign):
    return (x+sign*op(m,t)@x)/2


def product_mean(m,x,t,u):
    return sum(a*b*n2(act(m,u,act(m,t,x,a),b)) for a,b in product([1,-1],repeat=2))


def interleaved(m,x,t,u,ct):
    out=0.
    for a in [1,-1]:
        y=act(m,t,x,a)
        z=act(m,u,y,1)
        v=act(m,t,z,a)
        b=(1+a*ct)/2
        out+=16*(n2(v)-2*b*n2(z)+b*b*n2(y))
    return out


def short_test(m,e,p,depth,verify=False):
    # Midpoint-rule numerical illustration for Test II. It is NOT a
    # replacement for the continuous law in the theorem.
    d=len(m[0])
    g=np.eye(d)[:,0]
    dates=np.arange(2*len(e))*.58
    R=[op(m,t) for t in dates]
    M=axes(e,p,dates)
    mi=np.linalg.inv(M)
    points=np.arange(32)*2*pi/32
    result=np.zeros(2)
    for j in range(depth-1):
        for prefix in product(dates,repeat=j):
            for x in records(m,prefix).T:
                if j<=depth-3:
                    for s,F in zip(dates,R):
                        for t,G in zip(dates,R):
                            c=np.cos(np.array(e)*(s-t))@p
                            r=n2((F@G+G@F)@x-2*c*x)
                            if verify:
                                close(r,interleaved(m,x,s,t,c))
                            result[0]+=r
                for s in dates:
                    for t in points:
                        cf=axes(e,p,[s+t])[0]@mi
                        r=n2(op(m,s+t)@x-sum(a*(A@x) for a,A in zip(cf,R)))
                        if verify and t==points[3]:
                            h=np.r_[1,-cf]
                            ts=np.r_[s+t,dates]
                            check=sum(a*b*product_mean(m,x,v,w)
                                      for a,v in zip(h,ts) for b,w in zip(h,ts))
                            close(r,check,2.e-9)
                        result[1]+=r/len(points)
    return result


def filters(e):
    # Integer energies. Fourier weights averaged over two periods
    # cancel the linear term in each frequency offset.
    D=set([i*s for i in e for s in [1,-1]])
    D.update([a+b-c for a,b,c in product(D,repeat=3)])
    n=2*max(map(abs,D))+1
    t=2*pi*np.arange(n)/n
    s=np.r_[t,t+2*pi]
    f=np.r_[1+t/(2*pi),-t/(2*pi)]/n
    W=np.exp(-1j*np.outer(s,sorted(D)))
    co=np.exp(1j*np.outer(e,s))*f
    close(co@W,np.equal.outer(e,sorted(D)))
    close((co*s)@W,0)
    return s,co


def signed_stat(m,e,p,verify=False):
    s,h=filters(e)
    g=np.eye(len(m[0]))[:,0]
    R=op(m,0)
    M=np.stack([op(m,t) for t in s])
    C=np.cos(np.outer(s,e))@p
    x=M@g
    Y=x@R.T
    Z=M@(R@g)
    a=(x.conj()@(R@g)).real
    T=.5*(Y.conj()@(Y+Z).T).real
    if verify:
        for i,j in [(2,6),(3,1),(8,11),(14,5),(9,10)]:
            vals=law(m,[s[i],0,s[j]])
            sig=np.array(list(product([1,-1],repeat=3)))
            close(vals@(sig[:,0]*sig[:,2]),T[i,j])
            close(product_mean(m,g,0,s[i]),a[i])
    B=2*(T-np.outer(a,C)-np.outer(C,a)+np.outer(C,C))
    return ((h.conj()@B)*h.conj()).sum(axis=1).real


def weak():
    for a,b in [(1,2),(1,-3),(-1,3),(-2,1)]:
        E=[abs(a),abs(b)]
        p=[.37,.63]
        s,_=filters(E)
        old=None
        for theta in [.08,.04,.02,.01,.005]:
            m=split(a,b,p[0],theta)
            f=signed_stat(m,E,p,theta==.04)
            q=short_test(m,E,p,3,theta==.04)
            g=np.eye(6)[:,0]
            X=op(m,0)@g
            q[0]+=sum(n2(op(m,0)@op(m,t)@g+op(m,t)@X-
                        2*(np.cos(np.array(E)*t)@p)*g) for t in s)
            w=abs(X[3]*X[5])**2
            target=-.5*(1+(b==-3*a))*w
            if old:
                assert 3.90<old[0]/f[0]<4.1,(a,b,f)
                assert 15.5<old[1]/q.sum()<16.5,(a,b,q)
            old=f[0],q.sum()
        close(f[0]/target,1,.0002)
        close(f[1]/target,0,.0002)
        print('signed modes',a,b,' |F1|/weight product %.8f'%(-f[0]/w),
              ' Q/theta^4 %.6g'%(q.sum()/theta**4))


def closing_gap():
    for k in [1,2,3]:
        E=[i*j for i in range(1,k+1) for j in [1,-1]]
        p=np.ones(2*k)/(2*k)
        n=len(E)
        t=np.arange(n)*2*pi/(2*k+1)
        ref=build(E,p,[.7],np.eye(1))
        at=np.r_[t,t[-2]]
        target=table(E,p,at)
        expected=2.**(-n)*abs(volume(E,p,t))**2*(1-cos(.7*(t[-1]-t[-2])))
        close(abs(law(ref,at)-target).sum()/2,expected)
        for eps in [.01,.001,.00001]:
            H=ref[0].copy()
            H[(H==0)&(np.arange(len(H))>0)]=eps
            rival=(H,ref[1])
            assert np.count_nonzero(H==0)==1
            before=abs(law(rival,t)-table(E,p,t)).sum()/2
            after=abs(law(rival,at)-target).sum()/2
            assert before<=2*sum(t)*eps and abs(after-expected)<=2*sum(at)*eps
        assert after>0.99*expected
        print('k',k,' gap lift 1e-5  TV through last two depths %.8g  %.8g'%(before,after))


def basics():
    for e,p,d in [([1],[1],2),([1],[1],3),([1,3],[.37,.63],3)]:
        m=build(e,p,[sum(e)],np.eye(1))
        close(short_test(m,e,p,d,True),0.)
        if len(e)==2:
            close(signed_stat(m,e,p,True),0.)
    m=build([1],[1],[1.07],np.eye(1))
    assert min(short_test(m,[1],[1],3,True))>0
    print('PASS outcome identities and zero ideal scores.')


if __name__=='__main__':
    basics()
    weak()
    closing_gap()

