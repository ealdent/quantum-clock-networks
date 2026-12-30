"""Exact-depth first-last tests. Physical dephasing channels vs one boundary path."""
from math import pi,sqrt,sin,cos
from itertools import product
import numpy as np
from harmonics import physical, check

if not __debug__:
    raise RuntimeError("Use Python without -O")


def at(device,t):
    H,R=device
    return R*np.exp(-1j*t*(H[:,None]-H[None,:]))


def score(model,ts):
    Y=at(model,ts[-1])
    for t in ts[-2:0:-1]:
        A=at(model,t)
        Y=(Y+A@Y@A)/2
    return (at(model,ts[0])@Y)[0,0].real


def full(model,ts):
    Y=np.eye(len(model[0]),1)
    for t in ts:
        u=at(model,t)@Y
        Y=np.stack([Y+u,Y-u],axis=2).reshape(len(Y),-1)/2
    signs=np.array(list(product([1,-1],repeat=len(ts))))
    return (abs(Y)**2).sum(axis=0)@(signs[:,0]*signs[:,-1])


def settings(q,t):
    return np.r_[np.cumsum(q[::-1])[::-1],0.,t]


def link(n,l,t):
    return np.sqrt(1-np.asarray(l)**2)*np.sin(np.asarray(n)*t)


def sign_coefficient(n,l,q):
    # Evaluated in a completion fixed solely by the known prefix.
    j=len(n)
    m=physical(n,np.r_[l,1])
    t=pi/n[-1]
    dates=settings(q,t)
    w=np.eye(len(m[0]))[:,0]
    for s in dates[1:]:
        w=at(m,s)@w
    u=l[-1]
    Y=-1j*(sqrt((1-u)/2)*w[2*j-3]-sqrt((1+u)/2)*w[2*j-2])
    b=np.prod(-link(n[:-1],l,q[:-1]))
    return -b*sin(n[-1]*q[-1])*Y.imag,Y.imag


def witness(n,l,q):
    j=len(n)
    t=pi/n[-1]
    if j==2:
        y=2*l[0]*sqrt(1-l[0]**2)*sin(q[1])*sin(t)
    else:
        q[2]=pi/n[1]
        qq=np.r_[q,-t]
        y=2*l[0]*sqrt(1-l[0]**2)*sin(q[1])*sin(qq[3])
        y*=np.prod(-link(n[1:j-2],l[1:j-2],qq[4:]))
        y*=-link(n[-2],l[-1],t)
    check(sign_coefficient(n,l,q)[1],y,3.e-13)


def sweep():
    rng=np.random.default_rng(361181)
    points=[k*pi/sqrt(d) for d in [17,19] for k in [1,2,3]]
    tested=0
    for j in range(2,9):
        for _ in range(18):
            n=np.r_[1,1+np.cumsum(rng.integers(1,4,j-1))]
            l=rng.uniform(-.63,.63,j-1)
            l[0]=rng.uniform(.23,.77)
            if j>=3 and tested%3==0:
                l[1:]=0.
            value=rng.uniform(-.89,.89)
            z=np.r_[l,value]
            extra=rng.uniform(-16,16,5)
            p=rng.dirichlet(np.ones(5))
            rival=physical(n,z,extra,p,rng)
            q=rng.uniform(-pi,pi,j)
            witness(n,l,q)
            # Choose q from known data without consulting the rival.
            best=0.
            for _ in range(10):
                cand=rng.uniform(-pi,pi,j)
                gain=sign_coefficient(n,l,cand)[0]
                if abs(gain)>best:
                    best,g,q=abs(gain),gain,cand
            ts=settings(q,pi/n[-1])
            plus=physical(n,np.r_[l,1])
            minus=physical(n,np.r_[l,-1])
            expected=(score(plus,ts)+score(minus,ts))/2
            check(2**j*(score(plus,ts)-score(minus,ts)),2*g,1.e-11)
            check(2**j*(score(rival,ts)-expected),value*g,1.e-11)
            if best>1.e-5:
                check((score(rival,ts)-expected)*2**j/g,value,1.e-7)
            baseline=physical(np.r_[n,n[-1]+1],np.r_[z,-1])
            a=np.prod(-link(n[:-1],l,q[1:]))
            b=np.prod(-link(n[:-1],l,q[:-1]))
            for t in points:
                c=-a*b*link(n[-1],value,q[-1])*link(n[-1],value,t)
                tset=settings(q,t)
                delta=2**j*(score(rival,tset)-score(baseline,tset))
                check(delta,c*(p@np.cos(extra*t)-cos((n[-1]+1)*t)),1.e-11)
                v=2*(score(rival,[0,t,0])-cos(t)**2)/sin(t)**2
                check(v,(1-l[0]**2)*(1-cos(n[1]*t)),5.e-12)
            tested+=1
    print('PASS sign, next spectrum and triple on',tested,'open completions.')


def twins():
    m1=physical([1,2,3,4],[1/3,0,-1/3,1])
    m2=physical([1,2,3,4,1],[1/3,0,-1/3,-1/3,1])
    dates=np.array([13,9,7,3,0,2])*pi/8
    s1,s2=[score(m,dates) for m in [m1,m2]]
    for m in [m1,m2]:
        check(score(m,dates),full(m,dates),1.e-14)
    check((s1-s2)/2,-8*sin(3*pi/8)/729,1.e-14)
    print('PASS eight vs ten levels. Agreement probabilities %.12f, %.12f.'%
          ((1+s1)/2,(1+s2)/2))


if __name__=='__main__':
    twins()
    sweep()

