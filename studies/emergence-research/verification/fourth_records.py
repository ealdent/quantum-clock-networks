"""Reproduce the four-level clocks, observation policy and asymptotic checks.

Uses exact radical algebra for the small finite channels, and separate
floating point tests on physical projections and long schedules.
"""
from itertools import product
from math import pi, sqrt, sin, cos, ceil, log
import numpy as np
import sympy as sy

if not __debug__:
    raise RuntimeError("Use Python without -O")

E = np.eye(2, dtype=complex)
initial = np.diag([1.,0.]).astype(complex)


def exact():
    c, s = sy.symbols("c s", real=True)
    i, t, w = sy.I, sy.sqrt(2)/2, sy.sqrt(3)/2
    h = sy.Rational(1, 2)

    def reduce(x):
        p = x.expand().as_poly(s)
        return sy.factor(sum(a*(1-c*c)**(k//2)*s**(k%2) for (k,),a in p.terms()))

    def M(x, y, z, r):
        a = x+i*c*y
        return sy.Matrix([[1+r*a,-r*s*y],[r*s*y,z+r*a.conjugate()]])/2

    def step(v, x, y, z, weight=0):
        a, b = [M(x,y,z,r) for r in (1,-1)]
        return (a*v*a.H+(-1)**weight*b*v*b.H).applyfunc(reduce)

    def cycle(v, sign):
        # Propagate the sum and signed sum by the actual two relative signs.
        a,b = [step(step(v,h,w,1,q),-h,w,1,q) for q in (0,1)]
        p = step((a-b)/2,t,t,-sign*i)
        n = step((a+b)/2,t,-t,sign*i)
        return step(p+n,t,-t,sign*i)

    pauli = [sy.eye(2),sy.Matrix([[0,1],[1,0]]),sy.Matrix([[0,-i],[i,0]]),sy.diag(1,-1)]

    def bloch(channel):
        cols = [channel(p) for p in pauli]
        m = sy.Matrix([[reduce((q*p).trace()/2) for p in cols] for q in pauli])
        assert m[0,:] == sy.eye(4)[0,:] and m[:,0] == sy.eye(4)[:,0]
        return m[1:,1:]

    def four(e):
        v = M(t,t,-e*i,1)**3*sy.Matrix([1,0])
        return reduce((v.H*v)[0]/2)

    assert reduce(four(1)-four(-1)-sy.sqrt(2)*c*s**2/64) == 0
    for sign in (1,-1):
        a = bloch(lambda v: cycle(v,sign))
        unit = {s:0,c:1}
        if sign == 1:
            assert a.subs(unit) == sy.eye(3)
            assert 8*a.diff(s).subs(unit) == sy.Matrix([[0,0,0],[0,0,3],[0,-3,0]])
        else:
            assert a.subs(unit) == sy.diag(0,0,1)
            assert 8*a.diff(s).subs(unit) == sy.Matrix([[0,0,-4],[0,0,-4],[-4,-7,0]])
        assert reduce(16*a[2,2]-(3*c**4-sign*3*c**3+8*c**2+sign*3*c+5)) == 0
        d = bloch(lambda v: step(v,t,t,-sign*i))
        expected = sy.Matrix([[0,c+sign,s],[-(c+sign),s**2,-s*c],[-s,-s*c,1+c*c]])/2
        assert (d-expected).applyfunc(reduce).is_zero_matrix
        # Continuing simple eigenvalue by substituting the proposed expansion.
        x = sy.symbols("x")
        pol = d.charpoly(x).as_expr()
        assert sy.diff(pol,x).subs(unit).subs(x,1) != 0
        assert reduce(pol.subs(x,1-s*s*(3-sign)/8)).series(c,1,2).removeO() == 0
    print("PASS exact fourth answer gap, feedback channels, derivatives and eigenvalue slopes.")


def check(x,y,eps=1e-10):
    assert np.max(np.abs(np.asarray(x)-np.asarray(y))) < eps,(x,y)


def basis(theta, ell, time, sign):
    g,p,n,z = np.eye(4,dtype=complex)
    a,b = cos(theta/2),sin(theta/2)
    x,y = a*p+b*n,1j*(b*p-a*n)
    V = np.stack([g+sign*x,sign*y+z],axis=1)/sqrt(2)
    return V*np.exp(-1j*np.array([0,1,-1,ell])*time)[:,None]


def op(theta,ell,time):
    V = basis(theta,ell,time,1)
    return V@V.conj().T


def M(theta,t,Z,r):
    A = cos(t)+1j*cos(theta)*sin(t)
    u = r*sin(theta)*sin(t)
    return np.array([[1+r*A,-u],[u,Z+r*A.conjugate()]])/2


def physical():
    rng = np.random.default_rng(17392)
    for theta in (.0,.001,.2,.73,1.1,pi/2):
        for ell in (3,6,11):
            times = rng.normal(size=3)
            for e in (-ell,ell):
                for t in times:
                    p,q = op(theta,e,t),op(theta,e,t+.23)
                    check(p,p.conj().T)
                    check(p@p,p)
                    check(np.trace(q),2)
                    for a,b in product((1,-1),repeat=2):
                        w = basis(theta,e,t+.23,b).conj().T@basis(theta,e,t,a)
                        check(w,M(theta,.23,np.exp(1j*e*.23),a*b))
            moments = []
            for e in (ell,-ell):
                g = np.array([1,0,0,0],complex)
                v = g[:,None]
                p = [op(theta,e,t) for t in times]
                m = []
                for _ in range(5):
                    v = np.hstack([q@v for q in p])
                    m.extend(v[0].real)
                moments.append(m)
            check(*moments)
    print("PASS physical projections, both outcomes and all real words through five over 18 triples.")


def advance(x,theta,t,Z,weight=0):
    return sum((1 if weight==0 else r)*y@x@y.conj().T for r in (-1,1)
               for y in [M(theta,t,Z,r)])


def channel_matrix(f):
    return np.column_stack([f(e.reshape(2,2)).ravel() for e in np.eye(4,dtype=complex)])


def repeat(U,x,n):
    return (np.linalg.matrix_power(U,n)@x.ravel()).reshape(2,2)


def cycle(x,theta,e):
    # Independent branch sum, no use of the symbolic reduction.
    out = 0*initial
    for a,b,c,d in product((1,-1),repeat=4):
        R = E
        for r,t in zip((a,b,c,d),(pi/3,2*pi/3,-a*b*pi/4,-pi/4)):
            R = M(theta,t,np.exp(6j*e*t),r)@R
        out += R@x@R.conj().T
    return out


def probe(x,theta):
    y = M(theta,pi/6,-1,1)
    return np.trace(y@x@y.conj().T).real


def majority(x,theta,m):
    row = [x]
    for _ in range(m):
        y = [np.zeros_like(x) for _ in range(len(row)+1)]
        for j,v in enumerate(row):
            for r in (-1,1):
                q = M(theta,pi/6,-1,r)
                y[j+(r==1)] += q@v@q.conj().T
        row = y
    return sum(np.trace(v).real for v in row[m//2+1:])


def fixed():
    print("theta   cycles  one probe  majority  fixed gap")
    for theta in (.1,.03,.01,.003,.001,.0003):
        k = int(8*pi/(3*theta))
        n = round(4*log(2)/sin(theta)**2)
        results = []
        for e in (1,-1):
            x = repeat(channel_matrix(lambda x:cycle(x,theta,e)),initial,k)
            y = repeat(channel_matrix(lambda x:advance(x,theta,pi/4,-e*1j)),initial,n)
            check(np.trace(x),1,1e-8)
            check(np.trace(y),1,1e-7)
            results.append([probe(x,theta),majority(x,theta,ceil(theta**-.5)),probe(y,theta)])
        gaps = abs(np.subtract(*results))
        print("%6.4f %7d  %8.6f  %8.6f  %8.6f"%(theta,k,*gaps))
    check(gaps,[sqrt(3)/2,1,sqrt(3)/16],.003)


def single():
    for n in [4096,8128,332011,3*10**6]:
        for delta in [1/4096,1e-6,1e-9,1e-13]:
            theta = np.arcsin(sqrt(delta))
            R = ceil(8*pi*max(sqrt(n),n*sqrt(delta)))|1
            t = 2*pi/R
            ps = []
            for e in (1,-1):
                U = M(theta,t,np.exp(2j*e*t),1)
                ps.append(.5*abs(np.linalg.matrix_power(U,n)[1,0])**2)
            assert ps[0]-ps[1] >= min(1,n*delta)/4096,(n,delta,ps)
    print("PASS single-string family in both length regimes.")


def block(x,theta,e,k):
    t = 1/sqrt(k)
    def pair(y,w):
        return advance(advance(y,theta,t,1,w),theta,-t/2,np.exp(1j*e*t))
    a,b = [repeat(channel_matrix(lambda y:pair(y,w)),x,k) for w in [0,1]]
    y = sum(advance((a+q*b)/2,theta,q*pi/4,-1j*q*e) for q in (-1,1))
    return advance(y,theta,-pi/4,1j*e)


def blocks():
    for k in [1,2,3,4,11,100,1024,4096]:
        t = 1/sqrt(k)
        A = sin(t)*np.exp(1j*t)/4*(1-cos(t)**k)/(1-cos(t))
        deriv = block(initial,1e-6,1,k)[1,0]/1e-6
        check(A,deriv,1e-5)
        assert A.real>=sqrt(k)/32
        a = np.array([[.3,.1-.08j],[.1+.08j,.7]])
        check(block(a,0,1,k),a)
        check(block(a,0,-1,k),np.diag([.3,.7]))
    print("PASS arbitrary-block correction, loss of coherence and derivative.")


if __name__ == "__main__":
    exact()
    physical()
    single()
    blocks()
    fixed()

