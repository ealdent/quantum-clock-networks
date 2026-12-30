"""Finite design, weighted amplitudes, and sharp distinctions for the return test.

The program computes probabilities from the branch vector and its overlap
with the preparation, independently of the formulas for the reduced rows.
Fixed seeds only. The rank calculations below are floating-point diagnostics.
"""
from itertools import product
from math import sqrt, pi
from fractions import Fraction as Q
import numpy as np
from scipy.linalg import qr

if not __debug__:
    raise RuntimeError("Use Python without -O")


def close(x,y,tol=5e-10):
    err=np.max(abs(np.asarray(x)-np.asarray(y)))
    assert err < tol, (err,x,y)


def realvec(x):
    return np.stack((x.real,x.imag),axis=-1).ravel()


def choose_basis(rows,reference=None,rtol=1e-9):
    A=np.asarray(rows).copy()
    if reference is not None:
        A -= (A @ reference.T) @ reference
    U,R,idx=qr(A.T,mode="economic",pivoting=True)
    n=np.count_nonzero(abs(R.diagonal())>rtol)
    return idx[:n],U[:,:n].T


class Device:
    def __init__(self,E,P):
        self.E=np.asarray(E)
        self.P=np.asarray(P)
        close(self.P.conj().T,self.P)
        close(self.P@self.P,self.P)
        self.g=np.eye(len(E),dtype=complex)[0]

    def op(self,t):
        return self.P*np.exp(-1j*(self.E[:,None]-self.E[None,:])*t)

    def w(self,x,no=False):
        y=self.g
        for j,t in enumerate(x):
            v=self.op(t)@y
            y=y-v if no and j==0 else v
        return y

    def z(self,x):
        return self.w(x)[0]

    def A(self,x):
        return abs(self.w(x)[0])**2

    def B(self,x):
        return abs(self.w(x,True)[0])**2

    def D(self,x):
        u=self.w(x)
        return np.outer(u,u.conj())

    def Ehalf(self,x):
        return np.outer(self.w(x[1:]),self.w(x).conj())


def concrete():
    P=np.ones((3,3))/3
    M,N=Device([0,1,3],P),Device([0,2,3],P)
    for x in product([0.,.432,1.54],repeat=5):
        close(M.A(x),N.A(x))
    close(M.B((0,pi/2)),float(Q(4,81)))
    close(N.B((0,pi/2)),float(Q(10,81)))
    X,Z,I=np.array([[0,1],[1,0]]),np.diag([1,-1]),np.eye(2)
    P=(np.eye(4)+(np.kron(I,X)+np.kron(X,Z))/sqrt(2))/2
    for e,a in [(3,1/16),(-3,1/8)]:
        K=Device([0,1,e,1+e],P)
        close(K.A([0,pi/2]),a)
        close(np.linalg.norm(K.w([0,pi/2]))**2,1/4)
        t=1.e-3
        close((.5*np.linalg.norm(K.w([0,t]))**2-K.A([0,t]))/(.25*t*t),
              .25 if e==3 else 1.,2.e-6)
    print("PASS distinguishing 4/81 vs 10/81, and 1/16 vs 1/8 with equal 1/4 ordinary answers.")


def pivot_odd():
    """First complex amplitude occurs at order 3. Discontinuous central flip."""
    def op(t,flip=False):
        g,x,y,z,w=np.eye(5)
        a=np.cos(t)*y-np.sin(t)*x
        b=np.cos(2*t)*w-np.sin(2*t)*z
        f=(np.cos(t)*x+np.sin(t)*y+np.cos(2*t)*z+np.sin(2*t)*w)/sqrt(2)
        u,v=(g+f)/sqrt(2),(a+1j*b)/sqrt(2)
        P=np.outer(u,u)+np.outer(v,v.conj())
        return P.conj() if flip and t>0 else P
    def run(x,no,flip):
        y=np.eye(5)[0]
        for i,t in enumerate(x):
            v=op(t,flip)@y
            y=y-v if i==0 and no else v
        return y[0]
    both=set()
    for x in product([-.72,-.23,.4,1.27],repeat=3):
        for no in (True,False):
            z,u=run(x,no,False),run(x,no,True)
            close(u,z.conjugate() if x[1]>0 else z)
            if not no and abs(z.imag)>1e-4:
                both.add(x[1]>0)
    assert len(both)==2
    print("PASS third-order phase with identical magnitudes and both local signs in a discontinuous rival.")


def hcoords(M):
    n=len(M)
    q=np.triu_indices(n,1)
    return np.r_[M.diagonal().real,M[q].real,M[q].imag]


def functional(theta,u,v):
    J=np.outer(u,v)
    q=np.triu_indices(len(u),1)
    return np.r_[theta.real*J.diagonal(),theta.real*(J+J.T)[q],theta.imag*(J.T-J)[q]]


def design(model,dates,depth):
    k=depth//2
    L=[]
    V=None
    for j in range(k+1):
        candidates=[()] if j==0 else [x+(t,) for x in previous for t in dates]
        previous=candidates
        idx,Q0=choose_basis([realvec(model.D(x)) for x in candidates],V)
        L.extend([candidates[i] for i in idx])
        V=Q0 if V is None else np.vstack([V,Q0])
    d,r=len(model.E),len(L)
    assert r<=d*d and L[0]==()
    close(V@V.T,np.eye(r))
    basis=V[:,::2].reshape((-1,d,d))+1j*V[:,1::2].reshape((-1,d,d))
    def coord(x):
        vec=realvec(model.D(x))
        y=V@vec
        close(y@V,vec)
        return y
    XX=np.array([coord(x) for x in L])
    Awords=set()
    for i,x in enumerate(L):
        for j,y in enumerate(L):
            if i<=j:
                w=y+x[::-1]
                Awords.add(w)
                close(model.A(w),XX[i]@XX[j])
                if len(w)+1<=depth:
                    w=y+(0,)+x[::-1]
                    Awords.add(w)
                    close(model.A(w),np.trace(model.D(x)@model.P@model.D(y)@model.P))
            for step in (.271,.271*sqrt(2)):
                shifted=tuple(t+step for t in y)
                w=shifted+x[::-1]
                Awords.add(w)
                close(model.A(w),XX[i]@coord(shifted))
    assert len(Awords)<=3*r*r+r
    N=basis@model.g
    mat=[hcoords(N.conj()@M@N.T) for M in (np.eye(d),model.P)]

    def features(x,right):
        D=model.D(x)
        return np.kron(realvec(D),realvec(model.Ehalf(x) if right else D))

    def unpack(x,right):
        y=coord(x)
        u=(model.Ehalf(x) if right else model.D(x))@model.g
        return y,u

    def row(left,right,odd):
        ya,ua=left
        yb,ub=right
        theta=np.vdot(ub,model.P@ua if odd else ua)
        return functional(theta,ya,yb)

    Qrow=[None,None]
    Bwords=[]
    seen=[[],[]]
    rng=np.random.default_rng(9395)
    bases=[[()],[()]]
    for n in range(2,depth+1):
        odd=n%2
        if not odd:
            for right in range(2):
                choices=[w+(t,) for w in bases[right] for t in dates]
                idx,_=choose_basis([features(w,right) for w in choices])
                bases[right]=[choices[j] for j in idx]
                assert len(idx)<=d**4*(1+right)
        groups=[[unpack(x,j) for x in S] for j,S in enumerate(bases)]
        rows=np.stack([row(l,r0,odd) for l in groups[0] for r0 in groups[1]])
        keep,q0=choose_basis(rows,Qrow[odd])
        if len(q0):
            Qrow[odd]=q0 if Qrow[odd] is None else np.vstack((Qrow[odd],q0))
        Q1=Qrow[odd]
        close((rows@Q1.T)@Q1,rows,3e-8)
        for ix in keep:
            i,j=divmod(ix,len(bases[1]))
            x=bases[1][j]+(0,)*odd+bases[0][i][::-1]
            Bwords.append(x)
            seen[odd].append(rows[ix])
        # Check the independent formula for measured rows, plus fresh dates.
        for j in range(24):
            x=tuple(rng.normal(size=n))
            if odd:
                x=tuple(t-x[n//2] for t in x)
            u,v=x[(n+1)//2:][::-1],x[:n//2]
            y=row(unpack(u,0),unpack(v,1),odd)
            close((y@Q1.T)@Q1,y,4e-8)
            weight=model.A(u)*model.A(v)
            value=weight*(model.A(x)+model.A(x[1:])-model.B(x))/2
            close(y@mat[odd],value)
    assert len(Bwords)<=2*r*r
    for j,M in enumerate(seen):
        if len(M):
            assert np.linalg.matrix_rank(np.stack(M),tol=1.e-11)==len(M)
    assert len(Awords)+len(Bwords)<=5*r*r+r
    assert max(map(len,Awords|set(Bwords)))<=depth
    print(f"PASS d={d} m={depth} r={r}. A checks {len(Awords)}, B rows {len(Bwords)}, bound {5*r*r+r}.")


if __name__=="__main__":
    concrete()
    pivot_odd()
    rng=np.random.default_rng(449)
    for E,m in [([0,1,3],5),([0,-2,1,3],3)]:
        d=len(E)
        W=np.linalg.qr(rng.normal(size=(d,2))+1j*rng.normal(size=(d,2)))[0]
        M=Device(E,W@W.conj().T)
        D=4*(max(E)-min(E))
        design(M,np.arange(2*D+1)*2*pi/(2*D+1),m)

