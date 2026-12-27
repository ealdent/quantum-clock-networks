"""Appendix E6-E7, small occupancy tests and full count-projector checks."""
from itertools import product
from collections import defaultdict
from math import comb, prod
import numpy as np

rng=np.random.default_rng(8888)
def kron(xs):
    v=1
    for x in xs:v=np.kron(v,x)
    return v

def full(K,det):
    # R_A, R_B, then A program slots and B program slots.
    d=[2,4]+[2]*K[0]+[4]*K[1]
    D=prod(d); words=list(product(*map(range,d)))
    data=[np.array([.4,.6]),np.array([.16,.34,.43,.07])]
    if det:data=[np.array([.5,.5]),np.array([.5,0,0,.5])]
    u=[np.sqrt(p)*np.exp(1j*rng.random(len(p))) for p in data]
    groups=defaultdict(list)
    z=kron(u)
    for idx,w in enumerate(words):
        if w[0]!=w[1]//2:
            z[w[0]*4+w[1]]=0
            continue
        c=(tuple(sorted((w[0],)+w[2:2+K[0]])),tuple(sorted((w[1],)+w[2+K[0]:])))
        groups[c].append(idx)
    z/=np.linalg.norm(z)
    pins=[u[0]]*K[0]+[u[1]]*K[1]
    state=kron([z,*pins])
    G=np.eye(D,dtype=complex)
    for ids in groups.values():
        G[np.ix_(ids,ids)]-=1/len(ids)
    H=G.copy()
    for j,v in enumerate(pins):
        parts=[np.eye(q) for q in d]
        parts[2+j]=parts[2+j]-np.outer(v,v.conj())
        H+=kron(parts)
    assert np.linalg.norm(H@state)<1e-10
    e=np.linalg.eigvalsh(H)
    gamma=prod(k/(k+2*m) for k,m in zip(K,[1,2]))
    assert e[1]>1-np.sqrt(1-gamma)-1e-10
    # Direct E6 upper bound on the phase partner.
    if det:
        g=state.copy();g[D//2:]*=-1
        t=(g.conj()@H@g).real
        assert t<=prod(np.sqrt(k/(1+k)) for k in K)+1e-10
        if K==(1,1):assert abs(t-.25)<1e-10

def transition(R,K):
    n=len(K)
    p=[]
    for _ in K:
        a,b=rng.uniform(.01,.99,size=2)
        p.append(np.array([a,1-a,b,1-b])/2)
    R=np.asarray(R)
    rows=[]
    for k,local in zip(K,p):
        c=defaultdict(float)
        for draws in product(range(4),repeat=k):
            c[tuple(np.bincount(draws,minlength=4))]+=prod(local[i] for i in draws)
        rows.append(list(c.items()))
    T=np.zeros((len(R),len(R)))
    for row in product(*rows):
        counts=np.array([x for x,w in row]);weight=prod(w for x,w in row)
        values=counts[np.arange(n),R]
        B=(values[None,:,:]+(R[:,None,:]==R[None,:,:])).prod(axis=-1)
        T+=weight*B/B.sum(axis=1,keepdims=True)
    mu=np.prod(np.array(p)[np.arange(n),R],axis=1)*2**n
    assert abs(mu.sum()-1)<1e-10
    assert np.allclose(T.sum(axis=1),1) and np.allclose(mu@T,mu)
    assert (T>=prod(k/(k+4) for k in K)*mu[None,:]-1e-12).all()
    return T

def chain(n,k):
    p0=np.array([comb(k,j) for j in range(k+1)],float)/2**k
    p=kron([np.r_[p0,0]]*n);q=kron([np.r_[0,p0]]*n)
    total=p+q;hit=total>0
    trial=(2*p[hit]*q[hit]/total[hit]).sum()
    assert trial<=(k/(k+1))**(n/2)+1e-12
    if k==1:assert abs(trial-2**(-n))<1e-12

if __name__=='__main__':
    for k in product((1,2),repeat=2):
        for det in (False,True):full(k,det)
    R=[(2*(1-b)*c+a,2*(1-c)*a+b,2*(1-a)*b+c) for a,b,c in product(range(2),repeat=3)]
    for k in product((1,2),repeat=3):transition(R,k)
    for n in range(2,6):
        for k in range(1,6):chain(n,k)
    print('Count comparison: 8 full coherent spectra, 8 cyclic count kernels, 20 chain trials passed.')
