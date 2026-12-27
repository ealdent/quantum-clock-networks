"""Counterfactual tables in the full physical basis, including invalid records."""
from itertools import product
from collections import Counter
import numpy as np

def loop(x):
    a,b,c=x
    return ((1-b)*c,(1-c)*a,(1-a)*b)

def chain(x):
    return (0,)+x[:-1]

def solve_all(memory, sizes):
    n=len(sizes)
    words=list(product(range(2),repeat=n))
    programs=list(product(*(tuple(product(range(2),repeat=k)) for k in sizes)))
    hit={}
    for t in programs:
        good=[(memory(x),x) for x in words if all(t[i][m]==x[i] for i,m in enumerate(memory(x)))]
        assert len(good)==1
        hit[t]=good[0]
    assert set(Counter(hit.values()).values())=={2**(sum(sizes)-n)}
    return programs,hit

def full_check(memory,sizes,rng):
    tables,hit=solve_all(memory,sizes)
    registers=list(product(*(range(k) for k in sizes)))
    states=list(product(tables,registers)); index={key:i for i,key in enumerate(states)}
    perm=[]
    for t,d in states:
        m,_=hit[t]
        perm.append(index[t,tuple((a+b)%k for a,b,k in zip(d,m,sizes))])
    assert len(set(perm))==len(states)
    H=np.zeros((len(states),len(states)))
    for (t,d),idx in zip(states,perm):
        H[idx,idx]+=sum(a!=0 for a in d)
        for i,row in enumerate(t):
            for j,_ in enumerate(row):
                s=tuple(tuple(b^int(k==i and j==l) for l,b in enumerate(r)) for k,r in enumerate(t))
                H[idx,idx]+=.5
                H[idx,perm[index[s,d]]]-=.5
    assert np.array_equal(H,H.T)
    for trial in range(3):
        v=[]
        for k in sizes:
            a=rng.uniform(.15,1.,(k,2))
            if trial==0:a[:]=1
            v.append(a/np.linalg.norm(a,axis=1)[:,None])
        D=[.5*w.sum(axis=1,keepdims=True)/w-1. for w in v]
        diag=[sum(D[i][j,a] for i,row in enumerate(t) for j,a in enumerate(row)) for t,_ in states]
        M=H+np.diag(diag)
        values,vecs=np.linalg.eigh(M)
        assert abs(values[0])<1e-10 and values[1]>=.5-1e-10
        target=np.zeros(len(states))
        for t in tables:
            target[index[t,hit[t][0]]]=np.prod([v[i][j,a] for i,row in enumerate(t) for j,a in enumerate(row)])
        assert abs(abs(target@vecs[:,0])-1.)<1e-11
        law=Counter()
        for (t,u),p in zip(states,vecs[:,0]**2):
            law[u,tuple(row[m] for row,m in zip(t,u))]+=p
        for (m,x),p in law.items():
            q=np.prod([w[y,z]**2 for y,z,w in zip(m,x,v)]) if m==memory(x) else 0.
            assert abs(p-q)<1e-10
    print(memory.__name__,len(tables),'programs,',len(states),'states, 3 full spectra and visible laws verified')

if __name__=='__main__':
    rng=np.random.default_rng(703697)
    full_check(loop,(2,2,2),rng)
    full_check(chain,(1,2,2),rng)
