"""Active table selector, compared with the always active selector of A2."""
from itertools import product
import numpy as np
from ancillary_checks import loop, chain, solve_all

def check(memory, sizes):
    tables,hit=solve_all(memory,sizes)
    n=len(sizes); M=sum(sizes); N=len(tables)
    registers=list(product(*(range(k) for k in sizes)))
    pairs=list(product(tables,registers))
    rows={p:i for i,p in enumerate(pairs)}
    idx=[rows[t,hit[t][0]] for t in tables]
    G=np.zeros((N,N))
    for j,t in enumerate(tables):
        for i,m in enumerate(hit[t][0]):
            u=tuple(tuple(x^int(k==i and h==m) for h,x in enumerate(row)) for k,row in enumerate(t))
            assert hit[u][0][i]==m
            G[j,tables.index(u)]=1
    assert np.array_equal(G,G.T)
    assert np.all(G.sum(axis=1)==n)
    D=np.where(G>0,1,N);np.fill_diagonal(D,0)
    for k in range(N):D=np.minimum(D,D[:,k,None]+D[None,k,:])
    assert D.max() < N and D.max() <= M*(2*M-1)
    H=np.eye(len(rows))*(n+1)
    H[np.ix_(idx,idx)]=(n*np.eye(N)-G)/2
    rng=np.random.default_rng(38)
    for trial in range(5):
        vec=[]
        for i,k in enumerate(sizes):
            v=rng.uniform(.15,.85,size=(k,2))
            if trial==0 or trial==4:v[:]=1
            if trial==4 and i==0:v[0,1]=.02
            vec.append(v/np.linalg.norm(v,axis=1)[:,None])
        potentials=[v.sum(1,keepdims=True)/(2*v)-1 for v in vec]
        diag=[sum(potentials[i][m,t[i][m]] for i,m in enumerate(u)) for t,u in pairs]
        E,U=np.linalg.eigh(H+np.diag(diag))
        probs=np.array([np.prod([vec[i][m,x]**2 for i,row in enumerate(t) for m,x in enumerate(row)]) for t in tables])
        assert abs(E[0])<1e-10 and E[1]>0
        assert abs(abs(U[idx,0]@np.sqrt(probs))-1)<1e-10
        lower=probs.min()/(M*(2*M-1))
        charge=[sum(p for t,p in zip(tables,probs) if hit[t][0][i]==m)/(2*v[0]*v[1])
                for i,V in enumerate(vec) for m,v in enumerate(V)]
        assert lower-1e-11<=E[1]<=min(charge)+1e-11
        for word in set(hit.values()):
            u,x=word
            want=np.prod([vec[i][m,x[i]]**2 for i,m in enumerate(u)])
            got=sum(U[ix,0]**2 for t,ix in zip(tables,idx) if hit[t]==word)
            assert abs(want-got)<1e-10
    print('Active',memory.__name__,N,'tables, diameter',int(D.max()),'five complete spectra, visible laws and both gap bounds checked.')

if __name__=='__main__':
    check(loop,(2,2,2))
    check(chain,(1,2,2))
