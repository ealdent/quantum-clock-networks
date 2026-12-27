"""Check the spin energy and spectra of the exact invariant legal subspace."""
from itertools import product,combinations,permutations
from math import comb,factorial
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.linalg import eigsh,LinearOperator


def alignment(n):
    edges=list(combinations(range(n),2))
    winners=0
    for state in product(range(2),repeat=len(edges)):
        a=np.zeros((n,n),dtype=int)
        for s,(i,j) in zip(state,edges):
            a[i,j]=s
            a[j,i]=1-s
        d=a.sum(axis=1)
        score=comb(n,3)-sum(comb(int(x),2) for x in d)
        assert score==np.trace(a@a@a)//3
        stable=all(d[i]>d[j] for i,j in zip(*a.nonzero()))
        assert bool(stable)==(score==0)
        if stable:
            winners+=1
            assert sorted(d)==list(range(n))
    assert winners==factorial(n)
    print('Alignment:',n,'labs,',2**len(edges),'orientations and',winners,'stable orders')


def block(n,N,gamma):
    edges=list(combinations(range(n),2))
    orders=list(permutations(range(n)))
    L=len(orders)
    W=4**(len(edges)*N)
    h=4.**(-N)
    A=np.zeros((L,L))
    row=[];col=[];weights=[]
    def add(i,j,w):
        row.append(i);col.append(j);weights.append(w)
    for u,p in enumerate(orders):
        for s in range(n-1):
            p2=list(p)
            p2[s],p2[s+1]=p2[s+1],p2[s]
            v=orders.index(tuple(p2))
            e=edges.index(tuple(sorted(p[s:s+2])))
            A[u,u]+=1
            A[u,v]-=1
            for x in range(W):
                if (x//(4**(e*N)))%(4**N)==0:
                    add(u*W+x,u*W+x,gamma)
                    add(u*W+x,v*W+x,-gamma)
        for x in range(W):
            for b in range(N*len(edges)):
                unit=4**b
                r=x//unit%4
                add(u*W+x,u*W+x,1)
                for y in range(4):
                    add(u*W+x,u*W+x+(y-r)*unit,-.25)
    H=coo_matrix((weights,(row,col)),shape=(L*W,L*W)).tocsr()
    assert (H-H.T).nnz==0 and np.all(H@np.ones(W*L)==0)
    v=np.repeat([1 if p.index(0)<p.index(1) else -1 for p in orders],W)
    assert np.isclose(v@(H@v)/(L*W),4*gamma*h/n)
    lam=np.linalg.eigvalsh(A)[1]
    R=sum(comb(N,j)*3**j/j for j in range(1,N+1))
    lower=1/(1+3*max(R,1/(h*gamma))/lam)
    # Move the analytically known zero mode above the spectrum.
    def apply(q):
        return H@q+(N*len(edges)+2*gamma*(n-1)+1)*q.mean()
    Hplus=LinearOperator(H.shape,matvec=apply,dtype=float)
    vals,vecs=eigsh(Hplus,k=1,which='SA',tol=1e-12,ncv=40,
                    v0=np.random.default_rng(234).normal(size=L*W))
    gap=vals[0]
    assert np.linalg.norm(H@vecs[:,0]-gap*vecs[:,0])<1e-9
    assert lower-1e-10<=gap<=4*gamma*h/n+1e-10
    print('Legal block n=%d N=%d gamma=%d dim=%d lower=%.8g gap=%.8g upper=%.8g'%
          (n,N,gamma,L*W,lower,gap,4*gamma*h/n))
for n in range(2,7):
    alignment(n)
for n,N in [(2,1),(2,2),(2,3),(2,5),(2,6),(3,1),(3,2)]:
    for gamma in sorted({1,N}):
        block(n,N,gamma)
