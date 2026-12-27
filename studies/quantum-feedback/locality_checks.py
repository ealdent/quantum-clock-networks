"""Evaluate the incidence-rank test and cross-check with a full comparison of nullspaces."""
from itertools import product, combinations, combinations_with_replacement
import numpy as np
from comparator_checks import R
def multiplicity(records,k):
    n=len(records[0])
    alph=[sorted(set(x[i] for x in records)) for i in range(n)]
    masks=[]
    for card in range(1,k+1):
        for S in combinations(range(n),card):
            out=[i for i in range(n) if i not in S]
            env=sorted({tuple(x[i] for i in out) for x in records})
            ix={(tuple(x[i] for i in S),tuple(x[i] for i in out)):j for j,x in enumerate(records)}
            for pairs in product(*[list(combinations_with_replacement(alph[i],2))for i in S]):
                A=list(product(*[sorted(set(pair))for pair in pairs]))
                W=np.array([[int((a,e) in ix) for e in env]for a in A],float)
                U=np.eye(len(A))-W@np.linalg.pinv(W)
                for e in env:
                    M=np.zeros((len(A),len(records)))
                    for j,a in enumerate(A):
                        if (a,e) in ix: M[:,ix[a,e]]=U[:,j]
                    if np.max(abs(M))>1e-10:masks.append(M)
    return len(records)-(np.linalg.matrix_rank(np.vstack(masks),tol=1e-8) if masks else 0)
def check():
    Q=[(a,2*a+b,2*b+c) for a,b,c in product([0,1],repeat=3)]
    for records in [R,Q,list(product([0,1],repeat=3))]:
        res=[multiplicity(records,k)for k in (1,2,3)]
        assert res[-1]==1 and res[0]>=res[1]>=res[2]
        if records==R:assert res[1]==1
        print('Local nullities (1,2,3 labs)',res)
    rng=np.random.default_rng(54)
    # For every nonempty support of two binary labs, compare the rank formula
    # with constraints obtained by direct sampling and local partial traces.
    words=list(product([0,1],repeat=2))
    for m in range(1,16):
        r=[z for j,z in enumerate(words) if m>>j&1]
        def inputs():
            a=rng.normal(size=(2,2))+1j*rng.normal(size=(2,2))
            return a/np.linalg.norm(a,axis=1)[:,None]
        def wave(a):
            return np.array([np.kron(np.eye(2)[u]*a[0,u],a[0])[:,None]@np.kron(np.eye(2)[v]*a[1,v],a[1])[None,:]for u,v in r])
        states=np.asarray([wave(inputs()).sum(0)for _ in range(24)])
        P=[]
        for s in (states,states.transpose(0,2,1)):
            U=s.transpose(1,0,2).reshape(4,-1)
            P.append(np.eye(4)-U@np.linalg.pinv(U))
        b=wave(inputs())
        L=np.stack([np.stack([P[0]@z,z@P[1].T]).flatten()for z in b])
        assert len(r)-np.linalg.matrix_rank(L,tol=1e-8)==multiplicity(r,1)
        assert multiplicity(r,2)==1
    print('All 15 nonempty two-bit supports agree with sampled local kernels.')
if __name__=='__main__':check()
