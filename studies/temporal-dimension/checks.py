"""Independent finite checks on the claims of Temporal_Dimension. No fitted data."""
from itertools import permutations, combinations, product
from math import prod, comb, sqrt, pi
from fractions import Fraction as F
import numpy as np

def hypergraphs():
    rng=np.random.default_rng(3263)
    for n,pair,N in [(3,False,None),(4,True,None),(5,False,150)]:
        X=range(n); allmask=(1<<n)-1
        E=[(i,m) for i in X for m in range(1,1<<n) if not m>>i&1 and (not pair or m.bit_count()==1)]
        perms=list(permutations(X))
        def ordermask(p):
            return [sum(1<<v for v in p[:p.index(i)]) for i in X]
        inv=np.array([ordermask(p) for p in perms])
        masks=[(i,m) for i in X for m in range(1<<n) if not (m>>i&1)]
        cases=range(1<<len(E)) if N is None else range(N)
        for t in cases:
            w=[(t>>i)&1 for i in range(len(E))] if N is None else rng.integers(0,8,len(E))
            score=np.zeros((n,1<<n),int)
            for (i,m),z in zip(E,w): score[i,m]=z
            for j in X:
                for mask in range(1<<n):
                    if mask>>j&1: score[:,mask]=np.maximum(score[:,mask],score[:,mask^(1<<j)])
            defect=score[np.arange(n),inv].max(axis=1)
            best=defect.min()
            dual=max(min(score[i,m] for i in X if m>>i&1) for m in range(1,1<<n))
            assert dual==best
            for i,j in permutations(X,2):
                pen=defect[(inv[:,i]>>j&1).astype(bool)].min()
                barrier=max(min(score[k,m] for k in X if m>>k&1 and k!=j)
                         for m in range(1,1<<n) if m>>i&1 and m>>j&1)
                assert pen==max(best,barrier)
            m=allmask
            while m:
                v=next(i for i in X if (m>>i)&1 and score[i,m]<=best)
                m^=1<<v
        print('Order, greedy, minimax, all forced-pair checks:',len(cases),'systems at n =',n)

def parity():
    # Trial i makes a separate correlation on the other two ports only.
    # Incoming columns give signs for the free setting in the receiving lab.
    for alphas in [(F(1),)*3,(F(1,3),)*3,(F(1,2),F(2,5),F(1,4))]:
        z=[]
        for signs in product([-1,1],repeat=3):
            mass=0
            for bits in product([-1,1],repeat=6):
                y=iter(bits); f=[[1 if i==j else next(y) for j in range(3)] for i in range(3)]
                u=[a*prod(col) for a,col in zip(signs,zip(*f))]
                mass+=prod((1+a*b*prod(row))/4 for a,b,row in zip(alphas,u,f))
            assert mass==1+prod(signs)*prod(alphas)
            z.append(mass)
        print('Three-site parity feedback (exact) Z =', str(min(z)), 'or', str(max(z)))
    for n in range(3,8):
        ok=sum(all(p.index(j)<max(p.index(i),p.index(k)) for i,j,k in combinations(range(n),3))
               for p in permutations(range(n)))
        assert ok==2**(n-1)
    print('All middle-only triple orders at sizes 3 to 7 agree with peeling.')

def table_checks():
    rng=np.random.default_rng(20261218)
    for _ in range(200):
        n=4; p=rng.random([2]*n+[2**n]); p/=p.sum(axis=-1,keepdims=True)
        # A cumulative prefix law is obtained by averaging out future settings.
        q=np.ones([2]*n+[1]); cost=0.; lower=0.
        for i in range(n):
            pref=p.reshape([2]*n+[2**i,-1]).sum(axis=-1)
            delta=np.abs(np.diff(pref,axis=i)).sum(-1).max()/2
            lower=max(lower,delta/2); cost+=delta/2
            cum=p.reshape([2]*n+[2**i,2,-1]).sum(axis=-1)
            if i<n-1: cum=cum.mean(tuple(range(i+1,n)),keepdims=True)
            cond=cum/cum.sum(axis=-1,keepdims=True)
            q=(q[...,None]*cond).reshape([2]*n+[2**(i+1)])
        err=np.abs(p-q).sum(-1).max()/2
        assert lower-1e-12<=err<=cost+1e-12
        t=rng.uniform(size=(2,8)); t/=t.sum(axis=1,keepdims=True)
        d=np.abs(t[0]-t[1]).sum()/2
        env=t.max(axis=0)
        assert np.isclose(env.sum(),1+d)
        prior=env/env.sum()
        keep=t/env
        assert np.allclose(prior*keep,t/(1+d))
    print('200 random four-lab causal approximations and static filter bounds passed.')

def heldout():
    # Undirected binary chain. Labels in actual order are known only to the generator.
    labels="ABCDEF"; n=len(labels)
    chain=[labels.index(s) for s in "DBFAEC"]
    weights=[F(9,10),F(4,5),F(3,4),F(2,3),F(5,6)]
    pairs=list(combinations(range(n),2)); pair=lambda i,j:tuple(sorted((i,j)))
    def ising(x):
        return prod(1+k*x[i]*x[j] for i,j,k in zip(chain,chain[1:],weights))/2**n
    data={x:ising(x) for x in product([-1,1],repeat=n)}
    assert sum(data.values())==1
    corr={(i,j):sum(x[i]*x[j]*w for x,w in data.items()) for i,j in pairs}
    # Blind to 5 measured entries. Infer all possible line metrics from known triples.
    hide={pair(labels.index(a),labels.index(b)) for a,b in ['DC','DF','BC','BE','AC']}
    train={ij:w for ij,w in corr.items() if ij not in hide}
    valid=[]
    for nodes in permutations(range(n)):
        def ok(i,j,k):
            a,b,c=pair(i,j),pair(j,k),pair(i,k)
            return not all(z in train for z in [a,b,c]) or train[a]*train[b]==train[c]
        if all(ok(i,j,k) for i,j,k in combinations(nodes,3)):valid.append(nodes)
    # Determine remaining ratios by traversing a connected training graph.
    solutions=[]
    for p in valid:
        h={0:F(1)}
        for _ in range(n):
            for (i,j),k in train.items():
                if p.index(i)>p.index(j): i,j=j,i
                if i in h and j not in h:h[j]=h[i]*k
                if j in h and i not in h:h[i]=h[j]/k
        assert len(h)==n
        if any(h[i]<=h[j] for i,j in zip(p,p[1:])):continue
        pred={(i,j):min(h[i],h[j])/max(h[i],h[j]) for i,j in pairs}
        if any(pred[i]!=k for i,k in train.items()):continue
        solutions.append((p,pred))
    assert len(solutions)==2 and all(pred==corr for p,pred in solutions)
    print('Six sites, 10 training entries, 5 hidden. Valid ordered fits:',
        [''.join(labels[i] for i in p) for p,pred in solutions])
    print('Exact hidden coefficients:',', '.join(labels[i]+labels[j]+'='+str(corr[i,j]) for i,j in sorted(hide)))
    print('Training coefficients:',', '.join(labels[i]+labels[j]+'='+str(w) for (i,j),w in train.items()))
    count=0
    for bits in product([False,True],repeat=len(pairs)):
        degree=[0]*n
        for e,z in zip(pairs,bits):degree[e[int(z)]]+=1
        if sorted(degree)==list(range(n)):count+=1
    assert count==720
    print('Transitive assignments:',count,'of',2**len(pairs))

def costs():
    # Two group-covariant sets of pure qubits. The phase answer is the
    # trace of a diagonal envelope, attained by a Fourier measurement.
    for n in (4,16,64,256):
        a=np.array([sqrt(comb(n,i)/2**n) for i in range(n+1)])
        K=a.sum()**2
        assert np.isclose((a*a/(a*a.sum())).sum(),1)
        assert abs(K/sqrt(2*pi*n)-1)<.12
        print('n = %3d, equatorial optimal success %.7f, full sphere %.7f'%(n,1/K,1/(n+1)))
if __name__=='__main__':
    hypergraphs();parity();table_checks();heldout();costs()
