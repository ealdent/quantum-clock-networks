"""Small exact tests of unmarked record recovery, repeated use and coordinate counts."""
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter,defaultdict
from math import prod
import numpy as np

def project(r,S):return tuple(r[i] for i in S)
def bits(mask,n):return tuple(i for i in range(n) if mask>>i&1)
def recover(R,q):
    n=len(q); V=range(n); top=(1<<n)-1; Q=prod(q)
    if len(R)!=Q or len(set(R))!=Q:return None
    tight=[]
    for s in range(top+1):
        I=bits(s,n)
        counts=Counter(project(r,I) for r in R)
        # H>=log(prod q_i) by integer arithmetic since R is uniform.
        u=prod(q[i] for i in I)
        L=prod(k**k for k in counts.values())*u**Q
        if L>Q**Q:return None
        if L==Q**Q:tight.append(s)
    down=[]
    for i in V:
        mask=top
        for s in tight:
            if s>>i&1:mask&=s
        if mask^(1<<i) not in tight:return None
        down.append(mask)
    blocks=[]
    for i in V:
        P=bits(down[i]^(1<<i),n)
        d=defaultdict(Counter)
        for r in R:d[project(r,P)][r[i]]+=1
        if any(len(c)!=q[i] or len(set(c.values()))!=1 for c in d.values()):return None
        parts=set(frozenset(c) for c in d.values())
        if any(x&y for x,y in combinations(parts,2)):return None
        blocks.append(parts)
    orders={o for o in permutations(V) if all(sum(1<<j for j in o[:k]) in tight for k in range(n))}
    return orders,blocks

def direct_orders(R,q):
    # Independent enumeration by conditional supports for EVERY order, no entropy test.
    def works(o):
        for j,i in enumerate(o):
            masks=defaultdict(Counter)
            for r in R:masks[project(r,o[:j])][r[i]]+=1
            if any(len(c)!=q[i] or len(set(c.values()))!=1 for c in masks.values()):return False
            if any(set(a)&set(b) and a.keys()!=b.keys() for a,b in combinations(masks.values(),2)):return False
        return True
    return {o for o in permutations(range(len(q))) if works(o)}
def recovery():
    valid=0; bad=0
    for R in combinations(product(range(4),repeat=2),4):
        a=recover(R,[2,2]); d=direct_orders(R,[2,2])
        assert (a[0] if a else set())==d
        valid+=bool(d);bad+=not d
    print('Unmarked 2-site tables (all 1820): accepted',valid,'rejected',bad)
    ex=list(product(range(2),repeat=3))
    opened=[(a,2*a+b,2*b+c) for a,b,c in ex]
    closed=[(2*c+a,2*a+b,2*b+c) for a,b,c in ex]
    assert recover(closed,[2]*3) is None
    assert recover(opened,[2]*3)[0]=={(0,1,2)}
    # Equal entropy vectors, incompatible local block structure: triangle vs parallel copies?
    # Use four contexts at A and four B symbols. Edges of a 4-cycle vs two disjoint repeated pairs.
    ok=[(a,2*(a//2)+b) for a in range(4) for b in range(2)]
    fail=[(a,(a+b)%4) for a in range(4) for b in range(2)]
    for I in [(0,),(1,),(0,1)]:
        assert sorted(Counter(project(r,I) for r in ok).values())==sorted(Counter(project(r,I) for r in fail).values())
    assert recover(ok,[4,2]) and not recover(fail,[4,2])
    print('Same entropy vector and different verdicts verified. Closed/open ring passed.')
    # Local policies on the unlabeled 3-node example, exactly counting ground states.
    sizes=[]
    for R in [opened,closed]:
        hist=Counter()
        for tags in product(range(4),repeat=3):
            c=Counter(tuple((r[i]&1)^(tags[i]>>(r[i]//2)&1) for i in range(3)) for r in R)
            hist.update(c[w] for w in ex)
        sizes.append(dict(hist))
    print('Ground-sector counts for 512 menu/switch assignments per network:',sizes)
    assert sizes[0]=={1:512} and sizes[1]=={1:448,0:32,2:32}
    rng=np.random.default_rng(157)
    for k in range(300):
        rows=list(product(range(2),repeat=4))
        aliases=[rng.permutation(16) for _ in range(4)]
        memories=[rng.integers(0,2**i,size=2**i) for i in range(4)]
        perm=rng.permutation(4)
        R=[tuple(int(aliases[i][2*memories[i][int(''.join(map(str,s[:i])) or '0',2)]+s[i]]) for i in perm) for s in rows]
        if k%2:R[0]=tuple(rng.integers(0,16,size=4))
        d=direct_orders(R,[2]*4);a=recover(R,[2]*4)
        assert (a[0] if a else set())==d
    print('300 relabeled nonlinear 4-site examples, half perturbed, matched full order search.')

def conflict_size(R):
    # Each entry of R is (tuple of choices, tuple of memories).
    n=len(R[0][0])
    edges=set()
    for (x,m),(y,l) in combinations(R,2):
        mem=sum(1<<j for j in range(n) if m[j]!=l[j])
        diff=mem|sum(1<<j for j in range(n) if x[j]!=y[j])
        edges.add((diff,mem))
    cur={(0,0)}
    for k in range(1,n+1):
        cur={(r|a,s|b) for r,s in cur for a,b in edges}
        if any(r==s for r,s in cur):return k
    return None
def acyclic(M):
    k=set(range(len(M)))
    while k:
        i=next((i for i in k if all(not M[i][j] for j in k)),None)
        if i is None:return False
        k.remove(i)
    return True
def feedback():
    X=list(product(range(2),repeat=3)); classes=Counter()
    for masks in product(range(16),repeat=3):
        R=[(x,tuple((masks[i]>>(2*x[(i+1)%3]+x[(i+2)%3]))&1 for i in range(3))) for x in X]
        k=conflict_size(R)
        M=[[any(m[i]!=l[i] and all(x[h]==y[h] for h in range(3) if h!=j) for (x,m),(y,l) in combinations(R,2)) for j in range(3)] for i in range(3)]
        assert (k is None)==acyclic(M)
        good=all(len({tuple(x[i]^(g[i]>>m[i]&1) for i in range(3)) for x,m in R})==8 for g in product(range(4),repeat=3))
        assert good==(k!=1)
        classes[k]+=1
    print('All 4096 three-site binary mechanisms by first failure size:',dict(classes))
    for n in range(3,7):
        s=n-1
        R=[((c,)+x,(0,)+tuple(int((i-1)%s==c)*x[(i-1)%s] for i in range(s))) for c in range(s) for x in product([0,1],repeat=s)]
        assert conflict_size(R)==n-1
    print('Selector ring first fails on n-1 copies at n=3,4,5,6.')

def projective(n,q):
    # y=Mx. Include projective infinity Y, with affine directions X+tY.
    keys=[(i,j) for i in range(n) for j in range(n) if i!=j]
    mats=np.zeros((q**len(keys),n,n),int)
    for (i,j),col in zip(keys,zip(*product(range(q),repeat=len(keys)))):mats[:,i,j]=col
    cnt=np.zeros(len(mats),int)
    for levels in product(range(q+1),repeat=n):
        A=np.stack([mats[:,j] if t==q else np.eye(n,dtype=int)[None,j]+t*mats[:,j] for j,t in enumerate(levels)],axis=1)
        # Vectorized integer determinant by subset DP.
        dp={0:np.ones(len(mats),int)}
        for k in range(1,1<<n):
            rows=bits(k,n)
            dp[k]=sum((-1)**a*A[:,n-len(rows),j]*dp[k^(1<<j)] for a,j in enumerate(rows))
        cnt+=dp[(1<<n)-1]%q!=0
    assert np.array_equal(cnt==q**n,np.array([acyclic(M) for M in mats]))
    assert cnt[cnt>q**n].min()==(q+1)*q**(n-1)
    print('Projective tuples n,q=',n,q,'total',len(cnt),'minimum & sharp next size:',q**n,(q+1)*q**(n-1),'DAGs',sum(cnt==q**n))
if __name__=='__main__':
    recovery();feedback();projective(4,2);projective(3,3)

def calibration_check():
    """Local free multiplicities in a single diagonal Hamiltonian.
    Compare level marginals with the full set of other private labels."""
    from itertools import product
    from collections import Counter
    for q in (2,3,4):
        rows=list(product(range(1,5),repeat=q))
        isolated=0
        for f,g in product(rows, repeat=2):
            passes=all(sum(x**h for x in f)==sum(x**h for x in g)
                       for h in range(1,q+1))
            assert passes == (sorted(f)==sorted(g))
            isolated+=passes
        print('Controller q',q,'calibrated ordered row pairs',isolated,'of',len(rows)**2)
    # In a, (a,b), (b,c) the coupling of B can select b or its xor with a.
    for mode, table in enumerate([((1,3),(1,3)),((1,3),(3,1)),((2,6),(3,5))]):
        effect=[]
        for h in (0,1,2):
            count=Counter()
            for a,b,c in product(range(2),repeat=3):
                for _ in product(range(table[a][b]),repeat=h):
                    count[a,c]+=1
            effect.append(len(set(count.values()))==1)
        assert effect==([True,True,True] if mode<2 else [True,True,False])
        print('Ancilla count, table',table,'unchanged other settings by level',effect)
if __name__=='__main__':
    calibration_check()
