"""Exact finite checks for the undated memory study. Python standard library."""
from fractions import Fraction as F
from itertools import permutations, product

assert __debug__, "Run with assertions enabled"


def matching(g, q):
    """Enumerate all edge counts independently of W or the readout."""
    best = F(0)
    for k in product(*(range(1 + min(a, b)) for a,b in zip(g,g[1:]))):
        if all(x+y <= n for x,y,n in zip((0,)+k, k+(0,), g)):
            best = max(best, sum((u+v)*m for m,u,v in zip(k,q,q[1:])))
    return best


def swaps():
    count = 0
    for g in ((1,1), (1,1,1), (1,2,1), (2,2), (2,1,2), (1,2,2,1),
              (2,1,1,2), (1,1,0,1,1)):
        levels = [n for n,d in enumerate(g) for _ in range(d)]
        shells = [[(x,m) for x in range(2) for m,n in enumerate(levels) if x+n == e]
                  for e in range(len(g)+1)]
        for r in (F(1,3), F(1,1)):
            Z = sum(r**n for n in levels)
            q = [r**n/Z for n in range(len(g))]
            mu = [q[n] for n in levels]
            optimum = matching(g,q)
            observed = F(0)
            for blocks in product(*(permutations(rows) for rows in shells)):
                lookup = dict(zip(sum(shells,[]),sum(map(list,blocks),[])))
                t = [[F(0) for _ in mu] for _ in range(2)]
                f = a = F(0)
                for (x,m),(y,n) in lookup.items():
                    t[x][n] += mu[m]
                    if x!=y:
                        if x: a += mu[m]
                        else: f += mu[m]
                assert f == r*a
                assert all(u+r*v==(1+r)*w for u,v,w in zip(*t,mu))
                D = sum(abs(u-v) for u,v in zip(*t))/2
                assert D <= min((1+r)*a,optimum)
                observed=max(observed,D)
                count+=1
            assert observed==optimum
    print(count, "energy-preserving permutations including temperature choices."
          " Exact optimum, reciprocity and detector law.")


def budgets():
    count=0
    for g in ((1,1),(1,1,1),(1,2,1),(1,2,2,1),(2,1,2),(2,3,1)):
        for r in (F(1,4),F(2,3),F(1)):
            q=[r**i for i in range(len(g))]
            z=sum(d*p for d,p in zip(g,q))
            q=[p/z for p in q]
            for p,cap in product((F(1,7),F(1,2),F(4,5)),(F(0),F(1,15),F(1,4),F(1))):
                opt = F(0)
                for h in product(*(range(x+1) for x in g)):
                    k=[min(x,d-y) for x,d,y in zip(h,g[1:],h[1:])]
                    G=sum(m*v for m,v in zip(k,q[1:]))
                    s=min(cap,G)/G if G else F(0)
                    Q=sum(a*b for a,b in zip(q,h))
                    score=(1-p)*Q+p*(1-Q)+(1-p+p/r)*min(cap,G)
                    # Concretely pair bottom guess-0 states with top guess-1 states.
                    p_correct=[F(0),F(0)]
                    flip=[F(0),F(0)]
                    for i,d in enumerate(g):
                        for l in range(d):
                            pred=int(l>=h[i])
                            for x in (0,1):
                                # Pairing slots in upper level start at its end.
                                active=((x==1 and i<len(k) and l<k[i]) or
                                        (x==0 and i and l>=d-k[i-1]))
                                t=s if active else F(0)
                                p_correct[x]+=q[i]*(1-t if x==pred else t)
                                flip[x]+=q[i]*t
                    assert flip[0]==min(cap,G)==r*flip[1]
                    assert score==(1-p)*p_correct[0]+p*p_correct[1]
                    opt=max(opt,score)
                    count+=1
                if p==F(1,2):
                    assert 2*opt-1==min(matching(g,q),(1+r)*cap/r)
                if cap==1:
                    assert opt==max(p,1-p)+min(p,1-p)*matching(g,q)
                if cap==0: assert opt==max(p,1-p)
    print(count,"partial-rotation constructions with level ranks, priors and emission budgets.")


def link():
    # Tag K and field X are in (2|00>+|11>)/sqrt(5).
    # Memory M has Gibbs weights (4,1)/5, no pure ready state.
    states=list(product(range(2),repeat=4)) # contact, K, field, M
    def swap(v):
        c,k,x,m=v
        return (1-c,k,m,x)
    rho={}
    for m,mass in enumerate([F(4,5),F(1,5)]):
        vec={(0,0,0,m):2,(0,1,1,m):1,(1,0,m,0):2,(1,1,m,1):1}
        for i,u in vec.items():
            for j,v in vec.items():
                rho[i,j]=rho.get((i,j),0)+u*v*mass/10
    def pinched(bit):
        return {(i,j):a for (i,j),a in rho.items() if i[bit]==j[bit]}
    def outside(r):
        a={}
        for (i,j),v in r.items():
            if i[1]==j[1]:
                k=(i[:1]+i[2:],j[:1]+j[2:])
                a[k]=a.get(k,0)+v
        return a
    def loss(r):
        # P = (identity + contact exchange)/2
        assert sum(r.get((i,i),0) for i in states)==1
        return (1-sum(r.get((i,swap(i)),0) for i in states))*F(1,2)
    def score(c):
        return sum(rho.get((i,i),0) for i in states if i[0]==c and i[1]==i[3])*2
    assert rho!=pinched(1)
    assert outside(rho)==outside(pinched(1))
    assert loss(rho)==loss(pinched(1))==0
    assert loss(pinched(3))==loss(pinched(2))==F(4,25)
    assert score(1)==1 and score(0)==F(17,25)
    assert score(1)-score(0)==2*loss(pinched(3))
    for c,x,m in product(range(2),repeat=3):
        assert 2*sum(rho.get((i,i),0) for i in states if i[0]==c and i[2:]==(x,m))==(
            (F(4,5) if x==0 else F(1,5))*(F(4,5) if m==0 else F(1,5)))
    print("16-state coherent link. Thermal marginals agree, prediction 17/25 vs 1."
          " Tag loss 0, memory loss 4/25.")


def sharp_coherent():
    def mul(A,B):
        return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]
    def tr(A): return A[0][0]+A[1][1]
    for s,c in ((F(3,5),F(4,5)), (F(5,13),F(12,13)), (F(1),F(0))):
        # Difference of two rank-one projectors. Select its positive eigenspace.
        D=[[c*c-1,-c*s],[-c*s,s*s]]
        state=[[(int(i==j)+D[i][j]/s)/2 for j in range(2)] for i in range(2)]
        assert mul(state,state)==state and tr(state)==1
        assert mul(D,D)==[[s*s,0],[0,s*s]]
        assert tr(mul(state,D))==s
        assert tr(mul(state,D))**2==tr(mul(state,mul(D,D)))
    print("Coherent pointer squared bound attained at three exact angles.")


if __name__=='__main__':
    swaps()
    budgets()
    link()
    sharp_coherent()
