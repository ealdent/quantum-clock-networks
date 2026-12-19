"""Build physical matrices on all configurations, including invalid records."""
from itertools import product, combinations
import numpy as np

def connected(n,edges):
    c={0}
    for _ in range(n):
        for i,j in edges:
            if i in c or j in c: c.update((i,j))
    return len(c)==n

def check(q,signature,name,expect):
    # signature[j] = None for roots or (parent, tuple of memory values)
    n=len(q)
    m=[max(row[1])+1 if row else 1 for row in signature]
    allrows=list(product(*(range(mi*qi) for mi,qi in zip(m,q))))
    idx={r:k for k,r in enumerate(allrows)}
    def unpack(r):
        return tuple(r[i]%q[i] for i in range(n)),tuple(r[i]//q[i] for i in range(n))
    def offset(r):
        x,z=unpack(r)
        return tuple((z[j]-s[1][x[s[0]]])%m[j] if s else 0 for j,s in enumerate(signature))
    good=[r for r in allrows if not any(offset(r))]
    assert len(good)==np.prod(q)
    def diff(u,v):return sum(a!=b for a,b in zip(u,v))
    cuts=[(i,j,diff(u,v)) for i,u in enumerate(good) for j,v in enumerate(good) if j>i]
    graphcost=next(k for k in range(1,n+1) if connected(len(good),[(i,j) for i,j,d in cuts if d<=k]))
    E=[];costs=[]
    for i in range(n):
        def change(a,b):
            return [j for j,t in enumerate(signature) if t and t[0]==i and t[1][a]!=t[1][b]]
        edges=[(a,b,change(a,b)) for a,b in combinations(range(q[i]),2)]
        k=next(r for r in range(1,n+1) if connected(q[i],[(a,b) for a,b,h in edges if 1+len(h)<=r]))
        costs.append(k)
        E.append([(a,b,h) for a,b,h in edges if 1+len(h)<=k])
    assert graphcost==max(costs)==expect
    hbase=np.diag([float(sum(z!=0 for z in offset(r))) for r in allrows])
    lap=[np.zeros((qi,qi)) for qi in q]
    for i,edges in enumerate(E):
        for a,b,affected in edges:
            perm=[]
            for r in allrows:
                x,z=unpack(r); old=x[i]
                new=b if old==a else a if old==b else old
                r2=list(r); r2[i]=z[i]*q[i]+new
                for j in affected:
                    f=signature[j][1]
                    r2[j]=((z[j]+f[new]-f[old])%m[j])*q[j]+x[j]
                assert offset(tuple(r2))==offset(r)
                perm.append(idx[tuple(r2)])
            assert all(perm[perm[t]]==t for t in range(len(perm)))
            hbase+=np.eye(len(perm))-np.eye(len(perm))[perm]
            v=np.eye(q[i])[a]-np.eye(q[i])[b];lap[i]+=np.outer(v,v)
    trials=0
    for changed in [set(),set(range(n))]+[{i} for i in range(n)]:
        weights=[]; h=hbase.copy()
        for i,qi in enumerate(q):
            p=np.arange(1,qi+1,dtype=float) if i in changed else np.ones(qi)
            v=np.sqrt(p/p.sum());weights.append(v)
            pot=-(lap[i]@v)/v
            h+=np.diag([pot[r[i]%qi] for r in allrows])
        e,u=np.linalg.eigh(h)
        target=np.zeros(len(allrows))
        for r in good:target[idx[r]]=np.prod([weights[i][r[i]%q[i]] for i in range(n)])
        assert abs(e[0])<1e-10 and e[1]>1e-5 and np.linalg.norm(h@target)<1e-9
        assert abs(abs(u[:,0]@target)-1)<1e-10
        trials+=1
    print(name,len(allrows),'physical states, costs',costs,'optimal locality',expect,'spectra',trials)

def two_parents():
    good=blocked=0
    for f in product(range(2),repeat=4):
        visible=[(a, f[2*a+b], f[2*(1-a)+b]) for a,b in product(range(2), repeat=2)]
        fits=all(y==w for a,x,y in visible for c,z,w in visible if (a,x)==(c,z))
        assert fits==((f[0]==f[1])==(f[2]==f[3]))
        good+=fits;blocked+=not fits
    print('Two parents, all binary functions, update without other parent',good,'allowed',blocked,'blocked')
if __name__=='__main__':
    check([2]*3,[None,(0,(0,1)),(1,(0,1))],'path',2)
    check([2]*4,[None]+[(0,(0,1))]*3,'fanout',4)
    check([4,2,2],[None,(0,(0,0,1,1)),(0,(0,1,1,0))],'square',2)
    check([3,2,2,2],[None,(0,(0,0,1)),(0,(0,1,0)),(0,(0,1,1))],'triangle',3)
    check([2,3,2,2],[None,(0,(0,1)),(1,(0,1,2)),(1,(0,0,1))],'mixed',3)
    two_parents()

def tagged():
    # Untimed equality between the root and its copy at B. Each lab has
    # a local selector and a label. Include inconsistent records as well.
    words=list(product([0,1],repeat=5))  # tag A, x A, m B, tag B, x B
    idx={r:i for i,r in enumerate(words)}
    P=np.array([[[.12,.18],[.63,.07]],[[.05,.45],[.35,.15]]])
    v=P**.5
    H=np.zeros((32,32));psi=np.zeros(32)
    for i,r in enumerate(words):
        t,x,m,u,y=r
        H[i,i]+=int(x!=m)
        if x==m:psi[i]=v[0,t,x]*v[1,u,y]
        for flip in [(0,),(1,2),(3,),(4,)]:
            z=tuple(a^(j in flip) for j,a in enumerate(r))
            H[i,idx[z]]-=1
            if flip[0]<2:H[i,i]+=v[0,z[0],z[1]]/v[0,t,x]
            else:H[i,i]+=v[1,z[3],z[4]]/v[1,u,y]
    e,w=np.linalg.eigh(H)
    assert abs(e[0])<1e-10 and e[1]>1e-5 and abs(abs(w[:,0]@psi)-1)<1e-10
    for t,u in product(range(2),repeat=2):
        probs=np.array([[w[idx[t,x,x,u,y],0]**2 for y in range(2)] for x in range(2)])
        assert np.allclose(probs,np.outer(P[0,t],P[1,u]))
    print('Internal tags: one 32-state Hamiltonian, four independent conditional bias laws checked.')
if __name__=='__main__':tagged()
