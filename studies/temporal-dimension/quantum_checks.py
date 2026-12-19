"""Exact finite combinatorics, floating-point Choi entropy and causality tests."""
from itertools import combinations, product
from math import log2, prod
import numpy as np

def marginal(state,keep,dims):
    axes=list(keep)+[i for i in range(len(dims)) if i not in keep]
    d=prod(dims[i] for i in keep); n=len(dims)
    return state.reshape(dims*2).transpose(axes+[a+n for a in axes]).reshape(d,-1,d,state.shape[0]//d).trace(axis1=1,axis2=3)
def entropy(state):
    p=np.linalg.eigvalsh(state)
    assert p[0]>-1e-10
    p=p[p>1.e-13]
    return -np.dot(p,np.log2(p))
def balance(w,dims):
    a,b,c,d=map(log2,dims); n=dims[0]*dims[1]
    assert abs(a+b-c-d)<1.e-10
    assert np.allclose(marginal(w,[0,1],dims),np.eye(n)/n)
    H=lambda *ix:entropy(marginal(w,ix,dims))
    f=a+H(1,3)-H(0,1,3); r=b+H(0,2)-H(0,1,2); h=entropy(w)
    assert min(f,r)>-1.e-10
    assert abs(f-r-2*(a-c))<=2*h+1.e-10
    if h<1.e-11: assert abs(f-r-2*(a-c))<1.e-10
    return f,r,h
def channels():
    rng=np.random.default_rng(2753)
    count=0
    for dims in [(2,2,2,2),(2,3,3,2),(4,2,2,4),(3,3,3,3)]:
        n=dims[0]*dims[1]
        for e in (1,2,4):
            for _ in range(40):
                x=rng.normal(size=(n*e,n))+1j*rng.normal(size=(n*e,n))
                v=np.linalg.qr(x)[0].T.reshape(n*n,e)
                f,r,h=balance(v@v.conj().T/n,dims)
                count+=1
    print(count,'random channels, 160 unitary. Choi balance bound passed.')
    for m in (2,3,4):
        v=np.zeros((m,m,m,m,m))
        for a,b in product(range(m),repeat=2):
            v[a,b,0,a,b]=1/m
        v=v.reshape(m**4,m)
        vals=balance(v@v.T,[m]*4)
        assert np.allclose(vals,np.array([2,0,1])*log2(m))
        print('Sharp reset and transfer, dimension',m,': forward, reverse, cost',np.round(vals,6))

def forests():
    def check(n,edges,roots):
        choices=[[(None,r)] if r else [] for r in roots]
        H=np.diag(roots)
        for i,j,w in edges:
            choices[i].append((j,w)); choices[j].append((i,w))
            H[i,i]+=w;H[j,j]+=w;H[i,j]-=w;H[j,i]-=w
        Z=0; counts=np.zeros((n,n+1),int)
        for word in product(*choices):
            nxt,w=zip(*word)
            # Reject any pair both treated as inputs. A longer cycle fails reuse.
            if any(j is not None and nxt[j]==i for i,j in enumerate(nxt)): continue
            seen=set()
            while True:
                sinks={i for i,j in enumerate(nxt) if j is None or j in seen}
                if sinks==seen: break
                seen=sinks
            if len(seen)!=n: continue
            Z+=prod(w)
            for i,j in enumerate(nxt):counts[i,n if j is None else j]+=prod(w)
        assert Z==round(np.linalg.det(H))
        if Z:
            G=np.linalg.inv(H)
            assert np.allclose(counts[:,n]/Z,np.diag(G)*roots)
            for i,j,w in edges:
                assert np.isclose(counts[i,j]/Z,w*(G[i,i]-G[j,i]))
                assert np.isclose((counts[i,j]-counts[j,i])/Z,w*(G[i,i]-G[j,j]))
                assert np.isclose((counts[i,j]+counts[j,i])/Z,w*(G[i,i]+G[j,j]-2*G[i,j]))
        return Z
    n=4; all_edges=list(combinations(range(n),2)); runs=0
    for mask in range(1<<len(all_edges)):
        edges=[(a,b,1+(a+b)%3) for k,(a,b) in enumerate(all_edges) if mask>>k&1]
        for roots in product([0,1],repeat=n):
            check(n,edges,roots); runs+=1
    print(runs,'weighted graph and root families checked against direct enumeration.')
    for n in range(3,12):
        path=[(i,i+1,1) for i in range(n-1)]
        assert check(n,path+[(0,n-1,1)],[0]*n)==0
        assert check(n,path,[1]+[0]*(n-2)+[1])==n+1
    print('Ring count zero and cut-path count n+1 passed at n=3,...,11.')
if __name__=='__main__':
    channels()
    forests()
