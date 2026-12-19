"""Checks of Appendix C. All spectra include the root-copy mismatch sectors."""
import numpy as np

def root_fields(p, graph):
    # Fixed point solves the Lagrange equations. No convergence claim for
    # arbitrary inputs is needed. The strictly positive residual-checked
    # solution certifies the minimum by the transformed quadratic form.
    m = len(p)
    R = np.zeros((m,m))
    for i,nb in enumerate(graph):
        R[i,nb] = np.sqrt(p[i]/len(nb))
    for _ in range(10000):
        Z = np.zeros_like(R)
        D = np.zeros(m)
        for i,nb in enumerate(graph):
            w = R[nb,i] + R[i,nb].mean()
            D[i] = np.linalg.norm(w) / np.sqrt(p[i]) - 2
            Z[i,nb] = w / (D[i]+2)
        if np.max(abs(Z-R)) < 2e-14:
            break
        R=Z
    else:
        raise ArithmeticError("scalar fixed point did not converge")
    for b,nb in enumerate(graph):
        assert np.all(R[b,nb]>0)
        assert abs(R[b,nb]@R[b,nb]-p[b])<1e-11
        assert np.max(abs((2+D[b])*R[b,nb]-R[nb,b]-R[b,nb].mean()))<1e-10
    return R,D

def build_fixed(graph,q):
    m=len(graph)
    rows=[(b,a,j,k) for b in range(m) for a in graph[b] for j in range(q) for k in range(q)]
    N=len(rows)
    idx={row:i for i,row in enumerate(rows)}
    H=3*np.eye(m*N)
    for i,(b,a,j,k) in enumerate(rows):
        H[b*N+i,b*N+i]=1
        H[b*N+i,a*N+idx[a,b,k,j]]=-1
    assert np.array_equal(H,H.T)
    return H,rows

def control(rows,t):
    n=len(rows)
    m=len(t)
    chi=np.zeros((m,n))
    for i,(b,a,j,k) in enumerate(rows):
        chi[b,i]=np.sqrt(t[b,j]*t[a,k])
    chi/=np.linalg.norm(chi,axis=1)[:,None]
    return np.eye(n)-chi.T@chi

def check(graph,p,ts):
    m,q=ts[0].shape
    H0,rows=build_fixed(graph,q)
    n=len(rows)
    R,D=root_fields(p,graph)
    gap=None
    for t in ts:
        B=control(rows,t)
        H=H0+np.kron(np.diag(D),np.eye(n))+np.kron(np.eye(m),B)
        v=np.zeros(n*m)
        for i,(b,a,j,k) in enumerate(rows):
            v[b*n+i]=R[b,a]*np.sqrt(t[b,j]*t[a,k])
        assert np.linalg.norm(H@v)<1e-9
        w,U=np.linalg.eigh(H)
        assert abs(w[0])<1e-9 and w[1]>1e-9
        assert abs(abs(U[:,0]@v)-1)<1e-9
        pr=np.zeros((m,m,q))
        for i,(b,a,j,k) in enumerate(rows):
            pr[:,b,j]+=U[i::n,0]**2
        assert np.max(abs(np.sum(pr,axis=0)-p[:,None]*t))<1e-8
        if gap is not None:
            assert abs(gap-w[1])<1e-8
            assert np.linalg.norm(B@prev-prev@B)>1e-6
        gap=w[1]
        prev=B
    if all(len(nb)==m-1 for nb in graph):
        M=m-1
        L=M*np.sqrt(2*M)
        assert gap>=1/max(M+12*L*M,3*L*L)-1e-9
    else:
        for i,nb in enumerate(graph):
            assert gap*p[i]*(1-p[i])<=np.sqrt(p[i]*sum(p[nb]))+1e-8
    return gap

def sharp():
    for delta in np.linspace(.001,.5,64):
        s=np.sqrt(delta); c=np.sqrt(1-delta)
        H=np.diag([c*c,1.,1.,s*s])
        H[0,3]=H[3,0]=-s*c
        W,U=np.linalg.eigh(H)
        assert abs(W[3]-1)<1e-11 and abs(U[3,0]**2-(1-delta))<1e-11
        D=np.diag([s*c-c*c,s*c-s*s])/2
        H+=np.kron(D,np.eye(2))+np.kron(np.eye(2),D)
        W,U=np.linalg.eigh(H)
        assert abs(W[0])<1e-11 and abs(W[1]-2*s*c)<1e-11
        assert abs(U[0,0]**2-.5)<1e-11 and abs(U[3,0]**2-.5)<1e-11
    print("C1-C2: 64 sharp two-spin pairs checked")

if __name__=="__main__":
    sharp()
    rng=np.random.default_rng(81723)
    count=0
    for m,q in [(2,2),(3,2),(3,3),(4,2)]:
        G=[[a for a in range(m) if a!=b] for b in range(m)]
        for _ in range(3):
            p=rng.dirichlet(np.ones(m))
            ts=[rng.dirichlet(np.ones(q),size=m) for i in range(2)]
            check(G,p,ts)
            count+=len(ts)
    print("C6-C7: complete graph, full spectra and readout laws",count)
    cycle=[[(b-1)%4,(b+1)%4] for b in range(4)]
    G=[[a for a in range(4) if a!=b] for b in range(4)]
    ts=[rng.dirichlet(np.ones(2),size=4) for i in range(2)]
    for eps in [.25,.04,.0025,.0001,.00001]:
        p=np.array([.5-eps,eps,.5-eps,eps])
        print("C7: rare root weight %.7f cycle gap %.8f complete gap %.8f" %
              (eps,check(cycle,p,ts),check(G,p,ts)))
