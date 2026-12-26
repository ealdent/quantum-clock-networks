"""Synthetic, deterministic checks for the independent arguments in Time.md."""
from itertools import product
from math import pi, sqrt
import numpy as np

rng=np.random.default_rng(4922)
def close(x,y):
    assert np.allclose(x,y,rtol=0,atol=1e-11),(x,y)

def proj(x):
    return np.outer(x,x.conj())

def trace_dist(p,q):
    return np.abs(np.linalg.eigvalsh(p-q)).sum()/2

def random_iso(m,n):
    u,_,v=np.linalg.svd(rng.normal(size=(m,n))+1j*rng.normal(size=(m,n)),full_matrices=False)
    return u@v

def phase(u):
    return np.array([1,1j**u])/sqrt(2)

def word(x,y):
    return np.kron(phase(x),phase(y))

A=[(t,2*t%4) for t in range(4)]
B=[(2*t%4,t) for t in range(4)]
G=[(2*j,2*b) for b in range(2) for j in range(2)]
sets=[A,B,G]
I=np.eye(4)
W=np.stack([np.kron(e,e) for e in I],axis=1)
P=W@W.T
H=np.diag([bin(i^j).count('1') for i in range(4) for j in range(4)])
close(H@W,0)
close((H==0).diagonal().sum(),4)

def group_checks():
    for L in sets:
        vec=[word(*k) for k in L]
        close(sum(map(proj,vec)),I)
        close(sum(np.kron(proj(v.conj()),I)@P@np.kron(proj(v.conj()),I) for v in vec),np.eye(16)/4)
        for t,v in enumerate(vec):
            U=np.diag(2*v)
            block=np.kron(v[None,:],I)@W
            close(block,U/2)
            for _ in range(3):
                psi=random_iso(12,1)
                close(np.kron(block,np.eye(3))@psi,np.kron(U,np.eye(3))@psi/2)
        for u,v in product(L,repeat=2):
            s=tuple((i+j)%4 for i,j in zip(u,v))
            assert s in L
            close(4*word(*u)*word(*v),2*word(*s))
        print(L,'element orders',[next(n for n in range(1,5) if (n*x)%4==(n*y)%4==0) for x,y in L])
    assert set(A)&set(B)=={(0,0)}
    for a,b in product((1,3),repeat=2):
        u,v=word(*A[a]),word(*B[b])
        close(abs(u.conj()@v)**2,.25)
        mid=(proj(u)+proj(v))/2
        close(trace_dist(mid,proj(u)),sqrt(3)/4)
        # Worst error of the one-step mixture on every ray in each list.
        for w in [word(*p) for p in A+B]:
            close(trace_dist(proj(2*w*u),proj(2*w*v)),sqrt(3)/2)
    print("No common primitive shift. Attained minimax trace distance",sqrt(3)/4)

def archive():
    X=np.array([[0,1],[1,0]],complex)
    Y=np.array([[0,-1j],[1j,0]],complex)
    pa,pb=proj(phase(0)),proj(phase(2))
    bound=(6+sqrt(2))/8
    for theta in np.linspace(0,pi/2,101):
        x,y=np.cos(theta),np.sin(theta)
        parent={(2*i,i):np.kron(proj(phase(2*i)),pa)/4 for i in range(2)}
        for k,j in product(range(2),repeat=2):
            parent[2*k+1,2+j]=np.kron(np.eye(2)+(-1)**k*x*Y+(-1)**j*y*X,pb)/16
        # G indexed by 2*b+j. A indexed by 2*k+b.
        close(sum(parent.values()),I/4)
        assert min(np.linalg.eigvalsh(p).min() for p in parent.values())>=-1e-11
        def F(L,n):
            return sum(np.trace(proj(word(*L[k[n]]))@v).real for k,v in parent.items())
        f,g=F(A,0),F(G,1)
        close(f,(3+x)/4)
        close(g,(3+y)/4)
        assert (f+g)/2<=bound+1e-12
        if abs(theta-pi/4)<1e-9:
            close((f+g)/2,bound)
    for _ in range(250):
        # Arbitrary positive parent blocks with fixed sum.
        K=random_iso(16*4,4).reshape(16,4,4)
        parent={key:mat.conj().T@mat/4 for key,mat in zip(product(range(4),repeat=2),K)}
        f,g=F(A,0),F(G,1)
        assert max(0,4*f-3)**2+max(0,4*g-3)**2<=1+1e-12
    print("101 tight archive pairs and 250 random parents. Mean ceiling",bound)

def meter():
    for d in [2,3,4,5,8]:
        Id=np.eye(d)
        bases=[np.exp(2j*pi*np.arange(d)*k/d)/sqrt(d) for k in range(d)]
        def scores(K):
            close(sum(a.conj().T@a for a in K),Id)
            s=sum(np.linalg.norm(np.diag(a))**2 for a in K)/d
            f=sum(np.linalg.norm(a@w)**2 for a,w in zip(K,bases))/d
            # Direct off-diagonal sum avoids losing precision at s=1.
            lost=sum(np.linalg.norm(a-np.diag(np.diag(a)))**2 for a in K)/d
            close(s+lost,1)
            return s,f,(sqrt(s)+sqrt((d-1)*lost))**2/d
        for s in np.linspace(0,1,101):
            a,b=sqrt(s),sqrt((1-s)/(d-1))
            K=[((a-b)*Id+d*b*proj(w))/sqrt(d) for w in bases]
            ss,f,cap=scores(K)
            close(ss,s)
            close(f,cap)
        for _ in range(50):
            s,f,cap=scores(random_iso(d*d,d).reshape(d,d,d))
            assert f<=cap+1e-11
    # Directly compare the bound to sector survival in the joint physical space.
    for L in sets:
        for s in np.linspace(.25,1,101):
            a,b=sqrt(s),sqrt((1-s)/3)
            instruments=[((a-b)*I+4*b*proj(word(*p).conj()))/2 for p in L]
            close(sum(np.linalg.norm(P@np.kron(K,I)@W)**2/4 for K in instruments),s)
    print('505 saturations, 250 random instruments, 303 direct projection tests')

def phase_families():
    for n in range(1,9):
        for k in range(1,n+1):
            cols=[(j%k,2**(j//k)) for j in range(n)]
            vals={tuple(sum(b*w for b,(a,w) in zip(bits,cols) if a==i) for i in range(k))
                  for bits in product((0,1),repeat=n)}
            assert len(vals)==2**n
    for freq in [(1,2),(1,3),(1,1)]:
        vec=[word(4*freq[0]*t/31,4*freq[1]*t/31) for t in range(31)]
        avg=sum(map(proj,vec))/31
        if freq==(1,1):
            close(avg[1,2],.25)
        else:
            close(avg,I/4)
    print("36 distinct subset-sum constructions. Two valid rates and a resonant negative control")

def general():
    # Order of the three tensor factors is C, S, R.
    ct=0
    for d,m in [(2,2),(2,5),(3,4),(4,4),(3,6)]:
        for _ in range(80):
            rank=int(rng.integers(1,d*m+1))
            V=random_iso(d*m,rank)
            P=V@V.conj().T
            cmat=np.trace(P.reshape(m,d,m,d),axis1=1,axis2=3)/d
            val,vec=np.linalg.eigh(cmat)
            r=val[-1]
            U=random_iso(d,d).T.flatten()/sqrt(d)
            J=np.kron(np.eye(m),proj(U))
            Y=np.kron(P,np.eye(d))
            close(np.linalg.eigvalsh(J@Y@J)[-1],r)
            x=np.kron(vec[:,-1],U)
            y=Y@x/sqrt(r)
            close(np.linalg.norm(y),1)
            for state in [x,y,(x+y)/np.linalg.norm(x+y),random_iso(len(x),1).ravel()]:
                f,s=[float(np.real(state.conj()@A@state)) for A in (J,Y)]
                assert sqrt(max(0,f*s)) <= sqrt(r)+sqrt(max(0,(1-f)*(1-s)))+1e-11
            # A fresh minimal code gives the source-spectrum identity.
            W=random_iso(m*d,d)
            omega=W.reshape(m,d*d)/sqrt(d)
            close(np.linalg.eigvalsh(omega.conj().T@omega)[-1],
                  np.linalg.eigvalsh(np.trace((W@W.conj().T).reshape(m,d,m,d),axis1=1,axis2=3)/d)[-1])
            ct+=1
    print(ct,"arbitrary sectors and marginal-spectrum equalities")
    for d,m in [(2,2),(3,5),(4,3),(4,7)]:
        for _ in range(20):
            W=random_iso(m*d,d)
            state=W.reshape(m,d*d)/sqrt(d)
            J=state.T@state.conj()
            vals,vecs=np.linalg.eigh(J)
            V=vecs[:,vals>1e-10]
            root=V*np.sqrt(vals[vals>1e-10])
            inv=(V/np.sqrt(vals[vals>1e-10])).conj().T
            for n in [2,3,5]:
                K=random_iso(n*m,m).reshape(n,m,m)
                effects=[]
                for k in K:
                    block=state.T@(k.conj().T@k).T@state.conj()
                    E=(inv@block@inv.conj().T).T
                    close(root@E.T@root.conj().T,block)
                    assert np.linalg.eigvalsh(E).min()>=-1e-10
                    effects.append(E)
                close(sum(effects),np.eye(V.shape[1]))
    print("240 externally specified decompositions realized on stationary purifications")

if __name__=='__main__':
    group_checks()
    archive()
    meter()
    phase_families()
    general()

