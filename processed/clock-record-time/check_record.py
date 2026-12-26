"""Independent finite examples for Record.md. All simulations are in memory."""
import numpy as np

rng = np.random.default_rng(572)
def polar(a):
    u,_,v = np.linalg.svd(a,full_matrices=False)
    return u@v

def unitary(n,k=None):
    k = n if k is None else k
    return polar(rng.normal(size=(n,k))+1j*rng.normal(size=(n,k)))

def haar(n):
    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    q,r=np.linalg.qr(a)
    return q@np.diag(np.diag(r)/np.abs(np.diag(r)))

def trace_norm(a):
    return np.linalg.svd(a,compute_uv=False).sum()

def close(a,b):
    assert np.allclose(a,b,atol=2e-11,rtol=0),(a,b)

def stats(lam,U):
    tau=np.diag(lam)
    return abs(np.trace(tau@U)),0.5*trace_norm(tau-U@tau@U.conj().T)

def observable(n):
    Z=haar(n)
    return Z@np.diag(rng.choice([-1,1],n))@Z.conj().T

def lower2(lam,v):
    h=max(0.,2*lam[0]-1-v)
    return h*(2*(lam[0]-lam[1])-h)

def direction():
    cases = matched = reverse = tight = forced = 0
    for n in [2,3,4,5,6,9,12,17]:
        for k in range(1250):
            a=rng.uniform(.501,1) if k%3 else rng.uniform(.01,.501)
            b=rng.dirichlet(np.full(n-1,.45))*(1-a)
            l=np.sort(np.r_[a,b])[::-1]
            v,D=stats(l,haar(n))
            low=lower2(l,v)
            cases+=1
            forced+=int(low>0)
            assert D**2 >= low-1e-12,(l,v,D,low)
            assert D*D+v*v<=1+1e-12
            if l[0]>.5:
                nu=(2*l[0]-1)*rng.random()
                c=1-(2*l[0]-1-nu)/(l[0]-l[1])
                s=np.sqrt(max(0,1-c*c))
                U=-np.eye(n)
                U[:2,:2]=[[c,s],[s,-c]]
                w,d=stats(l,U)
                close(w,nu)
                close(d*d,lower2(l,nu))
                tight+=1
            if k<100:
                A,B=observable(n),observable(n)
                R=(np.eye(n)+1j*A)/np.sqrt(2)
                Vp=(np.eye(n)+1j*B)/np.sqrt(2)
                Vm=Vp.conj().T
                close(R.conj().T@(Vm@A@Vp-Vp@A@Vm)@R,B-A@B@A)
                P=np.diag(np.arange(n)<n//2)
                Q=np.eye(n)-P
                for T in (Vp,Vm):
                    close(P@T.conj().T@Q@T@P,P@B@Q@B@P/2)
                reverse+=1
    print('Haar tests',cases,'positive lower bounds',forced,'attaining',tight,'reverse tests',reverse)
    X=np.array([[0,1],[1,0]])
    Z=np.diag([1,-1])
    for r in [.2,.8,.99]:
        t=np.array([(1+r)/4]*2+[(1-r)/4]*2)
        for nu in np.linspace(0,1,21):
            for theta in np.linspace(0,np.pi/2,21):
                W=nu*np.eye(4)+1j*np.sqrt(1-nu**2)*np.kron(np.cos(theta)*Z+np.sin(theta)*X,Z)
                v,d=stats(t,W)
                close(v,nu)
                close(d,r*np.sqrt(1-nu**2)*np.sin(theta))
                matched+=1
    print('matched visibility',matched)

C=np.array([[1,0],[0,1],[1,1],[1,1j]],complex)/2
C[2:]/=np.sqrt(2)
def red(psi,report):
    return psi@psi.conj().T if report else psi.T@psi.conj()
def robust():
    gen=np.random.default_rng(3949)
    count=0
    for m in [2,4,6,12]:
        for r in [1,2,5]:
            for _ in range(100):
                base=gen.normal(size=(m//2,r))+1j*gen.normal(size=(m//2,r))
                base/=np.linalg.norm(base)
                a,b=np.vstack([base,np.zeros_like(base)]),np.vstack([np.zeros_like(base),base])
                def perturb(x):
                    diff=gen.normal(size=x.shape)+1j*gen.normal(size=x.shape)
                    val=x+10**gen.uniform(-6,-.4)*diff
                    return val/np.linalg.norm(val)
                c,d=perturb((a+b)/np.sqrt(2)),perturb((a+1j*b)/np.sqrt(2))
                a,b=perturb(a),perturb(b)
                avg=(red(a,False)+red(b,False))/2
                delta=sum(trace_norm(red(j,False)-avg)+(1+np.linalg.norm(phi))*np.linalg.norm(j-phi)
                          for j,phi in [(c,(a+b)/np.sqrt(2)),(d,(a+1j*b)/np.sqrt(2))])
                dist=trace_norm(red(a,True)-red(b,True))/2
                X=a.T@b.conj()
                assert 1-dist<=trace_norm(X)+1e-12 and trace_norm(X)<=delta+1e-12
                count+=1
    print(count,'record locality bounds')
    for _ in range(2000):
        theta=gen.uniform(size=4)*np.pi/2
        v=np.c_[np.cos(theta),np.sin(theta)]
        e=(v[0,1]**2+v[1,0]**2)/2
        assert np.linalg.norm(np.mean(v,axis=0))<=.5+.25*np.sqrt(2+4*np.sqrt(e*(1-e)))+1e-12
    print('2000 tests with access preserving the clock label')

def loss(e):
    return 7/16*(1-2*np.sqrt(e*(1-e)))

def repair():
    global rng
    rng=np.random.default_rng(1439)
    Q=R=H=0
    for n in [1,2,3,5]:
        D=2*n+1
        for k in range(200):
            U=unitary(D)
            V=U[:,:n],U[:,n:2*n]
            W=np.kron(C[:,0:1],V[0])+np.kron(C[:,1:2],V[1])
            close(W.conj().T@W,np.eye(n))
            psi=unitary(n,1)
            q=(W@psi).reshape((4,D))
            rho=q@q.conj().T
            close(np.trace(rho@rho),9/16)
            Ks=unitary(4*D,D).reshape((2,2,D,D))
            ret=err=0
            for b in (0,1):
                for K in Ks[b]:
                    ret+=np.linalg.norm(W.conj().T@np.kron(np.eye(4),K)@W@psi)**2
                    err+=np.linalg.norm(K@V[1-b]@psi)**2/2
            assert 1-ret>=loss(err)-1e-11
            Q+=1
            e=(k/199)**2/2
            Ks=[]
            for b in (0,1):
                B=np.diag(np.sqrt([1-e,e] if b==0 else [e,1-e]))
                G=(C.conj().T@C).T
                T=polar(G@B)@B
                K=U[:,:2*n]@np.kron(T,np.eye(n))@U[:,:2*n].conj().T
                if b==1:
                    K+=U[:,2*n:]@U[:,2*n:].conj().T
                Ks.append(K)
            close(sum(K.conj().T@K for K in Ks),np.eye(D))
            close(sum(np.linalg.norm(Ks[1-b]@V[b]@psi)**2/2 for b in [0,1]),e)
            close(1-sum(np.linalg.norm(W.conj().T@np.kron(np.eye(4),K)@W@psi)**2 for K in Ks),loss(e))
            R+=1
            if e<=.032:
                t=1-2*e
                Z=np.array([[t,np.sqrt((1-t*t)/2)*(1-1j)],[np.sqrt((1-t*t)/2)*(1+1j),-t]])
                close(np.trace(G@Z)**2,(1-t*t)/8)
                H+=1
    print(Q,R,H,'random instruments, attaining instruments, projective high-accuracy optima')
    for e in [0,.01,.05,.1,.5]:
        print('binary error',e,'minimum departure',round(loss(e),10))

def many():
    gen=np.random.default_rng(2707)
    T=np.ones((1,1))
    trials=0
    for m in range(1,10):
        T=np.kron(T,C) if m<=5 else T
        G=np.ones((1,1))
        for _ in range(m):
            G=np.kron(G,(C.conj().T@C).T)
        norms=np.linalg.norm(G,axis=1)
        close(norms**2,(9/32)**m)
        close(np.sum(norms**2),(9/16)**m)
        if m>5:
            continue
        k,N=3,2**m
        B=T/np.linalg.norm(T,axis=0)
        # Material words are mutually orthogonal. Clock columns alone need not be.
        close(np.kron((B.conj().T@B)*np.eye(N),np.eye(k)),np.eye(k*N))
        for D in range(k,k*N+1):
            V=np.tile(np.eye(k),(N,1))/np.sqrt(N)
            basis=np.linalg.qr(np.column_stack((V,gen.normal(size=(k*N,D-k)))))[0]
            P=basis@basis.T
            close(P@V,V)
            close(sum(np.trace(P[j*k:(j+1)*k,j*k:(j+1)*k]) for j in range(N))/(k*N),D/(k*N))
            trials+=1
    print('9 tensor powers and',trials,'sharp dimension ratios')

if __name__=='__main__':
    direction()
    robust()
    repair()
    many()
