"""Quantum feedback without an external index. No simulation of a time evolution."""
import itertools as it
import numpy as np
from scipy.linalg import eigvalsh
from functools import reduce
def tensor(*x):return reduce(np.kron,x)
def ket(a):return np.outer(a,a.conj())
def swap(d):
    return np.eye(d*d).reshape(d,d,d,d).transpose(1,0,2,3).reshape(d*d,d*d)
def general():
    rng=np.random.default_rng(23)
    for k in range(24):
        dims=[2+(k%2),2];n=np.prod(dims);m=k%4+2
        T=rng.normal(size=(m,n))+1j*rng.normal(size=(m,n))
        T/=np.linalg.norm(T,2)
        xs=[rng.normal(size=d)+1j*rng.normal(size=d) for d in dims]
        xs=[x/np.linalg.norm(x)for x in xs];x=tensor(*xs)
        X=np.kron(np.eye(m),T)
        C=X.conj().T@((np.eye(m*m)-swap(m))/2)@X
        P=sum(tensor(*[(np.eye(d)-ket(xs[i]) if i==j else np.eye(d))for i,d in enumerate(dims)])for j in range(2))
        H=C+np.kron(np.eye(m),P)
        t=T@x;p=np.linalg.norm(t)**2
        vec=np.kron(t/np.sqrt(p),x)
        ev=eigvalsh(H)
        assert np.linalg.norm(H@vec)<1e-10 and abs(ev[0])<1e-10 and ev[1]>=p/(4+p)-1e-11
    print('24 complex linear maps tested including all eigenvalues and gap inequality.')

S=range(4)
indices=range(3)
pairs={(0,0),(0,1),(1,1),(1,2),(1,3),(2,0),(3,0)}
P=list(it.product(S,repeat=3))
R=[r for r in P if all((r[i],r[(i+1)%3]) in pairs for i in indices)]
def project(a,inds):return tuple(a[i]for i in inds)
def index(r,p):return R.index(r)*64+P.index(p)
def fixed():
    C=np.zeros((512,512))
    L=[]
    for i in indices:
        j=(i+1)%3;k=(i+2)%3
        for group in [[(0,0),(1,2),(1,3)],[(1,1),(2,0),(3,0)]]:
            for a,b in it.combinations(group,2):
                L.append(((i,j),a,b))
                for r in P:
                    if project(r,(i,j))!=a:continue
                    s=list(r);s[i],s[j]=b;s=tuple(s)
                    assert (r in R)==(s in R)
                    if r not in R:continue
                    for t in S:
                        p=list(s);p[k]=t
                        q=list(r);q[k]=t
                        l=index(r,tuple(p));h=index(s,tuple(q))
                        C[l,l]+=.5;C[h,h]+=.5;C[l,h]-=.5;C[h,l]-=.5
    return C,L
def trial(v,C):
    fs=[z/np.sqrt(2) for z in v]
    G=sum(tensor(*[np.eye(4)-ket(z) if k==l else np.eye(4) for l,z in enumerate(fs)]) for k in indices)
    H=C+np.kron(np.eye(8),G)
    probs=np.array([np.prod([v[i,r[i]]for i in indices])for r in R])
    assert abs(np.linalg.norm(probs)-1)<1e-11
    g=tensor(probs,*fs)
    assert np.linalg.norm(H@g)<1e-10
    ev=eigvalsh(H,subset_by_index=[0,1])
    assert abs(ev[0])<1e-10
    return ev[1],probs

def triangle():
    C,L=fixed()
    # The other 3584 dimensions are bounded below by the violated-edge energy.
    assert len(R)==8
    V=np.asarray(list(it.product((0,1),repeat=3)))
    assert {tuple(2*np.roll(1-x,-1)*np.roll(x,-2)+x)for x in V}==set(R)
    assignments=[[(0,1),(2,3)],[(0,2),(1,3)],[(0,3),(1,2)]]
    viable=0
    for menus in it.product(assignments,repeat=3):
        if all(sum(all(r[i] in set(selected[i])for i in indices)for r in R)==1
               for selected in it.product(*[list(it.product(*p)) for p in menus])):viable+=1
    assert viable==1
    print('Triangle, 27 unmarked pair partitions, exactly one viable. All 64 policies pass.')
    rng=np.random.default_rng(17)
    for _ in range(10):
        x=rng.random((3,2))
        v=np.sqrt(np.stack((x,1-x),axis=2).reshape(3,4))*np.exp(1j*6*rng.random((3,4)))
        g,_=trial(v,C); t=np.min(abs(v)**2)
        assert g>=t*(1-t)/40
    print('10 complex triangle cases verified in the invariant 512-state sector.')
    # Input A outputs 0 at both memories. B is fair. C copies the complement.
    for t in (.5,.25,.1,.05,.01,.001,.0001,0):
        v=np.sqrt([[1-t,t,1-t,t],[.5,.5,.5,.5],[t,1-t,1-t,t]])
        g,p=trial(v,C)
        assert all(abs(abs(p[R.index(r)])**2-(1-t)**2/2)<1e-11 for r in [(2,0,1),(0,1,2)])
        assert t*(1-t)/40-1e-10<=g<=9*(2*t-t*t)+1e-10
        print('Boundary error',t,'gap',round(g,10),'lower',round(t*(1-t)/40,10))
    assert g<1e-10
    # Bell witness with C=0. B support |0>, (|2>+|3>)/sqrt(2).
    y=np.zeros((4,4))
    for a,b,c in R:
        if c==0:y[a,b]=1/np.sqrt(8)
    V=np.column_stack(([1,0,0,0],[0,0,1/np.sqrt(2),1/np.sqrt(2)]))
    z=np.diag([1.,-1]);x=np.array([[0,1],[1,0.]])
    lam=2*np.sqrt(2)/3
    b0=(z+lam*x)/np.sqrt(1+lam**2);b1=(z-lam*x)/np.sqrt(1+lam**2)
    op=np.kron(z,b0+b1)+np.kron(x,b0-b1)
    w=(y[:2]@V).flatten()
    assert np.allclose(np.linalg.norm(w)**2,3/8)
    bell=w@op@w+2*(1-w@w)
    assert np.allclose(bell,(5+np.sqrt(17))/4)
    print('Full witness incl unselected outcomes',bell)
    # Coherent internal controls, normalized tags and full target state.
    for e in (0,.05,.23,.5):
        win=0;tag_prob=[]
        for t in it.product(range(2),repeat=3):
            conditional=[]
            truth=tuple((1-t[(i+1)%3])*t[(i+2)%3] for i in indices)
            for r in R:
                q=np.prod([1-e if r[i]%2==t[i] else e for i in indices])
                conditional.append(q)
                if tuple(s//2 for s in r)==truth:win+=q/8
            tag_prob.append(sum(conditional)/8)
        assert np.allclose(tag_prob,[1/8]*8) and win+1e-10>=(1-e)**3
        print('Program error',e,'win fraction',round(win,8))
if __name__=='__main__':
    general();triangle()
