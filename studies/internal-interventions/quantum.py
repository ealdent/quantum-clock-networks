"""Build full dense Hamiltonians on the five legal two-site clock labels.
No sampling or state preparation by a prescribed circuit in the tests.
The joint and directional predictions are checked after diagonalization.
"""
from itertools import product
from functools import reduce
import json
import numpy as np
from numpy.linalg import eigh, norm
from scipy.linalg import expm

I = np.eye(2)
X = np.array([[0.,1],[1,0]])
Y = np.array([[0.,-1j],[1j,0]])
Z = np.diag([1.,-1.])
pauli = (X,Y,Z)
vec = lambda i: I[:,i]
plus = (vec(0)+vec(1))/np.sqrt(2.)
minus = Z @ plus
def proj(x): return np.outer(x,x.conj())
def kron(*xs): return reduce(np.kron, xs)
def at(m,i):
    return kron(*(m if i==k else I for k in range(5)))
def near(x,y=0.,tol=3.e-10):
    assert norm(np.asarray(x)-y)<tol,(x,y)
def eig(H):
    e,V=eigh(H)
    near(H,H.conj().T)
    near(e[0])
    return e,V
def gs(H):
    e,V=eig(H)
    assert e[1]>1.e-6
    return V[:,0],float(e[1])
def expval(z,A): return float(np.vdot(z,A@z).real)
def q(i,b): return at(proj(vec(b)),i)
clock=[(),(0,),(1,),(0,1),(1,0)]
D=32
def read(i):
    return np.diag([float(i not in h) for h in clock])
def phy(A): return kron(np.eye(5),A)
def hop(i):
    M=np.zeros((D,D))
    for col in range(D):
        b=list(map(int,format(col,'05b'))) # p_A,p_B,m_A,m_B,wire
        b[2+i]^=b[i]
        b[2+i],b[4]=b[4],b[2+i]
        M[int(''.join(map(str,b)),2),col]=1
    return M
def core(theta=0.):
    H=np.zeros((5*D,5*D),dtype=complex)
    for j,h in enumerate(clock[1:],1):
        i=h[-1]
        k=clock.index(h[:-1])
        W=hop(i)
        if i==0: W=expm(1j*theta*at(X,0))@W
        C=np.zeros((D,5*D),dtype=complex)
        C[:,j*D:(j+1)*D]=np.eye(D)
        C[:,k*D:(k+1)*D]=-W
        H+=C.conj().T@C/2
    for i in (0,1): H+=kron(read(i),q(2+i,1))
    H+=kron(read(0)@read(1),q(4,1))
    return H
def pin(i,v):
    return kron(read(i),at(I-proj(v),i))
def penalty(H,z,observables):
    B=np.column_stack([O@z for O in observables])
    return (B.conj().T@H@B).real
def run():
    H=core()
    e,U=eig(H)
    K=U[:,:4]
    near(e[:4])
    assert e[4]>0.001
    state,g=gs(H+pin(0,plus)+pin(1,plus))
    for i in range(2):
        near(K.conj().T@kron(read(i),np.eye(D))@K,.4*np.eye(4))
    # Rotate the physical private qubit and recover its setting axis from the common energy.
    n=np.array([2.,3.,5.])/np.sqrt(38.)
    R=expm(-.57j*sum(x*m for x,m in zip(n,pauli)))
    B=phy(at(R,0))
    rot=B@H@B.conj().T
    obs=[phy(at(m,0)) for m in pauli]
    w,V=eigh(penalty(rot,B@state,obs))
    truth=np.array([np.trace(m@R@Z@R.conj().T).real/2 for m in pauli])
    near(abs(V[:,0]@truth),1.)
    near(w[0])
    assert w[1]>.01
    errs=[]; rec={}
    for a,b in product((0,1),repeat=2):
        v,_=gs(H+pin(0,vec(a))+pin(1,vec(b)))
        z=phy(q(0,a)@q(1,b))@state
        near(norm(z),.5)
        errs.append(norm(proj(2*z)-proj(v)))
        near(errs[-1])
        probs=[expval(v,phy(q(i+2,1))) for i in range(2)]
        near(probs,[b/5,a/5])
        rec[str(a)+str(b)]=np.round(probs,8).tolist()
    for a in (0,1):
        v,_=gs(H+pin(0,vec(a))+pin(1,plus))
        z=phy(q(0,a))@state
        near(proj(z)*2,proj(v))
        near(expval(v,phy(q(3,1))),a/5)
    # Change the policy at A by actually perturbing its fixed contact.
    # The perturbed contact is still unitary, so forced vacua exist.
    robust=[]
    for theta in (0.001,.01,.07,.25):
        C=core(theta)
        psi,_=gs(C+pin(0,plus)+pin(1,plus))
        ec,Vc=eig(C)
        near(ec[:4])
        eps=dist=0.; gaps=[]; masses=[]
        for i,j in product((0,1),repeat=2):
            z=phy(q(0,i)@q(1,j))@psi
            f,gap=gs(C+pin(0,vec(i))+pin(1,vec(j)))
            p=norm(z)**2
            masses.append(p)
            eps+=expval(z,C)
            gaps.append(gap)
            dist+=p*np.sqrt(max(0.,1-abs(np.vdot(f,z))**2/p))
        loc=sum(expval(phy(at(Z,i))@psi,C)/2 for i in (0,1))
        near(loc,eps)
        bound=np.sqrt(eps/min(gaps))
        assert dist<=bound+1.e-10
        tv=.5*sum(abs(p-.25) for p in masses)
        assert tv<=np.sqrt(5*eps/ec[4])+1.e-10
        robust.append(dict(angle=theta,energy=eps,mean_distance=dist,bound=bound,TV=tv))
    return dict(common_ground_dimension=4,common_gap=e[4],natural_gap=g,
       maximum_projector_error=max(errs),receiver_probabilities=rec,
       inferred_axis=V[:,0].tolist(),true_axis=truth.tolist(),
       gram_eigenvalues=w.tolist(),approximate=robust)

def traps():
    # The phase on |--> is invisible on the reference AND both singly masked states.
    u=np.eye(4)-2*proj(kron(minus,minus))
    V=np.vstack([np.eye(4),u])/np.sqrt(2)
    H=np.eye(8)-V@V.T
    psi=V@kron(plus,plus)
    A=kron(I,proj(vec(0)),I)
    B=kron(I,I,proj(vec(0)))
    single=[expval(Q@psi,H) for Q in (A,B)]
    near(single)
    joint=expval(A@B@psi,H)
    near(joint,1./16)
    # Different readiness weights, full dimension and common support.
    c=np.array([.5,1.,1.,.5])
    V=np.vstack([np.diag(c),np.diag(np.sqrt(1-c**2))])
    z=V@(1/c)/norm(1/c)
    Hd=np.eye(8)-V@V.T
    Hnat=Hd+kron(proj(vec(0)),I-proj(plus),I)+kron(proj(vec(0)),I,I-proj(plus))
    chk,_=gs(Hnat)
    near(proj(z),proj(chk))
    near(Hd@A@B@z)
    masses=np.sum(abs(z.reshape(2,4))**2,axis=0)
    near(masses,[.4,.1,.1,.4])
    return dict(single=single,joint=joint,biased_masses=masses.tolist())
if __name__=='__main__': print(json.dumps(dict(two=run(),failures=traps()),indent=2))
