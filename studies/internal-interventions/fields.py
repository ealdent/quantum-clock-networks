"""Field-only source response, blind single-spin axis search and failure cases."""
import json
from functools import reduce
from itertools import product
import numpy as np
from scipy.linalg import expm
from numpy.linalg import eigh,norm

I=np.eye(2); X=np.array([[0,1],[1,0]])
Z=np.diag([1.,-1.]); Y=1j*X@Z
sigma=(X,Y,Z)
n=5
U=np.eye(2**n)
def kron(*a): return reduce(np.kron,a)
def local(m,i): return kron(*(m if k==i else I for k in range(n)))
def signs(i): return local(Z,i)
def mean(v,A): return float(np.real(np.vdot(v,A@v)))
def maskval(A,k): return reduce(lambda a,b:a@b,(A[i] for i in range(n) if k>>i&1),U)
def coefficients(v,q):
    out=v.copy()
    for i in range(n):
        out=(np.sqrt(q[i])*(U+signs(i))+np.sqrt(1-q[i])*(U-signs(i)))@out/np.sqrt(2)
    return out
def test():
    angles=[.43,1.4,.9,-.7,1.9]
    scale=np.array([.7,.9,1.13,1.03,1.27])
    phi=np.array([sum(angles[i]*x[i]*x[(i+1)%n] for i in range(n))
        for x in product((0,1),repeat=n)])
    A=np.diag(np.exp(1j*phi))
    H=sum(scale[i]*A@(U-local(X,i))@A.conj().T for i in range(n))
    rotations=[expm(1j*(.29*X+(i+.2)*.14*Y+.09*Z)) for i in range(n)]
    B=kron(*rotations)
    M=B@H@B.conj().T
    E,V=eigh(M)
    v=V[:,0]
    candidates=[]
    for i in range(n):
        row=[]
        u=np.stack([local(s,i)@v for s in sigma],axis=1)
        for e in E[1:]:
            J=(M-e*U)@u
            vals,ws=eigh((J.conj().T@J).real)
            if vals[0]<1.e-10:
                op=sum(c*s for c,s in zip(ws[:,0],sigma))
                expected=rotations[i]@Z@rotations[i].conj().T
                assert min(norm(op+expected),norm(op-expected))<1.e-8
                row.append(float(e))
        assert len(row)==1 and abs(row[0]-2*scale[i])<1.e-10
        candidates.append(row[0])
    psi=B.conj().T@v
    S=[signs(i) for i in range(n)]
    defects=[]
    for k in range(2**n):
        a=maskval(S,k)@psi
        defects.append(norm(H@a-sum(2*scale[i] for i in range(n) if k>>i&1)*a))
    assert max(defects)<1.e-11
    err=[]
    for h in [np.array([.27,0.,0.,0.,0.]),np.array([-.21,.98,1.25,-.9,.13]),np.array([3.,.1,-.01,.2,2.3])]:
        t=np.sqrt(scale**2+h**2)
        r=(1+h/t)/2
        f=H-sum(h[i]*S[i] for i in range(n))
        e,W=eigh(f); y=W[:,0]; z=coefficients(psi,r)
        assert abs(e[0]-sum(scale-t))<1.e-11
        err.append(norm(np.outer(y,y.conj())-np.outer(z,z.conj())))
    assert max(err)<1.e-10
    states=[(U+sign*S[0])@psi/np.sqrt(2) for sign in (1,-1)]
    diffs=[(mean(states[0],local(a,1))-mean(states[1],local(a,1)))/2 for a in sigma]
    predicted=abs(np.sin(angles[0]/2)*np.cos(angles[1]/2))
    assert abs(norm(diffs)-predicted)<1.e-10
    # An interaction on the joint excitation is invisible on single excitations.
    J=(U-local(X,0))@(U-local(X,1))/4
    alt=H+.8*A@J@A.conj().T
    defects2=[norm((alt-H)@maskval(S,k)@psi) for k in [1,2,3]]
    assert norm(np.array(defects2)-[0,0,.8])<1.e-10
    return dict(inferred_gaps=candidates,max_mask_residual=max(defects),max_projector_error=max(err),
      receiver_trace_distance=predicted,added_joint_penalty_residuals=defects2)
if __name__=='__main__': print(json.dumps(test(),indent=2))
