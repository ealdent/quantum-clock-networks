"""Solve the two-spin controller and a two-node network with no external field."""
from itertools import product
import numpy as np
from numpy.linalg import eigh, norm
import json
from functools import reduce

I=np.eye(2); X=I[::-1]; Z=np.diag([1.,-1.])
def kron(*a): return reduce(np.kron,a)
def op(A,i,n=4): return kron(*(A if j==i else I for j in range(n)))
def project(v): return np.outer(v,v.conj())
def check():
    d=np.array([.73,1.2]); h=np.array([.83,1.41])
    U=np.diag([1.,1.,1.,np.exp(1j*1.26)])
    cov=kron(U,np.eye(4))
    err=[]; data=[]
    for eta in [.001,.02,.2,1.,5.]:
        H=sum(-d[i]*op(X,i)-eta*op(X,i+2)-h[i]*op(Z,i)@op(Z,i+2) for i in range(2))
        M=cov@H@cov.conj().T
        E,W=eigh(M)
        t=np.hypot(d+eta,h)
        g=t-np.hypot(d-eta,h)
        assert abs(E[0]+sum(t))<1.e-11 and abs(E[1]-E[0]-min(g))<1.e-11
        v=W[:,0].reshape(4,4)
        q=h/t
        cond=[]
        for c,z in enumerate(product([1,-1],repeat=2)):
            assert abs(norm(v[:,c])**2-.25)<1.e-12
            field=d*h/(d+eta)
            A=sum(-d[i]*op(X,i,2) for i in range(2))
            R=U@A@U.conj().T-sum(z[i]*field[i]*op(Z,i,2) for i in range(2))
            e,B=eigh(R)
            err.append(float(norm(project(B[:,0])-project(2*v[:,c]))))
            cond.append(float(np.vdot(2*v[:,c],op(Z,0,2)@(2*v[:,c])).real))
        assert norm(np.array(cond)-np.array([1,1,-1,-1])*q[0])<1.e-11
        data.append(dict(eta=eta,gap_one=g[0],choice_response=q[0],
                    probability_error=(h[0]/np.hypot(d[0],h[0])-q[0])/2))
    assert max(err)<1.e-11
    return dict(max_projector_error=max(err),first_pair=data)
if __name__=='__main__': print(json.dumps(check(),indent=2))
