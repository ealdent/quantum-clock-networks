"""Build local positive projectors from noisy response factors.
The code explicitly diagonalizes a model with 2 controllers, 2 binary
activation flags, 2 records and a hidden bit. All three policies are present.
"""
import numpy as np
import json
from itertools import product
from numpy.linalg import eigh, norm

grid=(3,3,2,2,2,2,2)
space=np.array(list(product(*(range(d) for d in grid))))
eps=1/6
activation=3/4

def weight(x,cycle):
    a,b,g,e,f,u,v=x
    rel=([v,u] if cycle and g else ([v,0] if g else [0,u]))
    w=1/2
    for s,l,r,t in zip([a,b],[e,f],[u,v],rel):
        w*=activation if l else (1-activation)
        target=int(l and (s==1 or (s==2 and t)))
        w*=1-eps if target==r else eps
    return w

def projector(weights,j):
    parts={}
    for k,x in enumerate(space):
        key=tuple(np.delete(x,j))
        parts.setdefault(key,[]).append(k)
    H=np.eye(len(space))
    for block in parts.values():
        v=np.sqrt(weights[block])
        H[np.ix_(block,block)]-=np.outer(v,v)/(v@v)
    assert norm(H@H-H)<1.e-12
    return H

def pin(i,mode):
    P=np.eye(3)
    if mode is None: P-=np.ones((3,3))/3
    else: P[mode,mode]=0
    basis=[np.eye(d) for d in grid]
    basis[i]=P
    basis[3+i]=np.diag([1,0])
    return np_kron(basis)

def np_kron(mats):
    z=np.array([1.])
    for m in mats: z=np.kron(z,m)
    return z

def solve(H):
    e,V=eigh(H)
    assert abs(e[0])<1.e-12 and e[1]>1.e-6
    return V[:,0],float(e[1])

def check(cycle=False):
    w=np.array([weight(x,cycle) for x in space])
    C=sum(projector(w,i) for i in range(2,7))
    e,K=eigh(C)
    assert norm(e[:9])<1.e-12 and e[9]>1.e-6
    K=K[:,:9]
    psi,gap=solve(C+pin(0,None)+pin(1,None))
    assert abs(abs(psi@np.sqrt(w/sum(w)))-1)<1.e-12
    readiness=K.T@np.diag(space[:,3]==0)@K
    defect=norm(readiness-np.eye(9)/4)
    assert (defect>1.e-5)==cycle
    p=np.zeros((3,3)); out=p.copy()
    for a,b in product(range(3),repeat=2):
        mask=(space[:,0]==a)&(space[:,1]==b)
        v,_=solve(C+pin(0,a)+pin(1,b))
        p[a,b]=sum(psi[mask]**2)
        assert abs(abs(v@(mask*psi))/np.sqrt(p[a,b])-1.)<1.e-12
        out[a,b]=(v*v)@space[:,6]
    D=p[2,2]/p[0,0]-1
    assert abs(D-(.125 if cycle else 0))<1.e-12
    if not cycle:
        assert norm(p-1/9)<1.e-12
        assert abs(out[1,2]-out[0,2]-.125)<1.e-12
    return dict(dim=len(psi),sources=len(p.flat),gap=gap,calibration_error=defect,
                relative_excess=D,probabilities=p.round(8).tolist(),
                B_response_given_relay=float(out[1,2]-out[0,2]))
if __name__=='__main__':
    print(json.dumps(dict(opposite=check(False),half_cyclic=check(True)),indent=2))
