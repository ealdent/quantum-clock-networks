"""Bell-label order extraction and linear quantum rigidity. Synthetic checks only."""
from itertools import product, permutations
import numpy as np


def bell_laws():
    # Three laboratories, one Bell digit per directed edge. Exact integer
    # counts, including a noisy link with weights (9,1,1,1).
    edges = list(permutations(range(3), 2))
    idx = edges.index
    orders = list(permutations(range(3)))
    labels = np.array(list(product(range(4), repeat=6)))
    sink_free = np.array([any(row) and
        {b for (a,b), x in zip(edges,row) if x} <=
        {a for (a,b), x in zip(edges,row) if x} for row in labels])
    for weights in [[1,0,0,0],[9,1,1,1]]:
        K = sum(weights)
        p = sum(np.prod(np.array(weights)[labels[:, [idx(e) for e in edges
                    if order.index(e[0]) < order.index(e[1])]]], axis=1) for order in orders)
        total = 6*(4*K)**3
        assert p.sum()==total
        # All nonidentity Bell characters are traceless at both ends.
        coeff = p.copy()
        for b in range(12):
            M = coeff.reshape(-1, 2, 1<<b)
            u,v = M[:,0].copy(),M[:,1].copy()
            M[:,0],M[:,1] = u+v,u-v
        assert coeff[0]==total and np.all(coeff[sink_free]==0)
        def arrow(i,j):
            return (labels[:,idx((i,j))]==0)&(labels[:,idx((j,i))]!=0)
        def centered(i,j):
            return np.where(labels[:,idx((i,j))]==0,3,-1)*(labels[:,idx((j,i))]!=0)
        for i,j,k in orders:
            assert p @ (centered(i,j)*centered(j,k)*centered(k,i)) == 0
            assert 4*K*(p @ (arrow(i,j)&arrow(j,k)&arrow(k,i))) <= 3*(K-weights[0])*total
        win = [p @ (arrow(i,j)&arrow(j,k)&arrow(i,k)) for i,j,k in orders]
        # Noisy forward links can lose to the random reverse link.
        a,b=3*weights[0],sum(weights[1:])
        assert len(set(win))==1 and sum(win)==6*(a**3+2*a*a*b+2*a*b*b+b**3)
        assert 4*K*sum(win) >= 4*K*6*(3*K)**3 - 12*b*total
        print('Bell digits',weights,'tested',sink_free.sum(),'zero coefficients, total order fraction',sum(win)/total)
    # Exact worst-case connection weights across a pair split.
    for N in range(1,7):
        h=4.**(-N)
        seen=np.array(list(product(range(4),repeat=N)))
        for k in range(N+1):
            r=np.count_nonzero(np.all(seen[:,k:]==0,axis=1))
            a=(r-1)*h/2
            assert 4*a*(a+h)==(16**k-1)*h*h


def rigidity(d):
    # Basis for all matrices on a single directed link. Project off the
    # spectator subspace. The mixed-output map must vanish on a valid pair.
    D=d*d
    b=np.eye(d).reshape(-1)/np.sqrt(d)
    P=np.outer(b,b)
    Q=np.eye(D)-P
    E=np.eye(D**2).reshape(-1,D,D)
    S=np.array([np.kron(np.eye(d),x) for x in np.eye(D).reshape(D,d,d)])
    def R(x):
        a=np.einsum('aiaj->ij',(Q@x@Q).reshape((d,)*4))/d
        return np.kron(np.eye(d),(a-np.trace(a)*np.eye(d)/(d*(d*d-1)))/(1-2/d**2))
    assert np.allclose([R(x) for x in S],S)
    assert np.allclose([R(x) for x in E],[R(Q@x@Q) for x in E])
    # Restrict arbitrary H to ran(I-Q⊗Q). Check exact dimension numerically.
    e=np.linalg.eigh(Q)[1].T
    B=[np.kron(u,v) for i,u in enumerate(e) for j,v in enumerate(e) if i*j==0]
    L=S.reshape(D,-1)
    proj=np.eye(D**2)-L.T@L/d
    def mixed(u,v):
        mat=np.outer(u,v).reshape((D,)*4).transpose(0,2,1,3).reshape((D*D,)*2)
        return (proj@mat@proj).ravel()
    K=np.array([mixed(u,v) for u in B for v in B])
    dim=len(K)-np.linalg.matrix_rank(K,tol=1e-9)
    assert dim==2*d*d
    print('Bell link dimension',d,'supported mixed-output kernel dimension',dim)
bell_laws()
for d in [2,3]:
    rigidity(d)
