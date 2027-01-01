"""Distance, gap, nested detector weights and their stability.

Construct one law by spectral interpolation, then forget the interpolation
data when testing it. Work directly with two orthogonal detector matrices.
"""
import numpy as np
from numpy.polynomial.chebyshev import chebvander
from scipy.linalg import block_diag

from resonance import close


def adj(x):
    return x.conj().T


def gram(x):
    return adj(x) @ x


def psd(x):
    close(x, adj(x))
    assert np.linalg.eigvalsh(x)[0] > -2.e-9


def unitary(rng, n):
    return np.linalg.qr(rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n)))[0]


def wave(n, t):
    return np.cosh(n*np.arccosh(t))


def fraction(m, k, t, a):
    c = a*wave(k,t)*wave(m,t)
    return c/(c+(1-a)*wave(m-k,t))


def path(d,t,a,perturb=0.):
    """Recover a Jacobi matrix from the actual spectral amplitudes."""
    m = d-1
    x = np.cos(np.arange(m+1)*np.pi/m)
    weights = []
    for i, y in enumerate(x):
        z = np.delete(x,i)
        weights.append((-1)**i * np.prod((t-z)/(y-z)))
    c = wave(m,t)
    close(sum(weights),c)
    assert min(weights) > 0
    amp = np.sqrt(weights)/np.sqrt(c)
    # Shift two weights keeping both the band and the first reading fixed.
    p, q = amp[:2].copy()
    amp[:2] = (np.cos(perturb)*p - np.sin(perturb)*q,
               np.sin(perturb)*p + np.cos(perturb)*q)
    left = np.r_[np.sqrt(a), np.sqrt(1-a)*amp]
    grid = np.r_[t,x]
    stages = np.linalg.qr(left[:,None]*chebvander(grid,d))[0]
    stages *= np.sign(stages[0])
    T = stages.T @ (grid[:,None]*stages)
    w = stages[0]
    close(gram(stages),np.eye(d+1))
    close(T @ w,t*w)
    close(np.triu(T,2),0.)
    assert min(np.diag(T,1)) > 0. and min(w)>0.
    close(np.linalg.eigvalsh(t*np.eye(d+1)-T),t-grid)
    if perturb == 0.:
        close(w[-1]**2,(1-a)/(1-a+c*c*a))
        close(np.cumsum(w**2)[:-1],[fraction(m,k,t,a) for k in range(m+1)])
        right = np.r_[np.sqrt(w[-1]**2),-np.sqrt(1-w[-1]**2)*(-1.)**np.arange(m+1)*amp]
        close(stages[:,-1],right)
    return T,w


def evaluate(d,t,T,W,A,B,regions):
    """All inequalities are operator inequalities over arbitrary inputs."""
    r = W.shape[1]
    n = T.shape[0]
    unit = np.eye(r)
    m = d-1
    c = wave(m,t)
    close(T,adj(T))
    close(gram(W),unit)
    close(T @ W,t*W)
    close(gram(A),A)
    close(gram(B),B)
    close(B @ A,0.)
    ev,vec = np.linalg.eigh(T)
    assert max(abs(ev[:-r])) <= 1.+2.e-11
    close(ev[-r:],t)
    U = vec[:,:-r]
    M,N = gram(A@W),gram(B@W)
    D = unit+(c*c-1)*M
    V = c*np.linalg.inv(D)
    F = (unit-M) @ np.linalg.inv(D)
    gap = F-N
    psd(gap)
    C = [np.eye(n),T]
    for _ in range(2,m+1):
        C.append(2*T@C[-1]-C[-2])
    for z in C:
        close(B @ z @ A,0.)
    J = A@W@V
    R = W-C[m]@J-B@W
    Z = adj(U)@J
    spread = 1.-np.cos(m*np.arccos(np.clip(ev[:-r],-1.,1.)))**2
    close(gap,gram(R)+adj(Z)@(spread[:,None]*Z))
    close(adj(W)@R,gap)
    for k,Q in enumerate(regions):
        l = m-k
        ck,cl = wave(k,t),wave(l,t)
        close(Q @ C[k] @ A,C[k]@A)
        close(Q @ C[l] @ B,0.)
        target = ck*M@V + cl*F
        diff = C[k]@J + C[l]@B@W - W@target
        tight = gap + (cl**2-1)*gram(gap)
        psd(tight-gram(diff))
        psd(gram(diff)-gram(ck*M@V-gram(Q@W)@target))
        psd(cl**2*gap-tight)
        if np.linalg.norm(gap) < 1.e-11:
            close(diff,0.)
            close(gram(Q@W),ck*M@V@np.linalg.inv(target))
    return M,N


def hidden(rng,d,t,p,mode):
    """Rotate in each shell. Include an extra band of out-of-path states."""
    r = len(p)
    cases = [path(d,t,a) for a in p]
    n = (d+2)*r
    T = np.zeros((n,n),complex)
    W = np.zeros((n,r),complex)
    for i,(Ti,wi) in enumerate(cases):
        T[i:-r:r,i:-r:r] = Ti
        W[i:-r:r,i] = wi
    T[-r:,-r:] = np.diag(rng.uniform(-1,1,r))
    A = np.eye(n)[:,:r]
    last = np.eye(n)[:,d*r:-r]
    dark = np.eye(n)[:,-r:]
    if mode == 'sharp':
        b = last
    else:
        U = unitary(rng,r)
        z = rng.uniform(.1,.8,r) if mode == 'mixed' else np.arange(r)/max(1,r-1)
        b = last @ U*np.sqrt(z) + dark*np.sqrt(1-z)
    # Rotating hides the individual lines and the added dark subspace.
    L = block_diag(*(unitary(rng,r) for _ in range(d)),unitary(rng,2*r))
    masks = [np.diag((np.arange(n)<(i+1)*r).astype(float)) for i in range(d)]
    M,N = evaluate(d,t,L@T@adj(L),L@W@unitary(rng,r),L@A@adj(L@A),L@b@adj(L@b),masks)
    if mode != 'sharp':
        assert np.linalg.norm(M@N-N@M)>1.e-7
    return np.trace(M).real/r,np.trace(N).real/r


def test():
    rng = np.random.default_rng(116048)
    n = 0
    for d in range(2,13):
        for t in (1.0001,1.02,1.1):
            for a in (.01,.19,.5,.88,.99):
                T,W = path(d,t,a)
                A = np.diag([1.]+d*[0.])
                B = A[::-1,::-1]
                masks = [np.diag((np.arange(d+1)<=i).astype(float)) for i in range(d)]
                evaluate(d,t,T,W[:,None],A,B,masks)
                n += 1
    print(f"PASS {n} optimal Jacobi laws, every cut probability and both endpoint vectors")
    n = 0
    for d in (2,3,4,6,8,10):
        for t in (1.004,1.035,1.09):
            for mode in ('sharp','mixed','singular'):
                a,b = hidden(rng,d,t,[.05,.33,.86],mode)
                if mode == 'sharp':
                    # Both trace averages together can violate the scalar formula.
                    assert b>(1-a)/(1-a+wave(d-1,t)**2*a)
                n += 1
    print(f"PASS {n} hidden laws, operator shortfall identity, noncommuting and singular effects")
    d,t,a = 6,1.09,.21
    T,W = path(d,t,a)
    base = np.cumsum(W**2)
    ratios = []
    for eps in .02*.5**np.arange(9):
        T,w = path(d,t,a,eps)
        A = np.diag([1.]+d*[0.])
        masks = [np.diag((np.arange(d+1)<=i).astype(float)) for i in range(d)]
        evaluate(d,t,T,w[:,None],A,A[::-1,::-1],masks)
        delta = W[-1]**2 - w[-1]**2
        ratios.append(abs(base[1]-sum(w[:2]**2))/np.sqrt(delta))
    assert .01<min(ratios) and max(ratios)/min(ratios)<1.2
    print("PASS 9 fixed-band perturbations with square-root scaling of cut error")


if __name__ == "__main__":
    test()
