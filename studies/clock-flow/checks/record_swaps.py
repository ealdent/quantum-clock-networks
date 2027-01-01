"""Two conserving swaps, their binary pointers and separable half-scale realizations."""
import numpy as np
from joint_current import close, dagger, project, edges, limit, state


def meter(u, e):
    n = len(e)
    S = np.zeros((n*n, n*n), complex)
    for i, v in enumerate(u):
        for j, w in enumerate(u):
            S[j*n+i, i*n+j] = v.conjugate()*w
    I = np.eye(n*n)
    close(S, dagger(S))
    close(S@S, I)
    M, N = (I+S)/2, (I-S)/2
    # Both pointer levels have the same energy. First block starts occupied.
    U = np.block([[M, N], [N, M]])
    close(U@dagger(U), np.eye(2*n*n))
    H = np.kron(np.eye(2), np.diag(np.add.outer(e, e).ravel()))
    close(H@U, U@H)
    return S, U


def read(W, u, e):
    S, U = meter(u, e)
    out = U@np.kron(np.diag([1., 0.]), W)@dagger(U)
    a, b = np.diag(out).reshape(2, -1).sum(axis=1)
    close(a+b, 1.)
    close(a-b, np.trace(W@S))
    return (a-b).real


def product_mix(p, B):
    budget = p-abs(B).sum(axis=1)
    assert min(budget) >= -1e-9
    W = np.zeros((len(p)**2,)*2, complex)
    I = np.eye(len(p))
    for i in range(len(p)):
        W += budget[i]*project(np.kron(I[i], I[i]))
        for j in range(i):
            for z in (1, -1, 1j, -1j):
                x = (I[i]+z*I[j])/np.sqrt(2)
                y = (I[i]+1j*np.sign(B[i, j])*z*I[j])/np.sqrt(2)
                W += abs(B[i, j])/2*project(np.kron(x, y))
    return W


def ppt_min(W, n):
    return np.linalg.eigvalsh(W.reshape((n,)*4).transpose(0, 3, 2, 1).reshape(W.shape))[0]


def check(p, e):
    tau, R = limit(p, edges(p, e))
    n = len(p)
    A = state(p, R)
    W = product_mix(p, R/2)
    close(W, state(p, R/2))
    assert ppt_min(W, n) > -1e-8
    if n != 3:
        return
    delta = tau*p@(np.roll(e, -1)-np.roll(e, 1))
    v = np.exp(2j*np.pi*np.arange(n)/3)
    for scale, B in ((1., A), (.5, W)):
        x, y = read(B, v.conj(), e), read(B, v, e)
        close(x-y, np.sqrt(3)*scale*delta)
        if min(x, y) < -1e-7:
            assert ppt_min(B, n) < 0
        if scale == .5:
            assert min(x, y) >= -1e-9


if __name__ == "__main__":
    rng = np.random.default_rng(70215)
    for n in (3, 4, 5, 7):
        for _ in range(16):
            p = rng.uniform(.05, 1., n)
            check(p/p.sum(), rng.normal(size=n))
    check(np.array([4, 7, 9])/20, np.array([0., -1., 5.]))
    p = np.array([0., .5, .5])
    E = np.array([0., -1., 1.])
    check(p, E)
    t, R = limit(p, edges(p, E))
    close(t, 1.)
    for w in (.3, .5, .501, .75, 1.):
        close(ppt_min(state(p, w*R), 3), min(0., .5-w))
    print("66 product mixtures, 72 binary conserving meters and the sharp half-scale boundary")
