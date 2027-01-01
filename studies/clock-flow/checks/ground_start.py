"""Side probabilities, optimal boundaries and invariant joint measurements."""
import numpy as np


def adj(A):
    return A.conj().T


def close(a, b):
    assert np.linalg.norm(a-b) < 2e-9


def random(rng, m, n):
    return rng.normal(size=(m, n))+1j*rng.normal(size=(m, n))


def ortho(rng, m):
    return np.linalg.qr(random(rng, m, m))[0]


def rho(rng, n):
    V = random(rng, n, n)
    return V@adj(V)/np.linalg.norm(V)**2


def mean(W, A):
    val = np.trace(W@A)
    close(val.imag, 0.)
    return val.real


def allowed(rng, levels):
    H = np.zeros((len(levels),)*2, complex)
    for v in np.unique(levels):
        idx = np.flatnonzero(levels == v)
        H[np.ix_(idx, idx)] = ortho(rng, len(idx))
    return H


def test(rng, n, spare):
    k = 2*n+spare
    V = ortho(rng, k)
    X, Y = V[:, :n], V[:, n:2*n]
    B, D = X@adj(X), Y@adj(Y)
    G = (X+Y)@adj(X+Y)/2
    F = 2*G-np.eye(k)
    E = np.eye(k)-G
    close(G@F, G)
    close(F@B@F, D)
    close(B@G@B, B/2)
    close(G@B@G, G/2)
    # Every data matrix can be restored by reprojecting the blank branch.
    M = rho(rng, n)
    W = (X+Y)@M@adj(X+Y)/2
    J = 2*B@W@B
    close(J, X@M@adj(X))
    close(mean(J, G), .5)
    close(2*G@J@G, W)
    for _ in range(8):
        W = rho(rng, k)
        b, d, g = [mean(W, A) for A in (B, D, G)]
        assert (2*g-b-d)**2 <= 4*b*d+1e-10
        assert b <= .5+np.sqrt(g*(1-g))+1e-10
        t = g-(b+d)/2
        W2 = (b*B+d*D+t*(X@adj(Y)+Y@adj(X)))/n
        if spare:
            W2 += (1-b-d)*(np.eye(k)-B-D)/spare
        close(W2.trace(), 1.)
        assert np.linalg.eigvalsh(W2).min() > -1e-10
        for A in (B, D, G):
            close(mean(W, A), mean(W2, A))
    for g in np.linspace(0, 1, 21):
        U = (np.sqrt(g)*(X+Y)+np.sqrt(1-g)*(X-Y))/np.sqrt(2)
        W = U@M@adj(U)
        close(mean(W, G), g)
        close(mean(W, B), .5+np.sqrt(g*(1-g)))
    # Use a mixed four-level apparatus. Its charge can change.
    R = np.column_stack(((X+Y)/np.sqrt(2), (X-Y)/np.sqrt(2), V[:, 2*n:]))
    levels = np.r_[np.zeros(n), np.ones(k-n)]
    close(R@np.diag(levels)@adj(R), E)
    L = np.kron(np.eye(4), R)
    H = np.add.outer(np.array([0, 1, 1, 2]), levels).ravel()
    U = L@allowed(rng, H)@adj(L)
    K = U.reshape(4, k, 4, k)
    q = rng.dirichlet(np.ones(4))
    W = G@W@G+E@W@E
    for j in range(4):
        T = sum(q[i]*adj(K[j, :, i, :])@K[j, :, i, :] for i in range(4))
        close(T@G, G@T)
        close(adj(X)@T@X, adj(Y)@T@Y)
        A = sum(q[i]*K[j, :, i, :]@W@adj(K[j, :, i, :]) for i in range(4))
        if A.trace().real > 1e-12:
            A /= A.trace()
            close(A@G, G@A)
            close(mean(A, B), mean(A, D))
            assert mean(A, B) <= .5+1e-10


if __name__ == "__main__":
    rng = np.random.default_rng(9945)
    for n in (1, 2, 3, 5):
        for spare in (0, 1, 3):
            test(rng, n, spare)
    print("96 feasible triples, 252 optimal blank states, 48 conserved measurement effects")
