"""Recover channels from stationary projections in unknown register bases."""
import numpy as np


def adj(x):
    return x.conj().T


def close(a, b):
    assert np.linalg.norm(a-b) < 1e-9


def gaussian(rng, m, n):
    return rng.normal(size=(m, n))+1j*rng.normal(size=(m, n))


def frame(rng, m, n):
    return np.linalg.qr(gaussian(rng, m, n))[0]


def graph(K):
    n = K.shape[1]
    X = np.vstack([np.eye(n), np.zeros((len(K)*n, n))])
    Y = np.vstack([np.zeros((n, n)), *K])
    close(adj(Y)@Y, np.eye(n))
    G = (X+Y)@adj(X+Y)/2
    close(G@G, G)
    close(G.trace(), n)
    return G, X, Y


def marked(K):
    return np.array([np.kron(np.outer(np.eye(2)[1-b], np.eye(2)[b]), A)
                     for b in range(2) for A in K])


def extract(W, n):
    m = len(W)//n
    eig, U = np.linalg.eigh(np.trace(W.reshape(m, n, m, n), axis1=1, axis2=3))
    close(eig[-1], .5)
    assert eig[-2] < .5-1e-7
    X = np.kron(U[:, -1:], np.eye(n))
    G = n*W
    close(adj(X)@G@X, .5*np.eye(n))
    Y = (2*G-np.eye(len(G)))@X
    close(adj(Y)@Y, np.eye(n))
    close((X+Y)@adj(X+Y)/2, G)
    return X, Y.reshape(m, n, n)


def drop(M):
    n = len(M)//2
    return M[:n, :n]+M[n:, n:]


def run(K, M):
    return sum(A@M@adj(A) for A in K)


def test(rng, K):
    n = K.shape[1]
    G, X, Y = graph(marked(K))
    F = 2*G-np.eye(len(G))
    close(F@X, Y)
    close(F@G, G)
    close(F@F, np.eye(len(G)))
    m = 1+2*len(K)
    U = np.kron(frame(rng, m, m), np.eye(2*n))
    Z, B = extract(U@G@adj(U)/(2*n), 2*n)
    close(Z@adj(Z), U@X@adj(X)@adj(U))
    # An arbitrary input, including coherences across the two neutral levels.
    M = gaussian(rng, 2*n, 2*n)
    close(drop(run(B, M)), run(K, drop(M)))


def charged(rng, n):
    # A family of measured transitions with charge-changing and neutral branches.
    w = rng.dirichlet(np.ones(n), n).T
    K = np.array([np.sqrt(w[i, j])*np.outer(a, b)
                  for i, a in enumerate(np.eye(n)) for j, b in enumerate(np.eye(n))])
    e = np.arange(n)
    f = np.subtract.outer(-e, -e).ravel()
    G, _, _ = graph(marked(K))
    C = np.diag(np.add.outer(np.r_[0, f, f], np.tile(e, 2)).ravel())
    close(C@G, G@C)
    assert np.linalg.norm(G@np.diag(np.tile(e, 2+4*n*n))-
                          np.diag(np.tile(e, 2+4*n*n))@G) > .001


if __name__ == "__main__":
    rng = np.random.default_rng(229882)
    for n in (1, 2, 3, 4):
        for k in (1, 2, 4):
            for _ in range(5):
                test(rng, frame(rng, n*k, n).reshape(k, n, n))
    for n in (2, 3, 4):
        charged(rng, n)
    # For a single traceless unitary both register rays tie. For identity
    # the maximum is instead a coherent superposition of the two.
    for A, eig in [(np.diag([1, -1]), [.5, .5]), (np.eye(2), [0, 1])]:
        G, _, _ = graph(np.array([A]))
        W = np.trace(G.reshape(2, 2, 2, 2), axis1=1, axis2=3)/2
        close(np.linalg.eigvalsh(W), eig)
    print("60 random register rotations and channels, 3 charged models, 2 failed blank tests")
