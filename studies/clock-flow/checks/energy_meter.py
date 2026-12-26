"""Equipment with stationary input, definite transfers and resolved outcomes."""
import numpy as np


def close(x, y):
    assert np.linalg.norm(x-y) < 2e-9


def adj(x):
    return x.conj().T


def random_unitary(n, rng):
    return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]


def random_density(n, rng):
    A = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    return A@adj(A)/np.linalg.norm(A)**2


def device(e, f, rng):
    charge = np.add.outer(f, e).ravel()
    U = np.zeros((len(charge),)*2, complex)
    for k in np.unique(charge):
        w = np.flatnonzero(charge == k)
        U[np.ix_(w, w)] = random_unitary(len(w), rng)
    close(adj(U)@U, np.eye(len(charge)))
    close(U@np.diag(charge), np.diag(charge)@U)
    return U


def report(U, q, tag, M, outcomes):
    n = len(M)
    joint = U@np.kron(np.diag(q), M)@adj(U)
    blocks = joint.reshape(len(q), n, len(q), n)
    return np.array([sum((blocks[i, :, i, :] for i, label in enumerate(tag) if label == s),
                         start=np.zeros_like(M)) for s in outcomes])


def reconstruct(D, e, outcomes):
    # Diagonalize each allowed Choi block independently. A fresh basis
    # and a fresh set of hidden labels need not match the initial one.
    n = len(e)
    cost = np.subtract.outer(e, e).ravel()
    K, tag, f = [], [0], [0]
    for s in outcomes:
        close(D[s], adj(D[s]))
        close(D[s]*(cost[:, None] != cost), np.zeros_like(D[s]))
        for d in np.unique(cost):
            w = np.flatnonzero(cost == d)
            p, V = np.linalg.eigh(D[s][np.ix_(w, w)])
            assert min(p) >= -1e-10
            for a, v in zip(p, V.T, strict=True):
                if a < 1e-12:
                    continue
                z = np.zeros(n*n, complex)
                z[w] = np.sqrt(a)*v
                K.append(z.reshape(n, n).T)
                tag.append(s)
                f.append(d)
    X = np.vstack([np.eye(n), np.zeros((len(K)*n, n))])
    Y = np.vstack([np.zeros((n, n)), *K])
    close(adj(Y)@Y, np.eye(n))
    U = np.eye(len(X))-(X-Y)@adj(X-Y)
    close(U, adj(U))
    close(U@U, np.eye(len(X)))
    close(U@X, Y)
    C = np.diag(np.add.outer(f, e).ravel())
    close(C@U, U@C)
    return U, np.eye(len(tag))[0], tag


def check(e, f, rng):
    n, m = len(e), len(f)
    U = device(e, f, rng)
    tag = rng.integers(0, 3, m)
    q = rng.uniform(.05, 1., m)
    q /= q.sum()
    outcomes = range(3)
    D = np.zeros((3, n*n, n*n), complex)
    for i in range(m):
        for j in range(m):
            K = U.reshape(m, n, m, n)[i, :, j, :]*np.sqrt(q[j])
            z = K.T.ravel()
            D[tag[i]] += np.outer(z, z.conj())
    V, blank, labels = reconstruct(D, e, outcomes)
    for M in (random_density(n, rng), np.diag(rng.dirichlet(np.ones(n)))):
        first = report(U, q, tag, M, outcomes)
        second = report(V, blank, labels, M, outcomes)
        close(first, second)
        for s in outcomes:
            B = D[s].reshape(n, n, n, n)
            effect = np.trace(B, axis1=1, axis2=3).T
            close(np.diag(e)@effect, effect@np.diag(e))
            close(np.trace(M@effect), first[s].trace())
            close(np.einsum("iajb,ij->ab", B, M), first[s])
            if np.all(M == np.diag(M.diagonal())):
                close(np.diag(e)@first[s], first[s]@np.diag(e))


if __name__ == "__main__":
    rng = np.random.default_rng(18762)
    for n in (2, 3, 4, 5):
        for _ in range(8):
            check(rng.integers(-2, 3, n), rng.integers(-2, 3, 5), rng)
    print("32 stationary devices, 32 reversible blank dilations, 192 branch comparisons")
