"""Compare a resident's whole coherent output with operations on an inaccessible system."""
from itertools import product

import numpy as np
from scipy.linalg import block_diag


def adj(x):
    return x.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2e-10, atol=2e-10)


def iso(rng, n, m):
    return np.linalg.qr(rng.normal(size=(n, m)) + 1j*rng.normal(size=(n, m)))[0]


def resident(s, j):
    n = len(s)//j
    return np.einsum('iklk->il', s.reshape(n, j, n, j))


def compare(k, t, s, u, c):
    n, j = len(u), len(c)
    r = resident(s, j)
    ii, jj = np.eye(n), np.eye(j)
    actual = np.vstack([k @ u, t])/np.sqrt(2)
    opposite = np.vstack([-k @ u, t])/np.sqrt(2)
    hidden = np.vstack([np.kron(k, c), np.kron(t, jj)])/np.sqrt(2)
    y = resident(hidden @ s @ adj(hidden), j)
    p = opposite @ adj(opposite)
    close(p @ p, p)
    close(p @ actual, 0.)
    e = np.trace(p @ y)
    a = np.kron(u, jj) - np.kron(ii, c)
    close(e, np.trace(a @ s @ adj(a))/4)
    close(np.trace(y), 1.)
    if abs(e) < 1e-12:
        close(y, actual @ r @ adj(actual))
    return e.real


def experiment():
    rng = np.random.default_rng(705291)
    count = 0
    for n, j in ((2, 3), (3, 2), (4, 4), (5, 3)):
        k, t = (iso(rng, 2*n, n) for _ in range(2))
        for _ in range(8):
            a = iso(rng, n*j, j)
            s = a @ adj(a)/j
            compare(k, t, s, iso(rng, n, n), iso(rng, j, j))
        # Degenerate subspace and, for n>2, an unoccupied complement.
        q = iso(rng, n, n)
        m = q[:, :2] @ adj(q[:, :2])/np.sqrt(2)
        s = np.outer(m.ravel(), m.ravel().conj())
        u, v = [q @ block_diag(x, np.eye(n-2)) @ adj(q)
                for x in (np.diag([1., -1.]), np.array([[0., 1.], [1., 0.]]))]
        close(compare(k, t, s, u @ v, u.T @ v.T), 1.)
        for length in range(6):
            for w in product([u, v], repeat=length):
                a, b = np.eye(n), np.eye(n)
                for x in w:
                    a, b = a @ x, b @ x.T
                close(compare(k, t, s, a, a.T), 0.)
                close(compare(k, t, s, b.T, b), 0.)
                count += 1
    print(f"{count} products, 32 mixed extensions and certain rejection for all four clock embeddings")


if __name__ == "__main__":
    experiment()
