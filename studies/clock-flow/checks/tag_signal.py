"""Cross-check joint effects, an independent setting and the no-signalling comparison."""
import numpy as np
from scipy.linalg import block_diag


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-10, atol=2e-10)


def adj(a):
    return a.conj().T


def weight(m):
    return np.vdot(m, m).real


def random_matrix(rng, n, m):
    return rng.normal(size=(n, m)) + 1j*rng.normal(size=(n, m))


def instrument(rng, n, k):
    return np.linalg.qr(random_matrix(rng, k*n, n))[0].reshape(k, n, n)


def question(rng, n):
    x = instrument(rng, n, 1)[0][:, :n//2]
    return x@adj(x)


def direct(p, q, branches):
    i, j = np.eye(len(p)), np.eye(len(q))
    unequal = np.kron(p, (j-q).T) + np.kron(i-p, q.T)
    close(unequal@unequal, unequal)
    f = sum(adj(l)@unequal@l for l in (np.kron(k, j) for k in branches))
    close(f, adj(f))
    lo, hi = np.linalg.eigvalsh(f)[[0, -1]]
    assert -1e-10 <= lo <= hi <= 1 + 1e-10
    return f


def prob(m, p, q, branches):
    return sum(weight(p@k@m - k@m@q) for k in branches)


def run(rng, n, m):
    p, q = question(rng, n), question(rng, m)
    z = random_matrix(rng, n, m)
    z /= np.linalg.norm(z)
    rho = np.outer(z.ravel(), z.conj().ravel())
    settings = [[np.eye(n)], *(instrument(rng, n, k) for k in (1, 2, 4))]
    weights = rng.dirichlet(np.ones(len(settings)))
    # Index the product by system, reference, command. Build one joint effect.
    d = np.eye(len(settings))
    e = [np.diag(v) for v in d]
    full = np.kron(rho, np.diag(weights))
    f = sum(np.kron(direct(p, q, b), c) for b, c in zip(settings, e, strict=True))
    bell = np.eye(n)/np.sqrt(n)
    for b, c, w in zip(settings, e, weights, strict=True):
        flag = np.kron(np.eye(n*m), c)
        close(f@flag, flag@f)
        close(np.trace(full@flag@f), w*prob(z, p, q, b))
        close(prob(bell, p, p, b), sum(weight(p@k-k@p) for k in b)/n)
        close(prob(bell, p, p, b)+prob(bell, np.eye(n)-p, p, b), 1)
        # The marginal on the second register is fixed without sorting.
        close(sum(adj(k@z)@(k@z) for k in b), adj(z)@z)
        # Coherently mixing Kraus labels does not change the sum.
        u = instrument(rng, len(b), 1)[0]
        close(direct(p, q, np.einsum('ij,jkl->ikl', u, b)), direct(p, q, b))


def charged(rng, n):
    h = np.kron(np.diag(np.arange(n)), np.eye(2))
    i = np.eye(2*n)
    a = np.kron(h, i)-np.kron(i, h.T)
    bell = i/np.sqrt(2*n)
    close(a@bell.ravel(), 0)
    for _ in range(3):
        p = block_diag(*(question(rng, 2) for _ in range(n)))
        families = [instrument(rng, 2, 3) for _ in range(n)]
        b = [block_diag(*t) for t in zip(*families, strict=True)]
        f = direct(p, p, b)
        close(a@f, f@a)
    p = np.kron(np.eye(n), np.diag([0., 1.]))
    u = np.kron(np.eye(n), np.eye(2)[::-1])
    close(prob(bell, p, p, [i]), 0)
    close(prob(bell, p, p, [u]), 1)
    close(u@h, h@u)
    close(direct(p, p, [u])+direct(p, p, [i]), np.eye((2*n)**2))


if __name__ == "__main__":
    rng = np.random.default_rng(1726)
    for n in range(2, 8):
        for m in (1, n-1, n, n+1):
            run(rng, n, m)
    for n in range(1, 6):
        charged(rng, n)
    print("24 independent command tables with complex instruments, 15 conserving tests and 5 certain flips")
