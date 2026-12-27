"""Two coexisting records. Check swaps, support, and correlated inputs."""
from itertools import product

import numpy as np


def adj(a):
    return a.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, atol=2e-10, rtol=2e-10)


def prob(r, e):
    return np.einsum("ij,ji->", r, e).real


def gates(d, n):
    # Ordering is (label, system) for the block layout used below.
    cells = list(product(range(n), range(d), range(n), range(d)))
    m = len(cells)
    s, t = np.zeros((m, m)), np.zeros((m, m))
    for row, (a, i, b, j) in enumerate(cells):
        if a != b:
            s[row, cells.index((a, j, b, i))] = 1
            t[row, cells.index((b, j, a, i))] = 1
    close(s @ t, t @ s)
    for g in (s, t):
        close(g.T, g)
        close(g @ g @ g, g)
    return (np.eye(m)+s)/2, (np.eye(m)+t)/2


def check(k, r, h):
    n, d = len(k), len(r)
    v = np.vstack(k)
    x = v @ r @ adj(v)
    s, t = gates(d, n)
    views = x.reshape(n, d, n, d)
    mem = phase = 0.
    for a in range(n):
        for b in range(n):
            if a != b:
                mem += prob(views[a, :, a, :], views[b, :, b, :])
                phase += np.linalg.norm(views[a, :, b, :])**2
    double = np.kron(x, x)
    close(2*prob(double, s)-1, mem)
    close(2*prob(double, t)-1, phase)
    g = np.kron(np.eye(n), h)
    q = np.kron(g, np.eye(n*d))+np.kron(np.eye(n*d), g)
    for f in [s, t, double]:
        close(f @ q, q @ f)
    return x, s, t


def experiment():
    p = np.diag([1., 0.])
    q = np.ones((2, 2))/2
    eye = np.eye(2)
    k = [b @ a for a in (q, eye-q) for b in (p, eye-p)]
    x, s, t = check(k, eye/2, 0*p)
    v = np.vstack(k)
    same = sum(np.kron(v @ r @ adj(v), v @ r @ adj(v)) for r in (q, eye-q))/2
    close(np.trace(same.reshape(8, 8, 8, 8), axis1=1, axis2=3), x)
    close(np.trace(same.reshape(8, 8, 8, 8), axis1=0, axis2=2), x)
    close(prob(same, s), .5)
    close(prob(np.kron(x, x), s), .625)
    close(prob(np.kron(x, x), t), .625)
    k = [p, np.array([[0., 1.], [0., 0.]])]
    x, s, t = check(k, eye/2, 0*p)
    close(prob(np.kron(x, x), s), .75)
    close(prob(np.kron(x, x), t), .5)
    rng = np.random.default_rng(623)
    for d in (2, 3, 4):
        def draw(n):
            return rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
        for _ in range(6):
            a, b = (np.linalg.qr(draw(d))[0] for _ in range(2))
            proj = a[:, :1] @ adj(a[:, :1])
            h = np.eye(d)-proj
            r = h/(d-1)
            check([proj, h], r, h)
            m = np.linalg.qr(draw(2*d))[0][:, :d]
            check([m[:d], m[d:]], r, h*0)
            # A common sharp decoder must be fair even on entangled inputs.
            v = np.vstack([proj @ b, h @ b])
            w = np.kron(v, v)
            y = draw(d).reshape(d*d)
            y = w @ (y/np.linalg.norm(y))
            s, _ = gates(d, 2)
            close(np.vdot(y, s @ y), .5)
    print("Product 5/8 and correlated 1/2 with equal marginals, reset, 36 tables, 18 joint pure inputs")


if __name__ == "__main__":
    experiment()
