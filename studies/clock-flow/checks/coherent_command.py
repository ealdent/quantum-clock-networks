"""Keep a coherent command. Compare with every question-diagonal output."""
from itertools import product

import numpy as np


def adj(a):
    return a.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=2e-10, atol=2e-10)


def prob(r, e):
    return np.trace(r @ e).real


def check(p, u, r, clock=False):
    i, full = np.eye(len(p)), np.eye(8*len(p))
    bits = [i-p, p]
    labels = list(product(range(2), repeat=3))
    k = [bits[b] @ (u if s else i) @ bits[a] for s, a, b in labels]
    copies = [bits[b] if a == b ^ s else 0*p for s, a, b in labels]
    m = sum(prob(r, adj(v) @ v) for v, (s, a, b) in zip(k, labels) if s and a != b)
    v, w = (np.vstack(q) / np.sqrt(2) for q in (k, copies))
    close(adj(v) @ v, i)
    close(adj(w) @ w, i)
    x, y = v @ r @ adj(v), w @ r @ adj(w)
    j = np.kron(np.eye(8), 2*p-i)
    q = adj(u) @ p @ u
    d = (p-q) @ (p-q)
    close(prob(r, d), m)
    close(adj(v) @ j @ v, (2*p-i) @ (i-d))
    e = v @ adj(v)
    test = (e + full - j @ e @ j)/2
    close(j @ test @ j, full-test)
    spectrum = np.linalg.eigvalsh(test)
    assert spectrum.min() > -1e-10 and spectrum.max() < 1+1e-10
    close(prob(x, test), 1-prob(r, (i-d) @ (i-d))/2)
    assert prob(x, test) >= (1+m)/2 - 1e-10
    z = (x+j @ x @ j)/2
    close(prob(z, test), .5)
    gap = np.abs(np.linalg.eigvalsh(x-z)).sum()/2
    assert m-1e-10 <= 2*gap <= 1+1e-10
    # A positive spectral test for the difference gives the same gap
    # against every invariant state after reflection and averaging.
    vals, vecs = np.linalg.eigh(x-z)
    f = vecs[:, vals > 1e-11]
    best = f @ adj(f)
    g = (best+full-j @ best @ j)/2
    close(prob(x, g)-.5, gap)
    if np.linalg.norm(r @ p-p @ r) < 1e-11:
        close(j @ y, y @ j)
        close(prob(y, test), .5)
        close(prob(y, g), .5)
        assert (2*gap)**2 <= m*(2-m)+1e-10
    if clock:
        h = np.kron(np.eye(8), np.diag([0., -1., 1., 0.]))
        close(h @ x, 0)
        close(h @ test, test @ h)
        n = len(full)//2
        close(x[:n, :n], y[:n, :n])
        close(x[n:, n:], y[n:, n:])
        close(m, 1)
        close(prob(x, test), 1)
        close(prob(y, test), .5)
    return m, 2*gap


def experiment():
    check((np.eye(4)+np.eye(4)[[3, 1, 2, 0]])/2,
          np.diag([1, 1, -1, -1]), np.diag([.5, 0., 0., .5]), True)
    for m in np.linspace(0, 1, 51):
        a, b = np.sqrt(1-m), np.sqrt(m)
        close(check(np.diag([1., 0.]), np.array([[a, b], [b, -a]]), np.eye(2)/2),
              (m, np.sqrt(m*(2-m))))
        close(check(np.diag([1., 0., 0.]), np.eye(3)[[1, 0, 2]], np.diag([m/2, m/2, 1-m])),
              (m, m))
    rng = np.random.default_rng(2407)
    for n in range(2, 7):
        def draw():
            return rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
        for _ in range(6):
            p = np.diag([1.]*(n//2)+[0.]*(n-n//2))
            u = np.linalg.qr(draw())[0]
            t = draw()
            r = t @ adj(t)/np.linalg.norm(t)**2
            check(p, u, r)
            check(p, u, p @ r @ p+(np.eye(n)-p) @ r @ (np.eye(n)-p))
    print("1 constrained pair, 60 complex inputs, 51 examples on each gap boundary")


if __name__ == "__main__":
    experiment()
