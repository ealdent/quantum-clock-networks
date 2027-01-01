"""Compare the same stationary reader with arbitrary candidate ensembles."""
import numpy as np
from numpy.linalg import eigvalsh, eigh, qr


def adj(x):
    return x.conj().T


def act(x, y):
    return x @ y @ adj(x)


def close(a, b):
    np.testing.assert_allclose(a, b, atol=3e-9, rtol=3e-9)


def root(x):
    d, u = eigh(x)
    assert d.min() > -1e-8
    return act(u, np.diag(np.sqrt(np.maximum(0, d))))


def reader_bound(e):
    return (e+np.sqrt(e*(4-3*e)))/2


def check(w, g, diagonal=False):
    r = sum(w)
    n = len(r)
    close(np.trace(r), 1)
    close(sum(g), np.eye(n))
    e = 1-sum(np.trace(x @ f).real for x, f in zip(w, g))
    assert -1e-9 <= e <= 1+1e-9
    e = np.clip(e, 0., 1.)
    diff = [x-act(root(f), r) for x, f in zip(w, g)]
    # Independently optimize each effect using the positive spectral subspace.
    d = sum(eigvalsh(x).clip(min=0).sum() for x in diff)
    assert d <= reader_bound(e)+1e-8
    assert sum(np.abs(x.diagonal()).sum() for x in diff)/2 <= e+1e-8 or not diagonal
    return d


def main():
    rng = np.random.default_rng(9912)
    def noise(h, d):
        return rng.normal(size=(h, d))+1j*rng.normal(size=(h, d))
    total = 0
    for n in (2, 4, 7):
        for k in (2, 3, 5):
            for j in range(20):
                w = [act(noise(n, 1+j % n), np.eye(1+j % n)) for _ in range(k)]
                w = np.array(w)/np.trace(sum(w)).real
                q = qr(noise(k*n, n))[0].reshape((k, n, n))
                check(w, [adj(x) @ x for x in q])
                f = rng.random((k, n))
                check(w, [np.diag(row) for row in f/f.sum(axis=0)], True)
                total += 2
    z = np.zeros((2, 2))
    p = np.diag([1., 0.])
    for e in np.linspace(0, 1, 201):
        v = np.sqrt([1-e, e])
        r = np.outer(v, v)
        close(check([r, z], [p, np.eye(2)-p], True), reader_bound(e))
    print(f"{total} comparisons, exact optimum at all 201 qubit error levels")


if __name__ == "__main__":
    main()
