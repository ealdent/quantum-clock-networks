"""Independently optimize binary validation, with and without compatibility."""
import numpy as np
from numpy.linalg import eigh, eigvalsh, qr


def adj(x):
    return x.conj().T


def overlap(a, b):
    return np.trace(a @ b).real


def error(r, a, g):
    return overlap(r-a, g)+overlap(a, np.eye(len(r))-g)


def bound(e, f):
    assert -1e-9 < min(e, f) and max(e, f) < 1+1e-9
    e, f = np.clip([e, f], 0, 1)
    return np.sqrt(e*(1-f))+np.sqrt(f*(1-e))


def separation(a, b):
    return np.abs(eigvalsh(a-b)).sum()


def test():
    rng = np.random.default_rng(602)
    total = 0
    for n in (2, 3, 8):
        def contraction():
            u, _ = qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))
            return (u*rng.random(n)) @ adj(u)
        for j in range(100):
            h = contraction()
            if j % 2:
                h[0, :], h[:, 0] = 0, 0
            h /= np.linalg.norm(h)
            r = h @ h
            g = contraction()
            a, b = [h @ contraction() @ h for _ in range(2)]
            e, f = error(r, a, g), error(r, b, g)
            assert separation(a, b) <= bound(e, f)+1e-9
            vals, u = eigh(g)
            assert np.min(np.diff(vals)) > 1e-10
            classical = np.abs(np.diag(adj(u) @ (a-b) @ u)).sum()
            assert classical <= min(e+f, 2-e-f)+1e-9
            total += 1
    # Opposite rotations about the reader axis attain the quantum bound.
    g = np.diag([1., 0.])
    r = np.eye(2)/2
    count = 0
    for e in np.linspace(0., 1., 31):
        for f in np.linspace(0., 1., 31):
            v = np.sqrt([1-e, e])
            w = np.sqrt([1-f, f])*[1, -1]
            a, b = np.outer(v, v)/2, np.outer(w, w)/2
            np.testing.assert_allclose([error(r, a, g), error(r, b, g), separation(a, b)],
                                       [e, f, bound(e, f)], atol=1e-10)
            count += 1
    print(f"{total} general and commuting comparisons, {count} sharp pairs of errors")


if __name__ == "__main__":
    test()
