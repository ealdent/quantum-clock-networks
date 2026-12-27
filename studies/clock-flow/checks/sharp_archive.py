"""Single-question reconstructions tested on whole matrices."""
import numpy as np


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-10, rtol=2e-10)


def archive(k, r):
    v = np.vstack(k)
    close(adj(v) @ v, np.eye(len(r)))
    return v @ r @ adj(v)


def orthogonal_reader(w):
    def support(b):
        d, v = np.linalg.eigh(b)
        q = v[:, d > 1e-10]
        return q @ adj(q)
    c = np.array([support(b) for b in w])
    c[0] += np.eye(len(w[0]))-c.sum(axis=0)
    close(c @ c, c)
    return c


def run(k, r, expected=None):
    x = archive(k, r)
    n, d = len(k), len(r)
    u = k.sum(axis=0)
    s = u @ r @ adj(u)
    z = x.reshape(n, d, n, d)
    rows = z.sum(axis=2)
    w = np.array([z[i, :, i, :] for i in range(n)])
    close(rows, k @ r @ adj(u))
    close(rows.sum(axis=0), s)
    cross = z.copy()
    for i in range(n):
        cross[i, :, i, :] = 0
    off = cross.reshape(n*d, n*d)
    h = np.eye(n*d)/2+off/2
    val = np.linalg.eigvalsh(h)
    assert val.min() > -2e-10 and val.max() < 1+2e-10
    close(np.trace(h @ x), .5+np.linalg.norm(off)**2/2)
    close(np.trace(h @ (x-off)), .5)
    quiet = np.linalg.norm(off) < 1e-10
    accessible = all(np.linalg.norm(a @ b) < 1e-10 for i, a in enumerate(w)
                     for j, b in enumerate(w) if i != j)
    if accessible:
        c = orthogonal_reader(w)
        close(np.trace(s), 1)
        close(archive(c, s), x)
        close(c @ s, rows)
        assert quiet == (np.linalg.norm(c @ s-s @ c) < 1e-10)
        assert quiet == (np.linalg.norm(w.sum(axis=0)-s) < 1e-10)
    if np.linalg.norm(adj(u) @ u-np.eye(d)) < 1e-10:
        positive = all(np.linalg.norm(b-adj(b)) < 1e-10 and
                       np.linalg.eigvalsh(b).min() > -1e-10 for b in rows)
        assert positive == quiet
        assert not quiet or accessible
    if expected is not None:
        assert (accessible, quiet) == expected
    return accessible, quiet


def experiment():
    i = np.eye(2)
    p = np.diag([1., 0.])
    q = np.ones((2, 2))/2
    run(np.array([p, i-p]), i/2, (True, True))
    run(np.array([p, i-p]), q, (True, False))
    run(np.array([b @ a for a in (p, i-p) for b in (q, i-q)]), i/2, (False, False))
    run(np.array([p, [[0., 1.], [0., 0.]]]), i/2, (False, True))
    # Hermitian row sums alone do not imply positivity.
    run(np.array([2*i/3, 2*i/3, -i/3]), i/2, (False, False))
    rng = np.random.default_rng(4099)
    count = 0
    for d in range(2, 7):
        def basis():
            return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]
        for j in range(6):
            u, v, y = basis(), basis(), basis()
            sharp = np.array([np.outer(col, col.conj()) for col in v.T])
            random = np.array([np.outer(col, col.conj()) for col in y.T])
            r = y[:, :1] @ adj(y[:, :1])
            s = v @ np.diag(np.arange(d)/sum(range(d))) @ adj(v)
            run(sharp @ u, adj(u) @ s @ u, (True, True))
            run(sharp @ u, r, (True, False))
            run(np.array([b @ a @ u for a in sharp for b in random]), np.eye(d)/d, (False, False))
            count += 3
    print(f"All four logical cases, one signed table, {count} complex tables including singular sources")


if __name__ == "__main__":
    experiment()
