"""Metric, phase averaging and stability of embedded factor algebras."""
from itertools import product
import numpy as np


def panel(basis, a, b):
    n = a*b
    # basis[site, bath, eigenindex] gives eigenvectors in local coordinates.
    w = basis.reshape(a, b, n)
    v = np.einsum("mki,nkj->mnij", w.conj(), w).reshape(a*a, n*n)
    assert np.linalg.norm(v @ v.conj().T-b*np.eye(a*a)) < 2e-12
    p = v.T @ v.conj()/n
    assert np.linalg.norm(p-a*p@p) < 1e-12
    weights = (abs(p)**2).sum(1).reshape(n, n)
    assert abs(weights.sum()-1) < 1e-12
    assert np.max(abs(weights.sum(0)-1/n)) < 1e-12
    assert np.max(abs(weights.sum(1)-1/n)) < 1e-12
    assert weights.trace() <= 1/a+1e-12
    assert np.max(abs(np.diag(p)-a*weights.ravel())) < 1e-12
    assert np.max(weights) <= 1/(a*n)+1e-12
    return p


def twirl(p, n):
    # Two zero characters or two copies of the same nonzero character.
    ids = np.arange(n)*(n+1)
    q = np.diag(np.diag(p))
    q[np.ix_(ids, ids)] = p[np.ix_(ids, ids)]
    return q


def change(p, z):
    u = np.outer(z, z.conj()).ravel()
    return p*u[:, None]*u.conj()


def trial(a, b, rng):
    n = a*b
    x = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    basis = np.linalg.qr(x)[0]
    p = panel(basis, a, b)
    q = panel(np.eye(n), a, b)
    t = twirl(p, n)
    limit = 1/a+1/b-1/n
    assert np.linalg.norm(t)**2 <= limit+1e-12
    assert abs(np.linalg.norm(twirl(q, n))**2-limit) < 1e-12
    # Impose a small off-diagonal component on the density.
    y = x @ x.conj().T
    y /= y.trace()
    rho = .99*np.diag(y.diagonal())+.01*y
    off = np.linalg.norm(rho-np.diag(rho.diagonal()))
    H = np.diag(np.arange(n))
    assert off <= np.linalg.norm(H@rho-rho@H)+1e-12
    for _ in range(16):
        z = np.exp(2j*np.pi*rng.random(n))
        moved = change(p, z)
        assert np.linalg.norm(moved-panel(basis*z.conj(), a, b)) < 1e-12
        score = np.vdot(moved, q).real
        assert abs(1-score-np.linalg.norm(moved-q)**2/2) < 1e-12
        assert np.linalg.norm(rho-rho*np.outer(z,z.conj())) <= 2*off+1e-12
        z[rng.integers(n)] *= 1j
        assert abs(np.vdot(change(p, z), q).real-score) <= 8/n
    if n <= 6:
        z = np.array(list(product((1., 1j, -1., -1j), repeat=n)))
        u = (z[:, :, None]*z[:, None, :].conj()).reshape(len(z), n*n)
        actual = p*(u.T @ u.conj()/len(z))
        assert np.linalg.norm(actual-t) < 1e-12
        scores = np.einsum("zi,ij,zj->z", u, p*p.conj(), u.conj()).real
        assert abs(scores.mean()-np.linalg.norm(t)**2) < 1e-12
        assert scores.min() <= .75


if __name__ == "__main__":
    rng = np.random.default_rng(8171)
    for dims in ((2, 2), (2, 3), (3, 2), (2, 4), (4, 2), (3, 3), (3, 4)):
        for _ in range(3):
            trial(*dims, rng)
    print("21 embedded factors, 336 orbit comparisons and 9 exhaustive four-phase averages")
