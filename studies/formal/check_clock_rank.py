"""Construct the compressed binary reader on small lattices.

Rows encode energies in the rationally independent list
(1, sqrt(2), sqrt(3))[:r] followed by sqrt(5). Conservation is
tested by integer coordinates. The effect is checked numerically.
"""
from itertools import product

import numpy as np
from sympy import Matrix


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=0., atol=2e-12)


def model(r):
    # Zero, the r unit vectors and twice the first unit vector.
    # Duplicate zero in one sector and repeat two levels after a spectator shift.
    eye = np.eye(r, dtype=int)
    K = np.vstack((np.zeros(r, dtype=int), eye, 2*eye[0]))
    band = np.array([0, *range(r+2), 0, 1])
    F = np.array([0]*(r+3) + [1, 1])
    H = np.column_stack((K[band], F))
    same = F[:, None] == F
    P = np.zeros(same.shape, dtype=complex)
    for j in (0, 1):
        part = F == j
        x = np.arange(1, 1+part.sum())
        v = (x + 1j*x[::-1]) / np.linalg.norm(x + 1j*x[::-1])
        P[np.ix_(part, part)] = np.outer(v, v.conj())
    close(P, P.conj().T)
    close(P@P, P)
    assert np.array_equal(P != 0, same)
    gaps = H[:, None, :] - H
    assert Matrix(gaps.reshape(-1, r+1)).rank() == r+1
    assert Matrix(gaps[same]).rank() == r
    return K, band, H, P


def rack(K, n):
    # The common centering of all reference energies cancels.
    x = np.array(list(product(range(n), repeat=len(K))))
    a = np.prod((x+1)*(n-x), axis=1)
    a = a / np.linalg.norm(a)
    fuel, b = np.unique(x@K, axis=0, return_inverse=True)
    b = b.reshape(-1)
    ref = np.sqrt(np.bincount(b, weights=a*a))
    embedding = np.eye(len(ref))[b]*(a/ref[b])[:, None]
    close(embedding.T@embedding, np.eye(len(ref)))
    close(embedding@ref, a)
    assert np.array_equal(x@K, fuel[b])
    return x, fuel, ref, embedding


def shifted(x, embedding, i, j):
    """Pull back the overlap of the two conditional unit translations."""
    y = x.copy()
    y[:, i] += 1
    y[:, j] -= 1
    inside = (y.min(axis=1) >= 0) & (y.max(axis=1) <= x.max())
    where = np.ravel_multi_index(y[inside].T, (x.max()+1,)*x.shape[1])
    assert np.array_equal(y[inside], x[where])
    return embedding[inside].T @ embedding[where]


def build(r, n):
    K, band, H, P = model(r)
    x, fuel, ref, embedding = rack(K, n)
    D = len(ref)
    assert D == (3*n-2)*n**(r-1)
    # Preserve the entire diagonal block on a degenerate level.
    R = (1-5/((n+1)**2+1))**2
    dust = (1-R)/(2-R)
    pinch = P*(band[:, None] == band)
    M = P/(2-R) + dust*(np.eye(len(P))-pinch)
    overlap = {(i, j): shifted(x, embedding, i, j)
               for i, j in product(range(len(K)), repeat=2)}
    T = np.block([[M[i, j]*overlap[a, b] for j, b in enumerate(band)]
                  for i, a in enumerate(band)])
    close(T, T.conj().T)
    # Exact equality of total-energy coordinates on every nonzero entry.
    E = (H[:, None, :] + np.column_stack((fuel, np.zeros(D, int)))).reshape(-1, r+1)
    i, j = np.nonzero(T)
    assert np.array_equal(E[i], E[j])
    for sector in np.unique(E, axis=0):
        ii = np.all(E == sector, axis=1)
        eig = np.linalg.eigvalsh(T[np.ix_(ii, ii)])
        assert -1e-12 < eig[0] <= eig[-1] < 1+1e-12
    A = np.kron(np.eye(len(P)), ref[:, None])
    induced = A.conj().T@T@A
    close(induced, (R/(2-R))*P + dust*np.eye(len(P)))
    worst = np.max(np.abs(np.linalg.eigvalsh(induced-P)))
    close(worst, dust)
    assert worst <= 10/(n+1)**2
    print(f"{r:4} {n:3} {len(x):6} {D:6} {len(T):7} {worst:14.10f}")


if __name__ == "__main__":
    # A non-diagonal commuting projector on a degenerate level.
    P = np.array([[1, 1j, 0], [-1j, 1, 0], [0, 0, 0]])/2
    H = np.diag([0, 0, np.sqrt(5)])
    close(P@P, P)
    close(P.conj().T, P)
    close(H@P, P@H)
    print("Rank zero   exact dimension 1 with a degenerate level")
    print("rank   n   rack packed   joint    worst error")
    for rank in (1, 2, 3):
        for length in (2, 3):
            build(rank, length)
