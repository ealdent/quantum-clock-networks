"""Directed transport versus the exact sector bound, and coherent contact identities."""
import numpy as np
from scipy.optimize import linprog


def close(A, B):
    np.testing.assert_allclose(A, B, rtol=1e-10, atol=2e-10)


def optimum(p, e, b):
    n = len(p)
    m = (b[:, None]==b).astype(float)
    i, j = np.where(e[:, None]==e)
    constraint = np.vstack((np.eye(n)[i].T, np.eye(n)[j].T))
    result = linprog(m[i, j], A_eq=constraint, b_eq=np.r_[p, p], method="highs")
    assert result.success
    w = np.zeros((n, n))
    w[i, j] = result.x
    w = (w+w.T)/2
    close(w.sum(axis=0), p)
    assert w.min()>=-1e-12
    lower = 0
    for s in set(e):
        for r in set(b):
            A = (e==s) & (b==r)
            forced = max(0, 2*p[A].sum()-p[e==s].sum())
            close(w[A][:, A].sum(), forced)
            lower += forced
    close(lower, result.fun)
    return w


def swap(n):
    return np.eye(n*n).reshape(n, n, n, n).swapaxes(0, 1).reshape(n*n, n*n)


def instrument(rng, n):
    Q, _ = np.linalg.qr(rng.normal(size=(3*n, n))+1j*rng.normal(size=(3*n, n)))
    return np.split(Q, 3)


def contacts(rng, n):
    F, J = swap(n), np.eye(n)
    A, B = instrument(rng, n), instrument(rng, n)
    old = np.zeros_like(F, dtype=complex)
    new = np.zeros_like(old)
    total = np.zeros_like(old)
    for X in A:
        for Y in B:
            z = rng.normal()+1j*rng.normal()
            seq = np.kron(Y, J)@F@np.kron(X, J)
            pair = np.kron(X, Y)
            close(seq, F@pair)
            close(seq.conj().T@seq, pair.conj().T@pair)
            total += seq.conj().T@seq
            old += z*seq
            new += z*pair
    close(total, np.eye(n*n))
    close(old.conj().T@old, new.conj().T@new)
    # With access to marked output cells the equality of effects is insufficient.
    if n>=2:
        v = np.zeros(n*n)
        v[1] = 1
        close(v@F@v, 0)


if __name__ == "__main__":
    rng = np.random.default_rng(574369)
    for n in range(1, 10):
        for _ in range(12):
            p = rng.integers(0, 21, size=n).astype(float)
            if not p.any():
                p[0] = 1
            e = rng.integers(0, 3, size=n)
            b = rng.integers(0, 4, size=n)
            w = optimum(p/p.sum(), e, b)
            F = swap(n)
            rho = np.diag(w.ravel())
            close(F@rho@F, rho)
            energy = np.diag((e[:, None]+e).ravel())
            close(F@energy, energy@F)
        contacts(rng, n)
    w = optimum(np.array([.8, .2]), np.zeros(2), np.arange(2))
    close(w, [[.6, .2], [.2, 0]])
    print("109 stationary transport tests, exchange, additive energy and coherent contacts through dimension 9")
