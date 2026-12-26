"""Static charge encoding, coherent channels, the leakage test and the basis ambiguity."""
from collections import Counter
import itertools
import math
import numpy as np


def adj(A):
    return A.conj().T


def close(a, b):
    assert np.linalg.norm(a-b) < 2e-9


def noise(rng, m, n):
    return rng.normal(size=(m, n))+1j*rng.normal(size=(m, n))


def iso(rng, m, n):
    return np.linalg.qr(noise(rng, m, n))[0]


def check(rng, e):
    n = len(e)
    f, c = np.unique(e, return_inverse=True)
    s = len(f)
    k = s*n
    Q = np.subtract.outer(e, f).T.ravel()
    T = np.eye(k)[:, n*c+np.arange(n)]
    P = T@adj(T)
    close(P, np.diag(1.*(Q == 0)))
    close(adj(T)@T, np.eye(n))
    M = noise(rng, n, n)
    W = T@M@adj(T)
    M1 = np.trace(W.reshape(s, n, s, n), axis1=0, axis2=2)
    M2 = np.trace(W.reshape(s, n, s, n), axis1=1, axis2=3)
    close(M1, M*(e[:, None] == e))
    close(M2, np.diag([np.diag(M)[e == x].sum() for x in f]))
    A = iso(rng, 3*n, n).reshape(3, n, n)
    V = [T@B@adj(T) for B in A]+[np.eye(k)-P]
    close(sum(adj(B)@B for B in V), np.eye(k))
    for i, B in enumerate(V):
        close(np.diag(Q)@B, B@np.diag(Q))
        C = adj(T)@B@T
        close(C, A[i] if i < len(A) else np.zeros((n, n)))
        close(B@W@adj(B), T@C@M@adj(C)@adj(T))

    def loss(ops):
        R = sum(B@P@adj(B) for B in ops)
        p = np.trace((np.eye(k)-P)@R)
        close(p, sum(np.linalg.norm((np.eye(k)-P)@B@T)**2 for B in ops))
        return p.real
    close(loss(V), 0.)
    if s > 1:
        assert loss([iso(rng, k, k)]) > 1e-6
    # Compare all observables in every original energy block.
    z = np.exp(1j*rng.normal(size=s))
    U = T@np.diag(z[c])
    for i, j in itertools.product(range(n), repeat=2):
        if e[i] == e[j]:
            B = np.outer(np.eye(n)[i], np.eye(n)[j])
            close(adj(U)@np.kron(np.eye(s), B)@U, B)
    return math.ceil(n/max(Counter(e).values())), s


if __name__ == "__main__":
    rng = np.random.default_rng(6133)
    assert check(rng, np.array([0, 0, 0, 1, 2, 3])) == (2, 4)
    for n in range(1, 10):
        for _ in range(6):
            e = rng.integers(0, 4, n)
            m, s = check(rng, e)
            assert m <= s
            # Exhaust all reference spectra with the candidate minimum and one less.
            for k in (m-1, m):
                got = max(sum(np.count_nonzero(e == a) for a in spec)
                          for spec in itertools.combinations_with_replacement(set(e), k))
                assert (got >= n) == (k == m)
    print("55 spectra and instruments, 108 dimension checks, label and channel recovery")
