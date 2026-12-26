"""Cross-check support cycles, operations on one charge sector and finite readings."""
from math import gcd
import numpy as np
from mix_controls import adj, close, components, mask, randU, switched


def signed_period(U):
    edges = abs(U)>1e-9
    assert np.min(abs(U)[edges]) > 1e-6
    x = {0: 0}
    pending = [0]
    result = 0
    while pending:
        i = pending.pop()
        for sign, allowed in [(1, edges[:, i]), (-1, edges[i, :])]:
            for j in np.flatnonzero(allowed):
                y = x[i]+sign
                if j in x:
                    result = gcd(result, y-x[j])
                else:
                    x[j] = y
                    pending.append(j)
    assert len(x)==len(U) and result>0
    return result, np.array([x[j] % result for j in range(len(U))])


def check_cycle(U, period):
    d, y = signed_period(U)
    assert d==period
    assert np.array_equal(components([U]), y[:, None]==y)
    assert np.all(np.bincount(y)==len(U)//d)
    for j in range(d):
        P = np.diag((y==j).astype(float))
        Q = np.diag((y==(j+1)%d).astype(float))
        close(U@P, Q@U)
    assert components(switched(U)).all()
    if np.linalg.norm(U-adj(U))<1e-9:
        assert 2%d==0
        V = ((1+1j)*np.eye(len(U))+(1-1j)*U)/2
        close(V@V, U)
        assert components([V]).all()


def check_sector(rng, U):
    n = len(U)
    e = rng.integers(0, 3, n)
    H = np.diag((e-np.arange(3)[:, None]).ravel())
    T = np.eye(3*n)[:, e*n+np.arange(n)]
    D = mask(n, n-1, np.exp(.5j))
    A = np.kron(np.eye(3), D)
    V = T@U@adj(T)+np.eye(3*n)-T@adj(T)
    W = A@V@adj(A)@V
    close(adj(W)@W, np.eye(3*n))
    close(H@W, W@H)
    close(W@T, T@D@U@adj(D)@U)


def check_blend(rng, n):
    A = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    i, j = rng.permutation(n)[:2]
    H = np.eye(n)
    H[np.ix_([i, j], [i, j])] = np.array([[1, 1], [1, -1]])/np.sqrt(2)
    B = H@A@adj(H)
    close(A[i, i]-A[j, j], B[i, j]+B[j, i])


if __name__ == "__main__":
    rng = np.random.default_rng(104409)
    count = 0
    for d in range(1, 8):
        for m in range(1, 5):
            n = d*m
            U = np.zeros((n, n), complex)
            for i in range(d):
                j = (i+1)%d
                U[j*m:j*m+m, i*m:i*m+m] = randU(rng, m)
            check_cycle(U, d)
            check_sector(rng, U)
            if n>1:
                check_blend(rng, n)
            count += 1
    for m in range(1, 6):
        A = randU(rng, m)
        Z = np.zeros_like(A)
        check_cycle(np.block([[Z, A], [adj(A), Z]]), 2)
    print(count, "stationary-sector examples and 5 connected reflections")
