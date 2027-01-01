"""Test a pair of coherent notebooks without a calibrated answer basis."""
import numpy as np


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=2e-10, atol=2e-10)


def book(k, t, r):
    branches = np.concatenate([k, t])
    return np.einsum("iab,bc,jac->ij", branches, r, branches.conj())/2


def tester(n):
    m = 2*n
    swap = np.zeros((m*m, m*m))
    for i in range(m):
        for j in range(m):
            if i//n != j//n:
                swap[i*m+j, j*m+i] = 1.
    close(swap @ swap @ swap, swap)
    return (np.eye(m*m)+swap)/2


def rate(e, x):
    return np.einsum("ij,ji->", e, np.kron(x, x)).real


def experiment():
    rng = np.random.default_rng(2304)

    def unit(d):
        return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]

    def pvm(d, n):
        return np.array([x @ adj(x) for x in np.array_split(unit(d), n, axis=1)])

    def move(u, k):
        return np.einsum("ij,jab->iab", u, k)

    cases = 0
    for n in (1, 2, 3, 4, 6):
        e = tester(n)
        floor = .5+1/(4*n*n)
        rows = np.array([np.diag(x) for x in np.eye(n)])
        k = [np.kron(a, np.eye(n)) for a in rows]
        t = [np.kron(np.eye(n), a) for a in rows]
        close(rate(e, book(k, t, np.eye(n*n)/(n*n))), floor)
        for d in (2, 5, 8):
            for rank in (1, d):
                k, t = pvm(d, n), pvm(d, n)
                m = unit(d)[:, :rank]
                r = m @ adj(m)/rank
                b = book(k, t, r)
                close(np.trace(b), 1.)
                x = rate(e, b)
                close(x, .5+np.linalg.norm(b[:n, n:])**2)
                assert x >= floor - 1e-10
                close(x, rate(e, book(move(unit(n), k), move(unit(n), t), r)))
                cases += 1

    # Zero sector of the two clocks.
    r = np.eye(2)/2
    a = np.ones((2, 2))/2
    p = [a, np.eye(2)-a]
    k, t = (np.array([b @ u @ c for c in p for b in p])
            for u in (np.diag([1., -1.]), np.eye(2)))
    b = book(k, t, r)
    close(b[:4, 4:], 0.)
    alt = np.array([op if i != j else 0*op for i in range(2) for j, op in enumerate(p)])
    pos, neg = book(alt, t, r), book(-alt, t, r)
    close((pos+neg)/2, b)
    e = tester(4)
    close(rate(e, b), .5)
    shared = (np.kron(pos, pos)+np.kron(neg, neg))/2
    close(np.einsum("aibi->ab", shared.reshape(8, 8, 8, 8)), b)
    close(np.einsum("iaib->ab", shared.reshape(8, 8, 8, 8)), b)
    close(np.trace(shared @ e), .625)
    fresh = sum(np.kron(y, z) for y in (pos, neg) for z in (pos, neg))/4
    close(fresh, np.kron(b, b))
    print(f"{cases} independent basis rotations, five optimal floors and clock rates 1/2 vs 5/8")


if __name__ == "__main__":
    experiment()
