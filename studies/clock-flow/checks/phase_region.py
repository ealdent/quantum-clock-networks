"""Exact region for phase tests on Clifford directions, including unused dimensions."""
from functools import reduce

import numpy as np
from scipy.linalg import block_diag


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-10, rtol=2e-10)


def directions(k):
    eye = np.eye(2)
    x = np.array([[0., 1.], [1., 0.]])
    y = np.array([[0., -1j], [1j, 0.]])
    z = np.diag([1., -1.])
    for j in range(k):
        for a in (x, y):
            yield reduce(np.kron, [z]*j + [a] + [eye]*(k-1-j))
    yield reduce(np.kron, [z]*k)


def reject(u, r, z):
    eye = np.eye(len(r))
    iso = np.vstack([-u, eye])/np.sqrt(2.)
    dec = np.vstack([z*eye, eye])/np.sqrt(2.)
    return np.trace(iso @ adj(iso) @ dec @ r @ adj(dec)).real


def experiment():
    rng = np.random.default_rng(823498)
    checks = 0
    for k in (1, 2, 3):
        d = 2**k
        base = np.eye(d)/d
        r = block_diag(base, np.zeros((2, 2)))
        ops = [block_diag(a, np.eye(2)) for a in directions(k)]
        for m in range(1, len(ops)+1):
            choices = ops[:m]
            h = np.ones(m)/np.sqrt(m)
            random = rng.normal(size=m)
            random /= np.linalg.norm(random)
            for x in (h, -h, random, .3*random, 0*random):
                a = sum(v*u for v, u in zip(x, choices))
                rows = [(r+b*a @ r)/2 for b in (1., -1.)]
                close(sum(rows), r)
                assert min(np.linalg.eigvalsh(rows).ravel()) > -1e-10
                e = np.array([reject(u, rows[0], 1.)+reject(u, rows[1], -1.) for u in choices])
                close(1-2*e, x)
                assert e.mean() >= (1-1/np.sqrt(m))/2-1e-10
                checks += 1

            # A hidden table with more labels and arbitrary complex phases.
            vals = rng.normal(size=(d, d+2))+1j*rng.normal(size=(d, d+2))
            q = adj(np.linalg.qr(adj(vals))[0])
            w = [block_diag(np.outer(v, v.conj())/d, np.zeros((2, 2))) for v in q.T]
            close(sum(w), r)
            z = np.exp(1j*rng.uniform(-3., 3., (m, len(w))))
            e = [sum(reject(u, a, b) for a, b in zip(w, row)) for row, u in zip(z, choices)]
            assert np.linalg.norm(1-2*np.array(e)) <= 1+1e-10
    print(f"{checks} attainable vectors, arbitrary-phase tables and optimal means for 1 to 7 settings")


if __name__ == "__main__":
    experiment()
