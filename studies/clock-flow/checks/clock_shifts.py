"""Test compensated gaps, mirrored shifts and the optimal repeated question."""
import numpy as np


def adj(x):
    return x.conj().T


def act(x, r):
    return x @ r @ adj(x)


def close(a, b):
    np.testing.assert_allclose(a, b, atol=1e-10, rtol=1e-10)


def disagreement(p, z, r):
    q = np.eye(len(r))-p
    return np.trace(q @ act(z @ p, r)+p @ act(z @ q, r)).real


def main():
    rng = np.random.default_rng(546)
    cases = 0
    for n in (2, 3, 5):
        s, r = np.repeat(np.arange(n), n), -np.tile(np.arange(n), n)
        total = s+r
        identity = np.eye(n*n)
        for t in (0.22, 1.97, np.pi):
            u = np.diag(np.exp(1j*t*s))
            v = np.diag(np.exp(-1j*t*r))
            close(u, v @ np.diag(np.exp(1j*t*total)))
            for j in range(n*n):
                indexes = np.flatnonzero(total == total[j])
                z = identity[:, j:j+1]
                a = z @ adj(z)
                diffs = np.abs((np.diag(u)[indexes]-u[j, j])/2)**2
                i = indexes[diffs.argmax()]
                exchange = identity.copy()
                exchange[[i, j]] = exchange[[j, i]]
                p = (exchange+identity)/2
                close(disagreement(p, u, a), max(diffs))
                close(disagreement(p, v, a), max(diffs))
                m = len(indexes)
                for k in range(5):
                    x = rng.normal(size=(m, m))+1j*rng.normal(size=(m, m))
                    y = np.linalg.qr(x)[0][:, :1+k % m]
                    q = np.zeros_like(u)
                    q[np.ix_(indexes, indexes)] = y @ adj(y)
                    z = disagreement(q, u, a)
                    close(z, np.dot(diffs, np.abs((2*q-identity)[indexes, j])**2))
                    assert z <= max(diffs)+1e-9
                    cases += 1
    # Two clocks at half a period. The full, unread mixture stays the same.
    p = (np.eye(4)+np.eye(4)[[3, 1, 2, 0]])/2
    m = np.diag([0.5, 0, 0, 0.5])
    u = np.diag([1, 1, -1, -1])
    close(act(p, m)+act(np.eye(4)-p, m), m)
    close(act(u, m), m)
    close(disagreement(p, u, m), 1.)
    print(f"{cases} sharp comparisons, matching optimum and certain balanced discrepancy")


if __name__ == "__main__":
    main()
