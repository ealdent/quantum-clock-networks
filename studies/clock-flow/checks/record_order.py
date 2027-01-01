"""Independent singular-value extension and two-order checks in finite charge sectors."""
from itertools import product
import numpy as np


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-8, atol=2e-8)


def random_iso(rng, m, n):
    q, _ = np.linalg.qr(rng.normal(size=(m, n))+1j*rng.normal(size=(m, n)))
    return q


def gram(k):
    return sum(adj(x)@x for x in k.reshape(-1, *k.shape[-2:]))


def extend(x, y, cost):
    """Complete the two column spaces to orthonormal bases within each sector."""
    u = np.zeros((len(x), len(x)), complex)
    close(gram(x), gram(y))
    for e in set(cost):
        idx = np.flatnonzero(cost == e)
        a, b = x[idx], y[idx]
        close(gram(a), gram(b))
        s, _, vh = np.linalg.svd(b@adj(a))
        u[np.ix_(idx, idx)] = s@vh
    close(adj(u)@u, np.eye(len(x)))
    close(u*cost, cost[:, None]*u)
    close(u@x, y)
    return u


def first_piece(k):
    d, v = np.linalg.eigh(gram(k))
    return (v*np.sqrt(np.where(d < 1e-12, 0, d)))@adj(v)


def build(k, cost):
    n, a, b = len(cost), *k.shape[:2]
    m = np.array([first_piece(row) for row in k])
    close(gram(m), np.eye(n))
    # Use independently completed first and conditional second unitaries.
    v = extend(np.eye(a*n, n), m.reshape(a*n, n), np.tile(cost, a))
    actual = np.empty_like(k)
    for r in range(a):
        x = np.eye(b*n, n)@m[r]
        w = extend(x, k[r].reshape(b*n, n), np.tile(cost, b))
        actual[r] = (w[:, :n]@v[r*n:(r+1)*n, :n]).reshape(b, n, n)
    close(actual, k)
    return actual


def passive(rng, n, a, b, costs):
    k = np.zeros((a, b, n, n), complex)
    for e in set(costs):
        ix = np.flatnonzero(costs == e)
        d = len(ix)
        # Force one or more singular outcomes in both readings.
        raw = random_iso(rng, (a-1)*(b-1)*d, d).reshape(a-1, b-1, d, d)
        for i, j in product(range(a-1), range(b-1)):
            k[i, j][np.ix_(ix, ix)] = raw[i, j]
    # Resolve one old label with a partly occupied subspace, leaving a nonzero nullspace.
    if n > 1:
        k[-1, -1] = k[0, 0]*np.eye(n)[0, :, None]
        k[0, 0] -= k[-1, -1]
    ab = build(k, costs)
    ba = build(k.swapaxes(0, 1), costs).swapaxes(0, 1)
    close(ab, ba)
    # Off-diagonal record blocks from both outputs on a purifying reference.
    psi, phi = ab.ravel()/np.sqrt(n), ba.ravel()/np.sqrt(n)
    charge = np.tile((costs[:, None]-costs).ravel(), a*b)
    close(psi*charge, 0)
    close(np.outer(psi, psi.conj()), np.outer(phi, phi.conj()))


def cases():
    for x, y in product(range(2), repeat=2):
        k = np.zeros((2, 2, 2, 2, 4, 4), complex)
        for s, t, a, b in product(range(2), repeat=4):
            v = 2*(a^(x*t))+(b^(y*s))
            k[s, t, a, b, v, v] = 1
        close(np.linalg.norm(k, axis=(-1, -2))**2/4, .25)
        for r, h in ((k, x), (k.transpose(1, 0, 3, 2, 4, 5), y)):
            m = np.array([gram(row) for row in r.reshape(-1, 2, 4, 4)]).reshape(2, 2, 2, 4, 4)
            label = m.reshape(-1, 4, 4)/4
            close(label.sum(axis=0), np.eye(4))
            seen = np.einsum("staij,kji->stak", m, label)/4
            assert np.allclose(m[:, 0], m[:, 1]) == (h == 0)
            assert np.allclose(seen[:, 0], seen[:, 1]) == (h == 0)
            if not h:
                for s in range(2):
                    close([first_piece(row) for row in r[s, 0]],
                          [first_piece(row) for row in r[s, 1]])
                    for t in range(2):
                        build(r[s, t], np.array([0, 2, 5, 7]))


if __name__ == "__main__":
    rng = np.random.default_rng(817)
    for n in range(1, 8):
        for a, b in [(2, 3), (4, 2), (3, 4)]:
            for costs in (np.zeros(n), np.arange(n) % 3):
                passive(rng, n, a, b, costs)
    cases()
    print("42 coherent singular two-order extensions and all four possible order decisions on identical uniform records")
