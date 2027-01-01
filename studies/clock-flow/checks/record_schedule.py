"""Reconstruct finite quantum records for every permitted ordering in small examples."""
from itertools import permutations
import numpy as np


def close(a, b):
    np.testing.assert_allclose(a, b, atol=3e-8, rtol=3e-8)


def adj(x):
    return x.conj().T


def random_isometry(rng, rows, cols):
    return np.linalg.qr(rng.normal(size=(rows, cols))+1j*rng.normal(size=(rows, cols)))[0]


def table(rng, n, d, passive):
    # Each record splits with a fresh instrument keyed by only the available bits.
    # The initial test has a nontrivial nullspace.
    k = np.zeros((1 << n, 1 << n, d, d), complex)
    k[:, 0] = np.eye(d)
    for j in range(n):
        for r in range(1 if passive else 2 << j):
            take = np.ones(1 << n, bool) if passive else (np.arange(1 << n) % (2 << j) == r)
            for a in range(1 << j):
                w = random_isometry(rng, 2*d, d).reshape(2, d, d)
                if j == 0:
                    v = random_isometry(rng, d, d)
                    p = v[:, :d//2]@adj(v[:, :d//2])
                    w = np.array([p, np.eye(d)-p])
                before = k[take, a].copy()
                for bit in (0, 1):
                    k[take, a+(bit << j)] = w[bit]@before
    return k


def effects(k, subset):
    masks = np.arange(len(k)) & subset
    return np.einsum('yr,xyki,xykj->xrij', np.eye(len(k))[masks], k.conj(), k, optimize=True)


def passes(e, subset):
    return np.allclose(e, e[np.arange(len(e)) & subset], atol=1e-9, rtol=1e-9)


def reconstruct(k, eff, order):
    n, d = len(k), k.shape[-1]
    prev = np.zeros_like(k)
    prev[:, 0] = np.eye(d)
    sub = 0
    for site in order:
        new = sub | (1 << site)
        ev = eff[new]
        vals, vecs = np.linalg.eigh(ev)
        root = np.sqrt(np.where(vals < 1e-12, 0., vals))
        nxt = (vecs*root[..., None, :])@vecs.swapaxes(-2, -1).conj()
        if new == n-1:
            nxt = k
        source = np.arange(n) & new
        out = np.zeros_like(k)
        for r in np.unique(source):
            keep = source == r
            for b in np.unique(np.arange(n) & sub):
                # A single unitary works for every setting extending r.
                x = np.eye(2*d, d)@prev[r, b]
                y = nxt[r, [b, b | (1 << site)]].reshape(2*d, d)
                close(adj(x)@x, adj(y)@y)
                u, _, vh = np.linalg.svd(y@adj(x))
                w = u@vh
                close(adj(w)@w, np.eye(2*d))
                out[keep, b] = w[:d, :d]@prev[keep, b]
                out[keep, b | (1 << site)] = w[d:, :d]@prev[keep, b]
        close(out, nxt)
        prev, sub = out, new
    close(prev, k)


def check(k, n, passive):
    e = [effects(k, a) for a in range(1 << n)]
    good = {a for a, m in enumerate(e) if passes(m, a)}
    assert all(a & b in good for a in good for b in good)
    expected = set(range(1 << n)) if passive else {(1 << j)-1 for j in range(n+1)}
    assert good == expected
    for order in permutations(range(n)):
        sub = 0
        for j in order:
            sub |= 1 << j
            if sub not in good:
                break
        else:
            reconstruct(k, e, order)


if __name__ == "__main__":
    rng = np.random.default_rng(1041)
    for d in (2, 3, 4):
        for n in (2, 3, 4):
            for passive in (False, True):
                check(table(rng, n, d, passive), n, passive)
    print("18 complex multi-record families, singular branches, all cut tests and 105 complete circuit reconstructions")
