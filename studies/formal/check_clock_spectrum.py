"""Full preparation spectrum, including unused bank and illegal flag sectors.

Check the integer characteristic factors of each legal five-word block,
then compare the predicted multiplicities to the complete operator with
complex sources and with definite choices. The free bank energy is excluded.
"""
from math import prod

import numpy as np
from scipy.linalg import block_diag

from check_clock_offset import (ALLOWED, EDGES, WORDS, actions, close, comparison,
                                offsets, operator, pin, private, sectors)


# In descending powers. A and B can be exchanged.
F = [[1, -j] for j in range(5)] + [
    [1, -8, 18, -10], [1, -8, 16, -2],
    [1, -12, 51, -92, 64, -11], [1, -13, 60, -118, 91, -18],
    [1, -11, 38, -44, 12], [1, -8, 13, -4],
]
FACTORS = {(0, 0): [0, 2, 5], (0, 1): [1, 2, 6],
           (1, 0): [7], (1, 1): [8],
           (2, 0): [3, 9], (2, 1): [3, 4, 10]}


def flag_block(p, q, r):
    delta = np.eye(8, dtype=int)
    G = np.diag([(1-a)*p+(1-b)*q+(i not in ALLOWED)+r*(i == 0)
                 for i, (a, b, _) in enumerate(WORDS)])
    for i, j in EDGES:
        G += np.outer(delta[i]-delta[j], delta[i]-delta[j])
    return G


def polynomial(U):
    """Newton's identities over the integers. All matrices are 5 by 5."""
    tr = [int(np.trace(np.linalg.matrix_power(U, k))) for k in range(1, 6)]
    co = [1]
    for k in range(1, 6):
        t = -sum(co[j]*tr[k-j-1] for j in range(k))
        assert t % k == 0
        co.append(t//k)
    return co


def distinct():
    factors = set()
    for p, q, r in np.ndindex(2, 2, 2):
        G = flag_block(p, q, r)
        c = [1]
        for j in FACTORS[p+q, r]:
            c = np.convolve(c, F[j]).tolist()
            factors.add(j)
        assert c == polynomial(G[np.ix_(ALLOWED, ALLOWED)])
        for i in [1, 3, 5]:
            assert 1 <= G[i, i] <= 3 and np.count_nonzero(G[i]) == 1
    assert factors == set(range(11))
    roots = np.sort(np.concatenate([np.roots(f) for f in F]))
    assert np.isrealobj(roots) and len(roots) == 28 and np.diff(roots).min() > 1e-5
    close(roots.sum(), 70.)
    close(roots@roots, 264.)
    close(np.sum((roots-2.5)**2), 89.)
    print("Distinct eigenvalues of the preparation term")
    for row in roots.reshape(-1, 4):
        print(" ".join(f"{k:.10f}" for k in row))
    print("count 28   sum 70   sum of squares 264   centered sum 89")
    return roots


def predicted(d, m):
    parts = []
    for p, q, r in np.ndindex(2, 2, 2):
        copies = prod([d-1 if p else 1, d-1 if q else 1, m-1 if r else 1])
        parts.extend(np.repeat(np.linalg.eigvalsh(flag_block(p, q, r)), copies))
    return np.sort(parts)


def full(d, n, rng, roots):
    m = n*n*d
    w = offsets(d, n)
    W = comparison(d, w)
    G = block_diag(*(actions(d, n, w, x, y, W)[0] for x, y in np.ndindex(d, d)))
    A = np.r_[np.arange(d)[::-1], np.arange(d, n)]
    B = np.arange(n)
    # A conserved label enables a smaller diagonalization in each sector.
    labels = np.tile(np.repeat((A[:, None]+B[None, :]).ravel(), d), 8*d*d)
    expected = predicted(d, m)
    for x, y in [(np.eye(d)[0], np.eye(d)[-1]),
                 (operator(d, rng)[:, 0], operator(d, rng)[:, 0])]:
        K = G + private(0, pin(x), m) + private(1, pin(y), m)
        ev = sectors(K, labels)
        close(ev, expected)
        idx = abs(ev[:, None]-roots[None, :]).argmin(axis=1)
        close(ev, roots[idx])
        assert len(np.unique(idx)) == (28 if d > 1 else 9 if n > 1 else 6)
    print(f"d={d}  bank={n}  dimension={len(expected)}  distinct={len(np.unique(idx))}")


if __name__ == "__main__":
    roots = distinct()
    rng = np.random.default_rng(711)
    for d, n in [(1, 1), (1, 2), (2, 2), (2, 3), (3, 3)]:
        full(d, n, rng, roots)
    print("PASS: integer factors and full eigenvalue multiplicities for both source choices")
