"""Which other register can guess an earlier pattern?

Construct the raw state from one-fault masks and the parity rule. Keep
one full row per visible word. Sum over the hidden lamp in two bases.
No trajectories or random sampling are used.
"""
from math import sqrt

import numpy as np

if not __debug__:
    raise RuntimeError("Enable assertions")


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-12, rtol=0)


def compare(n):
    m = 1 << n
    masks = [a for a in range(m) if sum(((a >> i) ^ (a >> ((i+1) % n)) ^
                                         (i == n-1)) & 1 for i in range(n)) == 1]
    length = len(masks)
    assert length == 2*n
    loc = {a: i for i, a in enumerate(masks)}
    lamp = np.arange(m)
    hadamard = np.array([[1.0]])
    for _ in range(n):
        hadamard = np.kron(hadamard, np.array([[1., 1.], [1., -1.]])/sqrt(2))
    # With the two persistent bits decoded, the ordinary parity is a AND lamp.
    z = np.vstack([hadamard[:, a & lamp] for a in masks])
    x = z @ hadamard.T
    close(z @ z.T, x @ x.T)
    close((abs(x)**2).sum(axis=1), 1.)
    close((abs(z)**2).sum(axis=1), 1.)
    # Check the zero outcomes from the two local comparisons, including
    # every value of the unobserved data. No full notebook guess is used.
    for a in masks:
        for t in range(m):
            row = loc[a]*m+t
            close(x[row], (lamp == (a & t)).astype(float))
            for j in range(n):
                bit = 1 << j
                if a & bit == 0:
                    close(z[row], z[loc[a]*m+(t ^ bit)])
                if t & bit == 0 and a ^ bit in loc:
                    close(z[row], z[loc[a ^ bit]*m+t])

    # Rows below index the actual pattern. Columns are proposed patterns.
    near = np.array([[(a ^ b).bit_count() == 1 for b in masks] for a in masks])
    poorer = near & np.array([[b.bit_count() < a.bit_count() for b in masks] for a in masks])
    tasks = (np.eye(length, dtype=int), near, poorer)

    def choose(weights):
        return [int(round((weights.T @ task).max(axis=1).sum())) for task in tasks]

    def counts(state):
        return (abs(state)**2).reshape(length, m, m).sum(axis=1)

    table = np.array([[(s & a == s) * (1 << (n-a.bit_count())) for s in lamp]
                      for a in masks])
    close(counts(x), table)
    close(counts(z), np.ones((length, m)))
    optimum = choose(table)
    assert choose(counts(x)) == optimum
    assert choose(counts(z)) == [m, 2*m, 2*m]
    if n == 6:
        assert optimum == [364, 449, 364]
    print(f"{n} cells, {length*m:3d} words   lamps {m:2d} {2*m:3d} {2*m:3d}"
          f"   signs {optimum[0]:3d} {optimum[1]:3d} {optimum[2]:3d}")


if __name__ == "__main__":
    print("Best counts in order: current, either neighbour, immediately poorer")
    for size in range(3, 7):
        compare(size)
