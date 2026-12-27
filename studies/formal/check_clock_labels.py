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
    comparisons = []
    for a in masks:
        for t in range(m):
            row = loc[a]*m+t
            close(x[row], (lamp == (a & t)).astype(float))
            for j in range(n):
                bit = 1 << j
                if a & bit == 0:
                    comparisons.append((row, loc[a]*m+(t ^ bit)))
                    close(z[row], z[loc[a]*m+(t ^ bit)])
                if t & bit == 0 and a ^ bit in loc:
                    comparisons.append((row, loc[a ^ bit]*m+t))
                    close(z[row], z[loc[a ^ bit]*m+t])

    # Rows below index the actual pattern. Columns are proposed patterns.
    near = np.array([[(a ^ b).bit_count() == 1 for b in masks] for a in masks])
    poorer = near & np.array([[b.bit_count() < a.bit_count() for b in masks] for a in masks])
    tasks = (np.eye(length, dtype=int), near, poorer)

    def best_counts(weights):
        return np.array([(weights.T @ task).max(axis=1).sum() for task in tasks])

    def choose(weights):
        scores = best_counts(weights)
        close(scores, np.rint(scores))
        return [int(round(k)) for k in scores]

    def counts(state):
        return (abs(state)**2).reshape(length, m, -1).sum(axis=1)

    table = np.array([[(s & a == s) * (1 << (n-a.bit_count())) for s in lamp]
                      for a in masks])
    close(counts(x), table)
    close(counts(z), np.ones((length, m)))
    optimum = choose(table)
    assert choose(counts(x)) == optimum
    assert choose(counts(z)) == [m, 2*m, 2*m]
    # An alternative state with a weak record of the actual mask in a
    # separate set of outcomes and slightly nonuniform visible weights.
    leaked = np.repeat(np.eye(length), m, axis=0)
    state = np.column_stack((sqrt(1-1e-6)*x, .001*leaked))
    state *= np.sqrt(np.repeat([1.001 if a & 1 else .999 for a in masks], m))[:, None]
    mass = (abs(state)**2).sum(axis=1)
    close(mass.sum(), length*m)
    i, j = np.array(comparisons).T
    worst = ((abs(state[i]-state[j])**2).sum(axis=1)/(2*(mass[i]+mass[j]))).max()
    assert 0 < worst < 1e-6 and 1 < mass.max() < 1.002
    achieved = best_counts(counts(state))/(length*m)
    limit = mass.max()*(np.array(optimum)/(length*m) + 4*n*sqrt(worst))
    assert np.all(achieved <= limit + 2e-12)
    if n == 6:
        assert optimum == [364, 449, 364]
        assert achieved[2] < limit[2] < 1.002*(364/768 + 24*.001) < .5
        print(f"Nonuniform six-cell control: worst conditional rejection {worst:.9f},"
              f" poorer guess {achieved[2]:.6f}, upper bound {limit[2]:.6f}")
    print(f"{n} cells, {length*m:3d} words   lamps {m:2d} {2*m:3d} {2*m:3d}"
          f"   signs {optimum[0]:3d} {optimum[1]:3d} {optimum[2]:3d}")


if __name__ == "__main__":
    print("Best counts in order: current, either neighbour, immediately poorer")
    for size in range(3, 7):
        compare(size)
