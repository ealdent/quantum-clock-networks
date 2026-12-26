"""Finite records, arbitrary energy degeneracy and a weighted stationary alternative."""
from math import comb

import numpy as np

from check_clock_pairing import dm, pinch, same


def compare(n):
    k = np.arange(n+1)
    prob = np.array([comb(n, int(i)) for i in k], dtype=float)/float(2**n)
    spread = np.sqrt(n)/2
    h = 1 + ((k-n/2)/spread)**2
    same(h @ prob, 2)
    c = (1/h).sum()
    assert c <= 4*spread
    alternative = h*prob / 2
    same(alternative.sum(), 1)
    # The supported vector in each energy has multiplicity one after
    # choosing the direction of the projection of the pure input.
    same((prob/alternative).sum(), 2*c)
    if n <= 64:
        gap = np.diag(2*c*alternative) - dm(np.sqrt(prob))
        assert np.linalg.eigvalsh(gap)[0] > -2e-12
    optimum = np.sqrt(prob).sum()**2
    assert optimum <= 2*c + 2e-12
    if n in (1, 4, 16, 64, 256, 704):
        print(f"{n:3d} pairs   universal {4*np.sqrt(n):10.5f}   "
              f"weighted {2*c:10.5f}   sector optimum {optimum:10.5f}")


def general(rng):
    x = np.array([0, 1, 1, 3])
    y = np.array([-2, -1, 0, 0, 1])
    energy = np.add.outer(x, y).ravel()

    def state(d):
        a = rng.normal(size=(d, d)) + 1j*rng.normal(size=(d, d))
        return a @ a.conj().T / np.linalg.norm(a)**2

    def chance(r, t, e):
        return np.trace(np.kron(r, t) @ e).real

    for _ in range(100):
        r, t = state(len(x)), state(len(y))
        e = pinch(state(len(energy)), energy)
        a, b = pinch(r, x), pinch(t, y)
        same(chance(a, t, e), chance(a, b, e))
        assert chance(r, t, e) <= 3*chance(a, b, e)+2e-12
        assert np.linalg.eigvalsh(3*a-r)[0] > -2e-12


if __name__ == "__main__":
    general(np.random.default_rng(237749))
    print("100 mixed-state tests with degenerate local energy levels and independent meters.")
    print("Multiplicative factors bounding proposed probability divided by stationary probability.")
    for size in (*range(1, 65), 256, 704):
        compare(size)
