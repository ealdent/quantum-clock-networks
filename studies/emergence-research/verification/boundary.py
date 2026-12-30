"""Sharp prediction examples. Integer operations in an orthonormal local basis.
For the last check switch to the energy basis and off-grid dates.
"""
from fractions import Fraction as F
from math import sqrt

import numpy as np


def family(n, last=3, even=False):
    """Return twice the tests and the half-turn as integer matrices."""
    d = 1 + 2*(n-1) + last
    p = np.zeros((d, d), dtype=object)
    turn = np.eye(d, dtype=object)
    flip = np.array([[0, -1], [-1, 0]], dtype=object)
    for j in range(n):
        k = 2*j
        p[k:k+2, k:k+2] = 1
        if j < n-1:
            turn[k+1:k+3, k+1:k+3] = flip
    if last == 1:
        turn[-1, -1] = 1 if even else -1
    else:
        turn[-last:d-last+2, -last:d-last+2] = flip
        if last == 3:
            turn[-1, -1] = -1
    plus, minus = p.copy(), p.copy()
    if last == 3:
        plus[-2, -2], minus[-1, -1] = 2, 2
    if last == 2:
        plus[-1, -1] = 2
    for q in (plus, minus):
        assert np.array_equal(q@q, 2*q) and np.array_equal(q, q.T)
    assert np.array_equal(turn@turn, np.eye(d, dtype=int))
    return plus, minus, turn


def transcript(n):
    p, q, t = family(n)
    d = 2*n+2
    assert p.trace() == q.trace() == 2*(n+1)
    g = np.eye(d, dtype=object)[0]
    mask = np.stack([p, t@p@t])
    other = np.stack([q, t@q@t])
    # Each row is the unnormalized branch vector scaled by 2^k.
    z = g[None, :]
    for j in range(n):
        a, b = mask[j % 2], other[j % 2]
        assert np.array_equal(z@a, z@b)
        z = np.vstack([z@a, 2*z-z@a])
        assert sum((z*z).flat) == 4**(j+1)
    # The next joint yes probability changes by exactly 1/4^n in every branch.
    x, y = z@mask[n % 2], z@other[n % 2]
    gaps = (x*x-y*y).sum(axis=1)
    assert all(v == 4 for v in gaps)
    assert F(sum(gaps), 4**(n+1)) == F(1, 2**n)
    assert all((v*v).sum() > 0 for v in z)


def bias(T, V, k):
    # S = (T+V T V)/2 - I, T=2P, hence M=2S
    M = T+V@T@V-2*np.eye(len(T), dtype=object)
    z = np.eye(len(T), dtype=object)[0]
    out = []
    for i in range(1, k+1):
        z = M@z
        out.append(F(int(z[0]), 2**i))
    return out


def moment_bound(n):
    for last in [1, 2, 3]:
        p, q, t = family(n, last)
        t2 = family(n, last, True)[2]
        k = 2*n+(last != 1)
        x, y = bias(p, t, k), bias(q, t2, k)
        assert x[:-1] == y[:-1] and abs(x[-1]-y[-1]) == F(1, 2**(k-2))


def relative_history(n):
    # In the compressed tridiagonal matrices, rescale the generator by 4.
    common = np.zeros((n+1, n+1), dtype=object)
    for i in range(n-1):
        common[i, i+1] = common[i+1, i] = -1
    diag = [F(0)] + [F(4*j-1, 2) for j in range(1, n)] + [F(2*n)]
    for i in range(n):
        common[i, i] = 2*(diag[i]+diag[i+1])
    common[n, n] = 8*n
    other = common.copy()
    other[-1, -2] = other[-2, -1] = -2
    a = b = np.eye(n+1, dtype=object)[0]
    for _ in range(2*n):
        assert a[0] == b[0]
        a, b = common@a, other@b
    assert b[0]-a[0] == 4


def energy_basis(n):
    d = 2*n+2
    v = np.eye(d)
    for j in range(1, n):
        s = 2*j-1
        v[s:s+2, s:s+2] = np.array([[1, 1], [1, -1]])/sqrt(2)
    a = 1/sqrt(2)
    v[-3:, -3:] = [[.5, .5, a], [a, -a, 0], [.5, .5, -a]]
    assert np.allclose(v.T@v, np.eye(d))
    p, q, z = family(n)
    assert np.allclose(v @ z.astype(float) @ v.T, np.diag((-1)**np.arange(d)))
    return [v @ T.astype(float) @ v.T/2 for T in (p, q)]


def off_grid(n, rng):
    p, q = energy_basis(n)
    d = len(p)
    for _ in range(60):
        x = y = np.eye(d)[0]
        for t, sign in zip(rng.normal(size=n), rng.choice(2, n)):
            u = np.exp(-1j*t*np.arange(d))
            a, b = u*(p@(u.conj()*x)), u*(q@(u.conj()*y))
            x, y = (a, b) if sign else (x-a, y-b)
            assert np.linalg.norm(x-y) < 3e-14


def main():
    rng = np.random.default_rng(80311)
    for n in range(1, 11):
        transcript(n)
        moment_bound(n)
        relative_history(n)
        off_grid(n, rng)
    print("PASS n=1..10, all 2046 prefixes, exact TV 2^-n and parity bias 2^(2-k)")
    print("PASS first compressed moment difference at 2n; 600 off-grid schedules")


if __name__ == "__main__":
    main()
