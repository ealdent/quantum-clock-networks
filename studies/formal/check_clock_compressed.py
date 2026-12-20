"""An energy-preserving reduction to the occupied direction at each value.

Compare full complex matrices in a joint system with degeneracies and
check the count of integer labels independently using small tuples.
Large counts use exact integer arithmetic and polynomial root sums.
"""
from collections import defaultdict
from itertools import product
from math import prod

import numpy as np

from check_clock_grouped import random_effects
from check_clock_offset import close, operator
from check_clock_spectrum import F


def dense(rng):
    """The probe is coherent on both sides of each repeated energy."""
    E = np.array([0, 0, 1, 1, 1, 2, 3])
    values, group = np.unique(E, return_inverse=True)
    r = operator(len(E), rng)[:, 0]
    B = np.eye(len(values))[group]
    s = np.sqrt(abs(r)**2 @ B)
    V = r[:, None]*B/s
    close(V @ s, r)
    close(V.conj().T @ V, np.eye(len(values)))
    close(V*values, E[:, None]*V)
    for exponent in (0, 1, 2, 3):
        close(abs(r)**2 @ E**exponent, s**2 @ values**exponent)
    # A three-level system has resonances with several different groups.
    X = np.arange(3)
    H = np.add.outer(X, E).ravel()
    L = np.add.outer(X, values).ravel()
    U = np.kron(np.eye(3), V)
    v = np.kron(np.eye(3), r[:, None])
    w = np.kron(np.eye(3), s[:, None])
    close(U @ w, v)
    close(H[:, None]*U, U*L)
    T = np.zeros((4, len(H), len(H)), complex)
    for level in np.unique(H):
        ind = np.where(H == level)[0]
        T[:, ind[:, None], ind] = random_effects(len(ind), len(T), rng)
    small = U.conj().T @ T @ U
    close(T*H, H[:, None]*T)
    close(small*L, L[:, None]*small)
    close(small.sum(axis=0), np.eye(len(L)))
    assert np.linalg.eigvalsh(small).min() > -1e-12
    M = v.conj().T @ T @ v
    close(w.conj().T @ small @ w, M)
    assert abs(M[0, 0, 1]) > .001
    # Replacing the state by one arbitrary ket per energy loses information.
    first = np.array([np.where(group == k)[0][0] for k in range(len(values))])
    wrong = np.kron(np.eye(3), (np.eye(len(E))[:, first] @ s)[:, None])
    assert np.linalg.norm(wrong.conj().T @ T @ wrong - M) > .01
    print(f"joint effects {len(T)}   joint dimension {len(H)} -> {len(L)}   all matrix entries match")


C = [2*(-f[1])-5*(len(f)-1) for f in F]
DEGREE = [len(f)-1 for f in F[5:]]


def capacity(n):
    ways = [n**d-(n-1)**d for d in DEGREE]
    count = prod(ways)
    return (13*(n-1)+1)*count + sum(
        abs(c)*(n-1)**d*(count//w) for c, d, w in zip(C[5:], DEGREE, ways))


def enumerate_shapes(n, d):
    buckets = defaultdict(set)
    for x in product(range(n), repeat=d):
        buckets[tuple(v-x[-1] for v in x[:-1])].add(x[-1])
    assert len(buckets) == n**d-(n-1)**d
    spare = []
    for labels, slots in buckets.items():
        assert slots == set(range(min(slots), max(slots)+1))
        assert min(slots) == -min(0, *labels)
        assert max(slots) == n-1-max(0, *labels)
        spare.append(len(slots)-1)
    assert sum(spare) == (n-1)**d
    return spare


def by_width(n):
    """Convolve shapes by how far their common height can still move."""
    coins = {sum(c*x for c, x in zip(C[:5], y)) for y in product(range(n), repeat=5)}
    assert coins == set(range(-9*(n-1), 4*(n-1)+1))
    hist = {0: 1}
    for c, d in zip(C[5:], DEGREE):
        more = defaultdict(int)
        for w in enumerate_shapes(n, d):
            extra = {a+c*h for a in coins for h in range(w+1)}
            assert len(extra) == len(coins)+abs(c)*w
            for i, k in hist.items():
                more[i+abs(c)*w] += k
        hist = more
    bound = sum(k*(len(coins)+w) for w, k in hist.items())
    assert bound == capacity(n)
    assert bound <= min(n**28, (20*(n-1)+1)*(2*n-1)**17)
    print(f"length {n}   integer labels {bound}   array {n**28}")


def prices(rng):
    """Independently order the energy factors and compare the real value."""
    roots = [np.sort(np.roots(f)) for f in F]
    assert C == [-5, -3, -1, 1, 3, 1, 1, -1, 1, 2, 1]
    for levels in (1, 2, 3, 263, 393):
        space = rng.integers(0, levels, (100, 28))
        cols = np.split(space, np.cumsum([len(r) for r in roots])[:-1], axis=1)
        exact = space @ (np.concatenate(roots)-2.5)
        units = sum(c*v[:, -1] for c, v in zip(C, cols))
        assert max(abs(units)) <= 10*(levels-1)
        code = units/2 + sum((v[:, :-1]-v[:, -1:]) @ (r[:-1]-2.5)
                             for v, r in zip(cols[5:], roots[5:]))
        close(exact/levels, code/levels)
    for length, want in (
            (393, 1963358906549983334527748040334350296047138671397153),
            (263, 1405683107673021919362381188951716355836913055833)):
        assert capacity(length) == want
        assert want <= 40230*length**18
        print(f"length {length}   dimension at most {want}   log2 bound {np.log2(float(want)):.6f}")


if __name__ == "__main__":
    generator = np.random.default_rng(311997)
    dense(generator)
    for size in range(1, 7):
        by_width(size)
    prices(generator)
    print("PASS: state, joint effects, Vieta encoding and integer counts")
