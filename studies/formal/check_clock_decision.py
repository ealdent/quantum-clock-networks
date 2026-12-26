"""Test every phase and score for the Bell example and a separate stationary ladder.

The first calculation uses all four pairs of local measurements and compares
binomial counts with the exponential certificate. The second diagonalizes the
bypass readout explicitly. The two experiments have different scoring rules.
"""
from itertools import product
from math import ceil, comb, log

import numpy as np

from check_clock_pairing import dm, energy, pair, pinch, same, state
from check_clock_visibility import detector


def questions(m):
    return list(product(range(m), repeat=2))


def local_readings():
    effects = []
    for z, w in [(1, 1), (1j, -1j), (1j, 1), (-1, -1j)]:
        left, right = [detector(energy, 2, 1, phase) for phase in (z, w)]
        effects.append([np.kron(e, f) for e, f in product(left, right)])
    return np.array(effects)


def law(m, tests):
    # A command i acts on the excited local level by exp(pi i sqrt(-1)/m).
    # Equal sums give identical probabilities, independently of the difference.
    order = np.arange(16).reshape(2, 2, 2, 2).transpose(0, 2, 1, 3).ravel()
    probabilities = []
    for h in range(2*m-1):
        angle = np.pi*h/m
        source = np.kron(pair(np.exp(1j*angle)), pair(1))
        lab = source[np.ix_(order, order)]
        matrix = np.einsum("ab,tsba->ts", lab, tests)
        same(matrix.imag, 0)
        same(matrix.sum(axis=1), 1)
        same(matrix[:, 0] + matrix[:, 1], .5)
        same(matrix[:, 0], matrix[:, 3])
        same(matrix[:, 1], matrix[:, 2])
        p = (matrix[:, 0] + matrix[:, 3]).real
        same(p, .5 + .25*np.array([np.cos(angle)]*2 + [np.sin(angle)]*2))
        probabilities.append(p)
    return np.array(probabilities)


def max_overlap(m, p):
    # Rivals have the same difference, distinct sums of the same parity.
    # Conversely each such pair of sums fits difference zero or one.
    u, v = p[:, None, :], p[None, :, :]
    r = (np.sqrt(u*v) + np.sqrt((1-u)*(1-v))).prod(axis=2)
    return max(r[i, j] for i in range(2*m-1) for j in range(i+2, 2*m-1, 2))


def count_score(m, n, p):
    counts = np.arange(2*n+1)
    coeff = np.array([comb(2*n, i) for i in counts], dtype=float)
    # Two repeats of each axis per sheet, with all sign multiplicities included.
    likelihood = p[:, ::2, None]**counts * (1-p[:, ::2, None])**(2*n-counts)
    mass = np.einsum("ij,ik,j,k->ijk", likelihood[:, 0], likelihood[:, 1], coeff, coeff)
    same(mass.sum(axis=(1, 2)), 1)
    total = 0
    for d in range(1-m, m):
        rows = mass[[i+j for i, j in questions(m) if i-j == d]]
        best = rows.max(axis=0)
        # Conservatively count near-ties as failures.
        unique = (rows >= best*(1-1.e-11)).sum(axis=0) == 1
        total += best[unique].sum()
    return total/m**2


def ladder(k):
    # Occupied basis vectors |a,a> have zero total energy. The complement
    # receives a definite extra outcome, which never occurs on this input.
    h = np.arange(k)
    energy = np.subtract.outer(h, h).ravel()
    start = np.eye(k).ravel()/np.sqrt(k)
    rho = dm(start)
    state(rho)
    same(pinch(rho, energy), rho)
    base = np.exp(2j*np.pi*np.outer(h, h)/k)/np.sqrt(k)
    columns = np.zeros((k*k, k), dtype=complex)
    columns[::k+1] = base
    effects = np.array([dm(col) for col in columns.T])
    complement = np.eye(k*k) - effects.sum(axis=0)
    same(complement, np.diag((energy != 0).astype(float)))
    same(pinch(effects, energy), effects)
    for i in range(13):
        rotated = start * np.repeat(np.exp(2j*np.pi*i*h/k), k)
        p = np.einsum("ab,tba->t", dm(rotated), effects)
        same(p, np.eye(k)[i % k])
    for m in range(1, 14):
        codes = {}
        for i, j in questions(m):
            # For each given difference decode the smallest admissible pair.
            codes.setdefault((i-j, i % k), (i, j))
        hits = [(i, j) for i, j in questions(m) if codes[(i-j, i % k)] == (i, j)]
        assert hits == [(i, j) for i, j in questions(m) if min(i, j) < k]
        assert len(hits) == m*m - max(0, m-k)**2


def main():
    tests = local_readings()
    print("Bell sources and four fixed local comparison pairs per repeat")
    for m in (2, 3, 4, 8, 16, 32, 64):
        p = law(m, tests)
        r = max_overlap(m, p)
        assert 0 < r < 1
        n = ceil(log(.01/(m-1))/log(r))
        assert (m-1)*r**n <= .01 < (m-1)*r**(n-1)
        print(f"m={m:2d}   r={r:.8f}   repeats for 99% bound={n:5d}   stationary cap={(2*m-1)/m**2:.6f}")
        if m <= 8:
            for j in (1, 2, 4, 8, 16, 32, 64, n):
                score = count_score(m, j, p)
                assert 1-(m-1)*r**j-1.e-11 <= score <= 1+1.e-11
            print(f"  Pass probability by summing all count pairs at n={n} is {score:.7f}.")
    for k in range(1, 11):
        ladder(k)
    print("Separate guessing test. All 130 grid and bypass-size combinations attain the level bound.")


if __name__ == "__main__":
    main()
