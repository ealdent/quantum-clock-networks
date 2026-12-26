"""Static two-port experiment. Construct the graph by joining equal exposed
bits. Independently build the unrestricted flag and spin Hamiltonian
including all pointer sectors. No simulation step or prepared state.
"""
from itertools import product
from math import cos, pi

import numpy as np
from scipy.sparse.csgraph import connected_components

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=0, atol=3e-11)


def bit(a, i):
    return (a >> i) & 1


def faults(a, n):
    return [i for i in range(n) if bit(a, (i-1) % n) ^ bit(a, i) ^ (i == 0)]


def records(q, a, i):
    """Possible values of the two ports of a locally active record."""
    return [(x, y) for x, y in product(range(2), repeat=2)
            if x ^ y == bit(q, i) * bit(a, i)]


def edge(H, u, v):
    H[u, u] += 1
    H[v, v] += 1
    H[u, v] -= 1
    H[v, u] -= 1


def words(n, q):
    labels = []
    for a in range(1 << n):
        bad = faults(a, n)
        if len(bad) == 1:
            i, = bad
            labels.extend((a, i, x, y) for x, y in records(q, a, i))
    assert len(labels) == 4*n
    return labels


def notebook(n, q):
    labels = words(n, q)
    L = np.zeros((4*n, 4*n))
    # No ordering of the legal flag patterns. Compare every pair.
    for u, (a, i, x, y) in enumerate(labels):
        for v, (b, j, r, s) in enumerate(labels[:u]):
            if (a ^ b).bit_count() != 1:
                continue
            k = (a ^ b).bit_length() - 1
            if (i == k and y == r) or (j == k and s == x):
                edge(L, u, v)
    close(np.diag(L), 2.)
    components, names = connected_components(L, directed=False)
    odd = q.bit_count() % 2
    assert components == 2-odd
    assert np.all((names[::2] == names[1::2]) == bool(odd))
    plus = np.kron(np.eye(2*n), np.full((2, 2), .5))
    basis = np.kron(np.eye(2*n), np.array([[1.], [-1.]])/np.sqrt(2))
    close(L @ plus, plus @ L)
    lower = 2-2*cos(pi/(2*n))
    gap = np.linalg.eigvalsh(basis.T @ L @ basis)[0]
    close(gap, odd*lower)
    mu = 1/(2*n*n)
    H = L + mu*plus
    values, vectors = np.linalg.eigh(H)
    close(values[0], odd*mu)
    v = vectors[:, 0]
    close(v**2, 1/(4*n))
    close(plus @ v, odd*v)
    # The same state is stationary for *every* setting, even when excited.
    close(H @ np.ones(4*n), mu)
    if odd:
        close(np.linalg.eigvalsh(L + lower*plus)[:3], lower)
        above, w = np.linalg.eigh(L + 1.1*lower*plus)
        close(above[0], lower)
        close(plus @ w[:, 0], 0.)
    return H, v


def physical(n, q):
    """All 4^n configurations, including occupied idle spins and extra faults.
    Each pointer string gives a block because pointers have diagonal couplings.
    """
    m, d = 1 << n, 4**n
    raw = np.zeros((d, d))
    projections = np.zeros((n, d, d))
    active = np.zeros((n, d))
    for a in range(m):
        bad = faults(a, n)
        for r in range(m):
            u = m*a + r
            raw[u, u] += 2*(len(bad)-1 + sum(bit(r, i) for i in range(n) if i not in bad))
            for i in bad:
                active[i, u] = 1
                projections[i, u, [u, u ^ (1 << i)]] = .5
                j = (i+1) % n
                if j in bad:
                    continue
                # Move the location of the failed bond in the local comparison.
                # Only the two adjacent spins and the flag at i can differ.
                b = a ^ (1 << i)
                t = r & ~(1 << i | 1 << j)
                t |= bit(r, j) << i
                t |= (bit(r, i) ^ (bit(q, i) & bit(a, i))) << j
                edge(raw, u, m*b+t)
    for P in projections:
        close(P.T, P)
        close(P @ P, P)
    mu = 1/(2*n*n)
    raw += mu * projections.sum(axis=0)
    idx = [m*a+(x << i) for a, i, x, _ in words(n, q)]
    extras = sorted(set(range(d))-set(idx))
    small, v = notebook(n, q)
    close(raw[np.ix_(idx, idx)], small)
    close(raw[np.ix_(idx, extras)], 0.)
    assert np.linalg.eigvalsh(raw[np.ix_(extras, extras)])[0] >= 2-1e-12
    odd = q.bit_count() % 2
    ground = np.zeros(d)
    ground[idx] = v
    close(raw @ ground, odd*mu*ground)
    for z in product(range(2), repeat=n):
        strain = sum(x != z[i-1] for i, x in enumerate(z))
        H = raw + strain*np.eye(d)
        for i, value in enumerate(z):
            P = projections[i]
            H += np.diag(active[i])-P if value else P
        values = np.linalg.eigvalsh(H)
        if all(x == odd for x in z):
            close(values[0], odd*mu)
            assert values[1] > values[0]+1e-10
            close(H @ ground, values[0]*ground)
        else:
            assert values[0] >= odd*mu+mu-1e-11
        if all(z):
            # The all-plus witness is an eigenstate even with the pointers.
            common = np.zeros(d)
            common[idx] = 1
            close(H @ common, mu*common)


if __name__ == "__main__":
    settings = blocks = 0
    for size in range(2, 9):
        for setting in range(1 << size):
            settings += 1
            if size <= 4:
                physical(size, setting)
                blocks += 1 << size
            else:
                notebook(size, setting)
    print(f"2..8 cells: all {settings} local settings, compatible partners, components and sign spectra")
    print(f"2..4 cells: all {blocks} pointer blocks including illegal flag and spin configurations")
    for q in (63, 31):
        operator, psi = notebook(6, q)
        prob = ((psi[::2]+psi[1::2])**2).sum()/2
        assert abs(prob - q.bit_count() % 2) < 1e-12
        print(f"6 cells {q:06b}: raw probability {psi[0]**2:.8f} per word, "
              f"energy {abs(psi @ operator @ psi):.8f}, plus {prob:.8f}")
    print(f"6 cells: lower bound {1/36:.8f}, exact sign threshold {2-2*cos(pi/12):.8f}")
