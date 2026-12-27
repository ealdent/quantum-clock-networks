"""Carrier test on the full one-token by one-payload position basis.

Positions are found from zero-penalty connected components of the
microscopic SWAP graph. The trace keeps all receiver failures.
"""
from math import sqrt

import numpy as np
from scipy.sparse.csgraph import connected_components

from check_clock_graph import OFF
from check_clock_token import raw, laplacian, rates


def carrier(n, target, data):
    basis, _, charge, links, valid = data
    size = len(basis)
    edges = []
    # The unoccupied site may hold the data only at its initial port, 0.
    waiting = np.array([[int(p != 0 and r is OFF) for p, r in enumerate(x)]
                        for x in basis])
    penalty = np.repeat(charge, n)+np.tile(waiting.flatten(), n)
    for a, b in links:
        x, y = basis[a % size], basis[b % size]
        move = list(range(n))
        if x != y:
            k, = [i for i in range(n) if x[i] != y[i]]
            assert x[k] is OFF and y[k] is not OFF
            prev = (k-1) % n
            if y[k][0][0] is not OFF and k != 0 and prev != target:
                move[prev], move[k] = k, prev
        edges.extend((n*a+p, n*b+q) for p, q in enumerate(move))
    h = laplacian(n*len(charge), edges, penalty)
    _, labels = connected_components(h, directed=False)
    clean, = np.flatnonzero(np.bincount(labels, weights=penalty) == 0)
    support = np.flatnonzero(labels == clean)
    assert np.max(abs(h @ (labels == clean).astype(float))) == 0
    assert len(support) == len(valid) and set(support//n) == set(valid.values())
    pos = support % n
    eta = rates(n, target)[1]
    assert sum(pos == target) / len(pos) == eta
    return pos


def trace(psi, target, pos):
    """Tensor split into reference, receiver, clocks, outside spin.

    Spin 0/1 is present on one side and the vacuum label 2 on the other.
    The other position labels are orthogonal whenever the carrier is absent.
    """
    joint = np.zeros((2, 3, len(pos), 3), dtype=complex)
    for k, x in enumerate(pos):
        if x == target:
            joint[:, :2, k, 2] = psi
        else:
            joint[:, 2, k, :2] = psi
    a = joint.reshape(6, -1)/sqrt(len(pos))
    return a @ a.conj().T


def witness(rho):
    return (2*rho[0, 4] - rho[1, 1] - rho[3, 3]).real


def check(n):
    data = raw(n, (0,)*n, (0,))
    rng = np.random.default_rng(209)
    epr = np.eye(2)/sqrt(2)
    tests = [epr]
    for _ in range(10):
        psi = rng.normal(size=(2, 2)) + 1j*rng.normal(size=(2, 2))
        tests.append(psi/np.linalg.norm(psi))
    for d in range(1, n):
        pos = carrier(n, d, data)
        eta = rates(n, d)[1]
        for psi in tests:
            rho = trace(psi, d, pos)
            target = np.zeros_like(rho)
            present, missing = [0, 1, 3, 4], [2, 5]
            target[np.ix_(present, present)] = eta*np.outer(psi.ravel(), psi.ravel().conj())
            target[np.ix_(missing, missing)] = (1-eta)*(psi @ psi.conj().T)
            assert np.max(abs(rho-target)) < 1e-12 and abs(np.trace(rho)-1) < 1e-12
        assert abs(witness(trace(epr, d, pos))-eta) < 1e-12
        if 2*d <= n:
            assert eta >= 1/28
        if d == n//2:
            print(f"n={n} full position space={n*len(data[2])} clean={len(pos)} "
                  f"distance={d} arrivals={sum(pos == d)} witness={eta:.9f}")


if __name__ == "__main__":
    for n in range(3, 7):
        check(n)
    print("14 routes, 11 pure reference-spin inputs each, vacuum retained")
