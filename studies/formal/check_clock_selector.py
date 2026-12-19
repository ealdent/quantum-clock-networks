"""Test static selection and its gap without preselecting legal path states.

The ring spacing comes from the physical network. Matrix tests use two or
three levels per ring, including all products of the selected levels.
The proof handles arbitrary extra levels and arbitrary ground degeneracy.
"""
from functools import reduce
from math import pi, sin, sqrt

import numpy as np
from scipy.sparse import csr_matrix, eye, kron
from scipy.sparse.csgraph import connected_components

from check_clock_register import find_levels
from check_clock_memory import close


def projector(v):
    return np.outer(v, v.conj())


def product(vs):
    return reduce(np.kron, vs)


def build(m, delta, dim, rng=None):
    Q = np.eye(dim)
    if rng is not None:
        Q, _ = np.linalg.qr(rng.normal(size=(dim, dim))+1j*rng.normal(size=(dim, dim)))
    H = (Q * np.array([1, 1+delta, 1+1.7*delta][:dim])) @ Q.T.conj()
    F = np.kron(H, np.eye(dim))+np.kron(np.eye(dim), H)
    g, h = Q[:, :2].T
    u, v, z = np.kron(h, g), np.kron(g, h), np.kron(g, g)
    A, B = projector(u), projector(v)
    I = eye(dim**2, format="csr")

    def place(factors):
        return reduce(lambda x, y: kron(x, y, format="csr"),
                      (factors.get(i, I) for i in range(m)))

    free, K = 0, 0
    for i in range(m):
        free += place({i: csr_matrix(F)})
        K += place({i: I-csr_matrix(A+B)})
        if i+1 < m:
            K += place({i: csr_matrix(A), i+1: csr_matrix(B)})
        # A guard at a missing neighbor is the identity. A vacancy fails the guard.
        move = {i: csr_matrix(projector(u-v))}
        if i > 0:
            move[i-1] = csr_matrix(B)
        if i+1 < m:
            move[i+1] = csr_matrix(A)
        K += place(move)
    K = K.tocsr()
    close((K-K.conj().T).data, 0)
    close((K @ free-free @ K).data, 0)
    track = np.stack([product([v]*j + [u]*(m-j)) for j in range(m+1)], axis=1)
    holes = np.stack([product([v]*j + [z]*(m-j)) for j in range(m)], axis=1)
    return free, K, track, holes


def spectrum(free, K, a, blocks=None):
    M = free + a*K
    if blocks is None:
        return np.linalg.eigvalsh(M.toarray())
    # Exact block decomposition in the unrotated energy basis.
    one, many = blocks
    values = [M.diagonal()[one]]
    for indices in many:
        values.append(np.linalg.eigvalsh(M[indices, :][:, indices].toarray()))
    return np.sort(np.concatenate(values))


def experiment(m, delta, dim, rng):
    free, K, track, holes = build(m, delta, dim, rng)
    E = (2+delta)*m
    d = m+1
    j = np.arange(d)
    rate = 4*sin(pi/(2*d))**2
    L = np.diff(np.eye(d), axis=0)
    close(track.conj().T @ track, np.eye(d))
    close(free @ track, E*track)
    close(K @ track, track @ (L.T @ L))
    close(holes.conj().T @ track, 0)
    close(holes.conj().T @ holes, np.eye(m))
    close(K @ holes, holes*(m-j[:-1]))
    close(free @ holes, holes*(E-delta*(m-j[:-1])))
    target = track.sum(axis=1)/sqrt(d)
    wave = track @ (np.cos(pi*(j+0.5)/d)*sqrt(2/d))
    close(K @ target, 0)
    close(K @ wave, rate*wave)
    close(np.vdot(target, wave), 0)
    close(np.vdot(wave, wave), 1)
    # Restore the A-then-B wire order and reconstruct the joint reading.
    phase = np.exp(2j*pi*np.outer(j, j)/d)/sqrt(d)
    # In the rotated tests the columns of track are already the paired
    # energy coordinates. For larger tests also check the raw reordering.
    if rng is None:
        psi = target.reshape((dim, dim)*m)
        psi = psi.transpose((*range(0, 2*m, 2), *range(1, 2*m, 2))).reshape(dim**m, -1)
        A = np.sum(dim**np.arange(m) * (np.arange(m)[None, :] < m-j[:, None]), axis=1)
        B = (dim**m-1)//(dim-1)-A
        pair = psi[np.ix_(A, B)]
        close(pair, np.eye(d)/sqrt(d))
        close(abs(phase.conj().T @ pair @ phase)**2, np.eye(d)/d)
    blocks = None
    if rng is None:
        _, labels = connected_components(K, directed=False)
        counts = np.bincount(labels)
        blocks = (counts[labels] == 1, [np.flatnonzero(labels == i)
                  for i in np.flatnonzero(counts > 1)])
    minima = []
    for ratio in (0.5, 1, 1.05, 2, 5):
        a = ratio*delta
        spec = spectrum(free, K, a, blocks)
        close(spec.size, dim**(2*m))
        close(spec[0], m*(2+min(a, delta)))
        near = np.count_nonzero(spec-spec[0] < 2e-10)
        if ratio == 1:
            assert near >= d
            critical = near
        if ratio > 1:
            gap = min(a-delta, a*rate)
            close(spec[1]-spec[0], gap)
            assert near == 1
            minima.append(gap/delta)
            # Saturate the fidelity bound with a partially populated error.
            error = wave if a*rate < a-delta else holes[:, -1]
            for b in (0, 0.4, 1):
                w = sqrt(b)*target + 1j*sqrt(1-b)*error
                close(abs(np.vdot(w, target))**2, b)
                close(np.vdot(w, free @ w + a*(K @ w))-E, gap*(1-b))
    print(f"rings={2*m:2} levels={dim} states={len(spec):5} "
          f"critical count={critical:3} gap/spacing "+" ".join(f"{x:.8f}" for x in minima))


def main():
    delta = find_levels(6, 4)
    rng = np.random.default_rng(10001)
    print("Ring n=6 q=4. Gap columns for a/spacing = 1.05, 2 and 5")
    for m in range(1, 5):
        experiment(m, delta, 2, rng)
    experiment(3, delta, 3, rng)
    for m in (5, 6):
        experiment(m, delta, 2, None)
    print(f"Six ticks and a = 2*spacing, exact gap = (4-2*sqrt(3))*spacing = "
          f"{(4-2*sqrt(3))*delta:.10f}")
    print("PASS: static selection, two competing modes, full spectrum and energy certificate")


if __name__ == "__main__":
    main()
