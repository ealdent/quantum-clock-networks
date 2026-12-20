"""Coherent timing reference shared by all vectors at a given energy.

First check every matrix element in a small model with a non-diagonal
free law. Then contract the reference analytically and check all bands
of the complete two-tick clock, including its three forbidden words.
"""
from math import sqrt

import numpy as np
from scipy.linalg import block_diag

from check_clock_offset import actions, close, comparison, offsets, operator, pin, private
from check_clock_reservoir import fallback, profile, reference_spectrum
from check_clock_spectrum import F as POLYNOMIALS


def pinch(M, blocks):
    return sum(P @ M @ P for P in blocks)


def adjusted(M, blocks, m, t):
    return (M + (1-t)*(np.eye(len(M))-pinch(M, blocks))) / (t + m*(1-t))


def random_effects(d, m, rng):
    V = operator(d*m, rng)[:, :d].reshape(m, d, d)
    return V.conj().transpose(0, 2, 1) @ V


def dense(n, a, m, rng):
    e = np.array([0., .5, sqrt(2)])
    E = a*e
    mu, dim = E.mean(), 6
    U = operator(dim, rng)
    blocks = [p @ p.conj().T for p in np.split(U, 3, axis=1)]
    K = sum(t*P for t, P in zip(e, blocks))
    R = operator(2, rng)
    B = np.kron(np.eye(3), R)
    F = U @ B @ np.diag([0, 7]*3) @ B.conj().T @ U.conj().T
    close(K @ F, F @ K)
    H = F+a*K
    Q = np.zeros((m, dim, dim), complex)
    for j in range(2):
        basis = (U @ B)[:, j::2]
        Q += basis @ random_effects(3, m, rng) @ basis.conj().T
    close(F @ Q, Q @ F)
    assert np.linalg.norm(K @ Q-Q @ K) > .1
    # A basis-level correction can break free energy conservation.
    fine = [np.outer(x, x.conj()) for x in U.T]
    wrong = pinch(Q[0], fine)
    assert np.linalg.norm(F @ wrong-wrong @ F) > .01

    amps, t, var = profile(n)
    L = np.array(list(np.ndindex(n, n, n)))
    N = n+1
    large = np.array(list(np.ndindex(N, N, N)))
    state = amps[L].prod(axis=1)
    energy = reference_spectrum(L, E, mu, n)
    out = reference_spectrum(large, E, mu, n)+mu
    close((state**2) @ energy**2, var*((E-mu)**2).sum())
    shifts = []
    V = np.zeros((dim*N**3, dim*n**3), complex)
    for j, P in enumerate(blocks):
        target = np.ravel_multi_index((L+np.eye(3, dtype=int)[j]).T, (N,)*3)
        S = np.zeros((N**3, n**3))
        S[target, np.arange(n**3)] = 1
        V += np.kron(P, S)
        shifts.append(S @ state)
    close(np.array(shifts) @ np.array(shifts).T, t + (1-t)*np.eye(3))
    J = np.kron(H, np.eye(len(L))) + np.kron(np.eye(dim), np.diag(energy))
    O = np.kron(F, np.eye(len(large))) + np.kron(np.eye(dim), np.diag(out))
    close(V.conj().T @ V, np.eye(len(J)))
    close(V @ J, O @ V)
    inject = np.kron(np.eye(dim), state[:, None])
    p, _ = fallback(n, m)
    total = np.zeros_like(J)
    for M in Q:
        W = adjusted(M, blocks, m, t)
        close(F @ W, W @ F)
        T = V.conj().T @ np.kron(W, np.eye(len(large))) @ V
        close(J @ T, T @ J)
        close(T, T.conj().T)
        assert np.linalg.eigvalsh(T).min() > -1e-12
        close(inject.conj().T @ T @ inject, (1-p)*M+p*np.eye(dim)/m)
        total += T
    close(total, np.eye(len(J)))
    print(f"dense  a={a:g}  levels={n}  answers={m}  joint size={len(J)}  fallback={p:.9f}")


def physical(rng):
    d = n = 2
    m = 3
    w = offsets(d, n)
    W = comparison(d, w)
    gates = [actions(d, n, w, x, y, W)[0] for x, y in np.ndindex(d, d)]
    phi, psi = (operator(d, rng)[:, 0] for _ in range(2))
    K = (block_diag(*gates) + private(0, pin(phi), n*n*d)
         + private(1, pin(psi), n*n*d))
    levels = np.add.outer([1, 0], [0, 1]).ravel()
    F = np.diag(np.tile(np.repeat(levels, d), 8*d*d))
    close(F @ K, K @ F)
    labels = np.sort(np.concatenate([np.roots(f) for f in POLYNOMIALS]))
    E, U = np.linalg.eigh(K)
    ind = np.argmin(abs(E[:, None]-labels), axis=1)
    close(labels[ind], E)
    assert set(ind) == set(range(28))
    blocks = []
    for j in range(28):
        V = U[:, ind == j]
        P = V @ V.conj().T
        close(F @ P, P @ F)
        blocks.append(P)
    eye = np.eye(len(K))
    close(sum(blocks), eye)
    # Completion bit then pointer. Identity on dials, first two bits and banks.
    Q = [np.kron(np.eye(d*d*4), np.einsum("iajb,kl->ikajlb",
         M.reshape(2, d, 2, d), np.eye(n*n)).reshape(2*n*n*d, -1))
         for M in random_effects(2*d, m, rng)]
    close(sum(Q), eye)
    for M in Q:
        close(F @ M, M @ F)
        D = pinch(M, blocks)
        assert np.linalg.norm(M-D) > .1
        for length in (1, 3, 99, 393):
            _, t, _ = profile(length)
            p, _ = fallback(length, m)
            B = adjusted(M, blocks, m, t)
            close(B @ F, F @ B)
            assert np.linalg.eigvalsh(B).min() > -1e-12
            # Independently contract via overlaps in the eigenbasis.
            gram = np.where(ind[:, None] == ind, 1., t)
            got = U @ (gram * (U.conj().T @ B @ U)) @ U.conj().T
            close(got, (1-p)*M + p*eye/m)
    print(f"clock  dimension={len(K)}  bands={len(blocks)}  answers={m}  levels=1,3,99,393")


def cutoffs():
    for m, gain, n in ((6, (3/6+((5+sqrt(7))/6)**2)/5-1/6, 393),
                       (2, sqrt(3)/5, 263)):
        for k in (n-1, n):
            p, v = fallback(k, m)
            assert (p*gain <= .0001) == (k >= n)
            print(f"m={m} n={k}  shortfall={p*gain:.10f}  spread={sqrt(89*v):.8f}  dimension={k**28:.6e}")


if __name__ == "__main__":
    generator = np.random.default_rng(44601)
    dense(1, -.8, 2, generator)
    dense(3, .65, 4, generator)
    physical(generator)
    cutoffs()
    print("PASS: conserved joint measurements, full clock bands and six-tick thresholds")
