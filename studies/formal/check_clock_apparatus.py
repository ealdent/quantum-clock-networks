"""Test conservation and reference bounds in independent coordinates.

First compress genuinely invariant joint effects with degenerate and
nondegenerate reference energies. Then test the probe identities directly
on the eight-word Hamiltonian. No eigenbasis of that Hamiltonian is used.
"""
from math import sqrt

import numpy as np
from scipy.linalg import block_diag

from check_clock_coupling import budget
from check_clock_flag import positive, project
from check_clock_offset import actions, close, comparison, offsets, operator


def random_effect(d, rng):
    Q = operator(d, rng)
    return (Q*rng.uniform(size=d)) @ Q.conj().T


def invariant(energy, rng):
    """A random positive contraction, block diagonal at fixed total energy."""
    T = np.zeros((len(energy),)*2, complex)
    for e in np.unique(energy):
        ix = np.where(energy == e)[0]
        T[np.ix_(ix, ix)] = random_effect(ix.size, rng)
    close(energy[:, None]*T, T*energy)
    positive([T, np.eye(len(T))-T])
    return T


def real(u, T, v):
    return np.vdot(u, T @ v).real


def pool(rng, sharp):
    energies = np.array([-2., 0., 1., 1.])
    H = np.diag(energies)
    laws = np.array([[-2., 0., 0., 2.], [9., 10., 11., 12.], [-5., -3., -3., 0.]])
    weights = np.array([.1, .3, .6])
    mu, var, vectors, tests, effective = [], [], [], [], []
    for i, levels in enumerate(laws):
        state = operator(len(levels), rng)[:, 0]
        if sharp:
            state = np.eye(len(levels))[i]
        T = invariant((energies[:, None]+levels).ravel(), rng)
        V = np.kron(np.eye(len(H)), state[:, None])
        M = V.conj().T @ T @ V
        positive([M, np.eye(len(H))-M])
        mean = abs(state)**2 @ levels
        variance = abs(state)**2 @ (levels-mean)**2
        mu.append(mean)
        var.append(variance)
        vectors.append(state)
        tests.append(T)
        effective.append(M)
        assert np.linalg.norm(H @ M-M @ H, ord=2) <= sqrt(variance)+1e-12
        for _ in range(16):
            u, v = operator(len(H), rng)[:, :2].T
            center = rng.normal()
            error = max(np.linalg.norm((energies-center)*s)**2 for s in (u, v))
            wrong = 1-real(u, M, u)+real(v, M, v)
            assert abs(np.vdot(u, H @ v))**2 <= 2*(error+variance)*wrong+1e-12
    # Coordinates ordered by label, system and reference. Each block may
    # know the label. Center each Hamiltonian within its own block.
    centered = laws-np.array(mu)[:, None]
    ref = np.concatenate([sqrt(p)*v for p, v in zip(weights, vectors)])
    close(abs(ref)**2 @ centered.ravel(), 0)
    close(abs(ref)**2 @ centered.ravel()**2, weights @ var)
    close(abs(ref)**2 @ (laws.ravel()-weights @ mu)**2,
          weights @ var+weights @ (mu-weights @ mu)**2)
    T = block_diag(*tests)
    V = np.vstack([sqrt(p)*np.kron(np.eye(len(H)), v[:, None]) for p, v in zip(weights, vectors)])
    M = V.conj().T @ T @ V
    close(M, np.einsum("i,ijk->jk", weights, effective))
    total = (centered[:, None, :]+energies[None, :, None]).ravel()
    close(T*total, total[:, None]*T)
    assert np.linalg.norm(H @ M-M @ H, ord=2) <= sqrt(weights @ var)+1e-12
    if sharp:
        close(H @ M, M @ H)
        assert weights @ (mu-weights @ mu)**2 > 1
    else:
        assert np.linalg.norm(H @ M-M @ H) > 1e-3


def probes(d, rng):
    n = d+1
    banks = offsets(d, n)
    K, _ = actions(d, n, banks, 0, 0, comparison(d, banks))
    # The first two flags and the two banks now precede the local coordinates.
    K = K.reshape((4, 2, n*n, d)*2).transpose(0, 2, 1, 3, 4, 6, 5, 7).reshape(K.shape)
    hidden, dim = 4*n*n, 2*d
    basis = np.eye(dim)
    even, odd = np.array([[1, 0, 0, 1], [0, 1, 1, 0]])/sqrt(2)
    arms = np.einsum("i,iajb,j->ab", np.kron(even, banks[0]).conj(),
                     K.reshape(hidden, dim, hidden, dim), np.kron(odd, banks[0]))
    close(arms, np.diag([-2.]*d+[0.]*d))
    # A local law must commute with the private and free summands, even if
    # these mix the hidden coordinates. Check on a larger random algebra.
    M = random_effect(dim, rng)
    local = np.kron(np.eye(hidden), M)
    spectators = np.kron(random_effect(hidden, rng), np.eye(dim))
    close(spectators @ local, local @ spectators)
    bracket = K @ local-local @ K
    ready = basis[0]
    blank = real(ready, M, ready)
    assert np.linalg.norm(bracket) > .1
    for eta in [0., .1, .5, .85, 1.]:
        for j in range(d):
            label = basis[d+j]
            u = np.kron([0., 1+eta, 1+eta, 1.], np.kron(banks[j], ready))
            v = np.kron([0., 0., 0., 1.], np.kron(banks[j], label))
            close(np.vdot(u, u), 1+2*(1+eta)**2)
            close(np.vdot(v, v), 1.)
            w = label+eta*ready
            report = ((4-eta**2)*blank+real(w, M, w))/5
            close(real(u, bracket, v), 5*(blank-report))
    print(f"d={d}  all eight words  matrix dimension {len(K)}  probe identities agree")


def stability(d, rng):
    z = np.eye(2*d)
    for eta in [0., .2, .5, 1.]:
        packets = z[d:]+eta*z[0]
        U, s, Vh = np.linalg.svd(packets, full_matrices=False)
        axes = U @ Vh
        D = s.mean()
        close(packets, axes+(D-1)*axes.sum(axis=0))
        R = np.array([project(h) for h in axes])
        ideal = R+(np.eye(2*d)-R.sum(axis=0))/d
        V = operator(2*d, rng).T.reshape(d, 2, 2*d)
        random = np.array([project(a)+project(b) for a, b in V])
        for noise in [0., .01, .5, 1.]:
            E = (1-noise)*ideal+noise*random
            positive(E)
            close(sum(E), np.eye(2*d))
            table = np.einsum("ji,kil,jl->kj", axes.conj(), E, axes).real
            close(table.sum(axis=0), np.ones(d))
            wrong = 1-table.diagonal()+table[:, 0]
            close(sum(wrong[1:]), d-np.trace(table))
            score = sum(real(w, M, w) for w, M in zip(packets, E))
            lhs, rhs = D*(d-np.trace(table)), d*D**2-score
            assert lhs <= rhs+1e-12
            if not noise:
                close([lhs, rhs], [0, 0])


def thresholds(L):
    D = (5+sqrt(7))/6
    ideal = np.array([(.5+D**2)/5, sqrt(3)/5])
    C = np.array([2*D*5/30/49, 2*sqrt(3)/5/9])
    close(C, [(5+sqrt(7))/882, 2*sqrt(3)/45])
    floor = np.sqrt(C/.0001-(L/2)**2)
    assert 8.82796 <= floor[0] < 8.82797 and 27.58707 <= floor[1] < 27.58708
    print("six inputs  ideal scores        %.10f  %.10f" % tuple(ideal))
    print("spread needed for error .0001  %.8f  %.8f" % tuple(floor))
    for sigma in [0., .01, .1, 1., 10., 100.]:
        a = np.array([1/6, 0.])+np.array([1., 2.])*3*sigma/5
        b = ideal-C/(sigma**2+(L/2)**2)
        print(f"spread {sigma:6.2f}  ceilings       %.10f  %.10f" % tuple(np.minimum(a, b)))


if __name__ == "__main__":
    rng = np.random.default_rng(8213)
    for sharp in (False, True):
        for _ in range(4):
            pool(rng, sharp)
    for d in (2, 3):
        probes(d, rng)
    for d in range(2, 13):
        stability(d, rng)
    thresholds(budget()[1])
    print("PASS: invariant tests, classical mixtures, clock probes, stability and precision")
