"""Opposite completion answers with exactly the same energy information.

Build the five-word block and its physical embedding independently. Check
whole degenerate energy projections and the two reduced density matrices.
Numerical comparisons illustrate the exact conclusions in ClockHiddenBit*.
"""
import numpy as np
from scipy.linalg import block_diag

from check_clock_offset import (ALLOWED, WORDS, actions, close, comparison,
                                offsets, operator, pin, private, propagate)
from check_clock_spectrum import F, flag_block


def adjoint(A):
    return A.conj().T


def projector(x):
    return np.outer(x, x.conj())


def twins():
    K = flag_block(0, 1, 0)[np.ix_(ALLOWED, ALLOWED)]
    energies, U = np.linalg.eigh(K)
    bright = np.eye(5)[-1]
    weights = U[-1]**2
    polynomial = F[7]
    minor = [1, -11, 41, -59, 24]
    close(np.poly(K), polynomial)
    close(np.poly(K[:-1, :-1]), minor)
    close(weights, np.polyval(minor, energies)/np.polyval(np.polyder(polynomial), energies))
    x, y = weights[:2]
    z = 1-x-y
    assert .43 < x < .44 and .45 < y < .46 and .1 < z < .12
    horizontal = (y*y-x*x-z*z)/(2*z)
    first = horizontal+1j*np.sqrt(x*x-horizontal**2)
    phases = np.array([first/x, (-z-first)/y, 1., 1., 1.])
    close(abs(phases), 1.)
    close(phases @ weights, 0.)
    dark = U @ (phases*U[-1])
    close(adjoint(dark) @ dark, 1.)
    close(adjoint(dark) @ bright, 0.)
    return K, energies, U, weights, phases, bright, dark


def hiding():
    K, E, U, w, phase, u, v = twins()
    P = projector(u)
    close(P@u, u)
    close(P@v, 0.)
    # A unitary change of basis inside a degenerate level would mix columns.
    # Compare the entire block of the density matrix at once.
    close(abs(adjoint(U)@v)**2, w)
    V = np.column_stack([(U*U[i]).ravel() for i in range(5)])
    close(adjoint(V)@V, np.eye(5))
    T = V@P@adjoint(V)
    close(T@T, T)
    a, b = -.75, 1.625
    system = np.kron(b*np.eye(5)+a*K, np.eye(5))
    marker = np.kron(np.eye(5), np.diag(-a*E))
    total = system+marker
    close(total@V, b*V)
    close(total@T, T@total)
    close(T@(V@u), V@u)
    close(T@(V@v), 0.)
    for local in (system, marker):
        assert np.linalg.norm(local@T-T@local) > .1
    A, B = (V@u).reshape(5, 5), (V@v).reshape(5, 5)
    close(A@adjoint(A), B@adjoint(B))
    close(adjoint(A)@A, adjoint(B)@B)
    close(np.vdot(A, P@A), w@w)
    close(np.vdot(B, P@B), w@w)
    print("Stored weights  "+" ".join(f"{t:.9f}" for t in w))
    print("Phase angles    "+" ".join(f"{t:.9f}" for t in np.angle(phase[:2])))
    print(f"Discard marker  {w@w:.9f} for either input   joint 1 and 0")
    print("Two identical marginals, total conserved and neither local energy conserved by the test")


def physical(n, seed):
    rng = np.random.default_rng(seed)
    d = 2
    m = n*n*d
    w = offsets(d, n)
    W = comparison(d, w)
    phi = operator(d, rng)[:, 0]
    psi, beta = operator(d, rng).T
    close(np.vdot(psi, beta), 0.)
    parts = [actions(d, n, w, x, y, W) for x, y in np.ndindex(d, d)]
    K = block_diag(*(H for H, _ in parts)) + private(0, pin(phi), m) + private(1, pin(psi), m)
    seed_vector = np.kron(w[0], np.eye(d)[0])
    M = np.column_stack([np.concatenate([
        z*propagate(gates, seed_vector, f)
        for z, (_, gates) in zip(np.kron(phi, beta), parts)])
        for f in np.eye(5)])
    reduced, E, U, weights, _, bright, dark = twins()
    close(adjoint(M)@M, np.eye(5))
    close(K@M, M@reduced)
    u, v = M@bright, M@dark
    lamp = np.tile(np.repeat([stage[-1] for stage in WORDS], m), d*d)
    close(lamp*u, u)
    close(lamp*v, 0.)
    left = np.r_[np.arange(d)[::-1], np.arange(d, n)]
    free = np.tile(np.repeat((left[:, None]+np.arange(n)).ravel(), d), 8*d*d)
    close((free[:, None]-free[None, :])*K, 0.)
    close(free[:, None]*M, (d-1)*M)
    for coupling in (1., -.75, 1/(1-E[0])):
        H = np.diag(free)+coupling*K
        levels, Q = np.linalg.eigh(H)
        # At the last coupling free 0 with K=1 meets free 1 with K=E[0].
        sector = (abs(levels[:, None]-levels[None, :]) < 1e-9)
        s, t = adjoint(Q)@u, adjoint(Q)@v
        close(sector*(projector(s)-projector(t)), 0., 1e-10)
        close(abs(adjoint(M@U)@u)**2, weights)
        close(abs(adjoint(M@U)@v)**2, weights)
        if coupling > 1:
            at = abs(levels-(d-1+coupling*E[0])) < 1e-9
            assert np.linalg.norm((free[:, None]-(d-1))*Q[:, at]) > .5
    print(f"Bank {n}   physical dimension {len(u)}   3 couplings including a coincident energy")


if __name__ == "__main__":
    hiding()
    physical(2, 2023)
    physical(3, 2024)
    print("PASS: opposing answers, equal energy blocks and joint recovery")
