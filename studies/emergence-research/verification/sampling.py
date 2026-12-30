"""Finite tests for SAMPLING. Construct the endpoint-minimizing unitary,
compare its spectrum with the multiplicity formula, and replay measured branches.
"""
from itertools import product
from math import pi
import numpy as np
from spectrum_test import outcomes, qutrit


def basis(X, tol=2e-9):
    u, s, _ = np.linalg.svd(X, full_matrices=False)
    return u[:, s > tol]


def constrained(X, Y, theta):
    """Columns of X must be orthonormal. Coordinates are on the Gram space."""
    n = len(X)
    I = np.eye(n)
    assert np.allclose(X.conj().T@X, np.eye(X.shape[1]))
    assert np.allclose(Y.conj().T@Y, np.eye(Y.shape[1]))
    alpha = theta/2
    T = np.exp(-1j*alpha)*Y
    A = X.conj().T@T
    Q = (A+A.conj().T)/2 - np.cos(alpha)*np.eye(len(A))
    slack, columns = np.linalg.eigh(Q)
    if slack.min() < -1e-9:
        raise ValueError("outside arc")
    forced = (Y-np.exp(1j*theta)*X)@columns[:, slack < 2e-10]
    d = basis(forced).shape[1]
    c0 = np.tan(alpha/2)
    J, R = np.linalg.qr(X+T, mode="reduced")
    B = -1j*(T-X)@np.linalg.inv(R)/c0
    L = J-B
    A = J.conj().T@L
    assert np.allclose(A, A.conj().T)
    C = I - L@np.linalg.pinv(A, rcond=1e-10, hermitian=True)@L.conj().T
    assert np.allclose(C, C.conj().T) and np.allclose(C@J, B)
    assert np.max(np.abs(np.linalg.eigvalsh(C))) < 1 + 1e-9
    S = np.exp(1j*alpha)*(I+1j*c0*C)@np.linalg.inv(I-1j*c0*C)
    assert np.allclose(S.conj().T@S, I) and np.allclose(S@X, Y)
    phases = np.angle(np.linalg.eigvals(S))
    energies = np.where(phases < -1e-8, phases+2*pi, phases)
    assert energies.max() < theta+1e-8 and np.min(energies) > -1e-8
    assert (abs(energies) < 1e-8).sum() == d
    assert np.allclose(S@forced, forced)
    return S, d


def draw_isometry(d, k, rng):
    m = rng.normal(size=(d, k)) + 1j*rng.normal(size=(d, k))
    return np.linalg.qr(m, mode='reduced')[0]


def endpoint_tests(rng):
    found = {}
    for theta in [.7, 2., pi, 5.7]:
        for dim in [9, 16]:
            for k in range(3, dim-1):
                for mode in [0, 1, 2]:
                    I = np.eye(dim)
                    E = np.r_[0., 0., theta, theta, rng.uniform(.1, .9, dim-4)*theta]
                    X = I[:, :1].astype(complex)
                    if mode:
                        # Direct second zero line or forced by a boundary superposition.
                        u = I[:, 1] if mode == 1 else (I[:, 1]+1j*I[:, 2])/np.sqrt(2.)
                        X = np.c_[X, u]
                    F = draw_isometry(dim, k-X.shape[1], rng)
                    X = np.c_[X, basis(F-X@(X.conj().T@F))]
                    Y = np.exp(1j*E)[:, None]*X
                    Q = basis(np.c_[X, Y])
                    S, d = constrained(Q.conj().T@X, Q.conj().T@Y, theta)
                    assert 1 <= d <= 2 and (mode == 0 or d == 2)
                    found[(mode, d)] = found.get((mode, d), 0)+1
    try:
        constrained(np.eye(2), np.diag([1, np.exp(1.5j)]), .9)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted a forbidden phase")
    return found


def replay(rng):
    dim = 80
    g = np.eye(dim)[:, 0]
    theta = 4.1
    E = np.r_[0., rng.uniform(.15, theta, dim-1)]
    phase = np.exp(1j*E)
    U = draw_isometry(dim, 31, rng)
    P = U@U.conj().T
    nodes, X, Y, positive, negative = [g], [g], [g], [], []
    seen = {(): g}
    def lag(bits):
        if not bits:
            return 0
        return (-1)**bits[-1]*(1+sum(bits) % 2)
    for k in range(4):
        for h in product((0, 1), repeat=k):
            z = seen[h]
            a = lag(h)
            for _ in range(abs(a)):
                z2 = z*phase**np.sign(a)
                x, y = (z, z2) if a > 0 else (z2, z)
                X.append(x)
                Y.append(y)
                nodes.append(z2)
                z = z2
            p = P@z
            positive.append(p)
            negative.append(z-p)
            for b, v in enumerate([p, z-p]):
                seen[h+(b,)] = v
                nodes.append(v)
    # Reconstruct from the finite Gram span, discarding the rest of the input Hilbert space.
    Q = basis(np.stack(nodes, axis=1))
    read = Q.conj().T
    X = read@np.stack(X, axis=1)
    Y = read@np.stack(Y, axis=1)
    assert np.allclose(X.conj().T@X, Y.conj().T@Y)
    assert np.allclose(np.stack(positive).conj()@np.stack(negative).T, 0.)
    D = basis(X)
    S, k = constrained(D, Y@np.linalg.pinv(X, rcond=1e-9)@D, theta)
    assert k == 1
    a = basis(read@np.stack(positive, axis=1))
    R = a@a.conj().T
    rebuilt = {(): read@g}
    for h, state in list(seen.items())[1:]:
        z = np.linalg.matrix_power(S, lag(h[:-1]))@rebuilt[h[:-1]]
        rebuilt[h] = R@z if h[-1] == 0 else z-R@z
        assert np.max(abs(rebuilt[h]-read@state)) < 2e-8
    return dim, len(S), len(seen)-1


def aliases():
    H, P = qutrit(1.)
    t = np.array([1., pi/2, pi/2-1.])
    y = outcomes(H, P, t)
    assert np.allclose(y[0, 1], 1/8)
    z = np.exp(1j*t[:, None]*H)*(P[:, 0]-np.array([.5, 0., 0.]))
    assert np.allclose(z[0], np.cos(1)*(P[:, 0]-np.array([.5, 0., 0.]))+np.sin(1)*z[1])
    assert np.allclose(outcomes(abs(H), P, t)[0, 1], 1/4)
    # Increasing phase lifts, exact on the half-period grid, approaching the other date.
    u = np.arange(1, 100001)
    k = int(u[np.argmin(abs(np.exp(4j*u)-1))])
    k_err = np.max(abs(outcomes(np.array([0., 1., 4*k-1]), P, t)-y))
    assert k_err < 2e-5
    grid = np.arange(35)*pi/2
    assert np.allclose(outcomes(np.array([0., 1., 3.]), P, grid), outcomes(H, P, grid))
    return k, k_err


if __name__ == "__main__":
    r = np.random.default_rng(2541)
    print("source, reconstructed dimension and branches", replay(r))
    print("case and forced ground dimension", endpoint_tests(r))
    print("alias k and error", aliases())
    print("PASS")

