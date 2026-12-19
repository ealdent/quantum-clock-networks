"""Finite timing reference for exact energy-conserving measurements.

Use dense complex matrices for small systems. Test one common input
isometry and compare every induced matrix entry, including in degenerate
eigenspaces. For the six-tick score thresholds test one-dimensional
profiles, without forming the exponentially large tensor product.
"""
from math import floor, sqrt

import numpy as np

from check_clock_witness import close, operator


def profile(n):
    k = np.arange(1, n+1, dtype=float)
    M = float(n+1)
    a = k*(M-k)
    close((a @ a)*30/(M**5-M), 1.)
    a /= np.linalg.norm(a)
    h = a[1:] @ a[:-1]
    close(h, 1-5/(M**2+1))
    t = k-M/2
    close((a*a) @ t / M, 0.)
    v = (a*t) @ (a*t)
    close(v/(M**2+5), h/28)
    return a, h*h, v


def reference_spectrum(ns, E, center, n):
    return (ns-(n-1)/2) @ (E-center)


def check_system(energies, n, m, rng):
    E = np.array(energies, dtype=float)
    d, mu = len(E), E.mean()
    basis = operator(d, rng)
    H = (basis*E) @ basis.conj().T
    a, t, var = profile(n)
    small = np.array(list(np.ndindex(*(n,)*d)))
    large = np.array(list(np.ndindex(*(n+1,)*d)))
    state = a[small].prod(axis=1)
    R = reference_spectrum(small, E, mu, n)
    # Use the same origin for both arrays, including the unused top level.
    L = reference_spectrum(large, E, mu, n)+mu
    close(state @ state, 1.)
    close(state**2 @ R, 0.)
    close(state**2 @ (R**2), var*((E-mu)**2).sum())
    J = np.kron(H, np.eye(len(small)))+np.kron(np.eye(d), np.diag(R))
    V = np.zeros((d, len(large), d, len(small)), complex)
    for i, ei in enumerate(np.eye(d, dtype=int)):
        dest = np.ravel_multi_index((small+ei).T, (n+1,)*d)
        V[i, dest, :, np.arange(len(small))] = basis[:, i].conj()
    V = V.reshape(d*len(large), d*len(small))
    close(V.conj().T @ V, np.eye(len(J)))
    close(V @ J, np.tile(L, d)[:, None]*V)
    inject = np.kron(np.eye(d), state[:, None])
    # Generate a complete random POVM independently of the energy basis.
    rows = operator(d*m, rng)[:, :d].reshape(m, d, d)
    effects = rows.conj().transpose(0, 2, 1) @ rows
    close(effects.sum(axis=0), np.eye(d))
    keep = t/(t+m*(1-t))
    total = np.zeros_like(J)
    for M in effects:
        W = basis.conj().T @ M @ basis
        diag = np.diag(np.diag(W))
        corrected = (W+(1-t)*(np.eye(d)-diag))/(t+m*(1-t))
        assert np.linalg.eigvalsh(corrected).min() > -1e-12
        for effect, expected in (
                (W, t*M+(1-t)*basis @ diag @ basis.conj().T),
                (corrected, keep*M+(1-keep)*np.eye(d)/m)):
            T = V.conj().T @ np.kron(effect, np.eye(len(large))) @ V
            close(T, T.conj().T)
            assert np.linalg.eigvalsh(T).min() > -1e-12
            close(T @ J, J @ T)
            close(inject.conj().T @ T @ inject, expected)
        total += T
    close(total, np.eye(len(J)))
    print(f"dimension {d}  answers {m}  levels {n}  joint size {len(J)}  retained {keep:.10f}")


def fallback(n, m):
    _, t, v = profile(n)
    p = m*(1-t)/(t+m*(1-t))
    assert 0 <= p <= 1
    assert p*((n+1)**2+1) <= 10*m+2e-7
    assert p*v <= 5*m/14+2e-7
    return p, v


def scores():
    d = 6
    guess = (3/d+((d-1+sqrt(d+1))/d)**2)/5
    for m, baseline, ideal, stop in ((d, 1/d, guess, 393), (2, 0, sqrt(3)/5, 263)):
        rows = []
        for n in range(1, stop+2):
            p, v = fallback(n, m)
            value = (1-p)*ideal+p*baseline
            rows.append((n, p, ideal-value, v))
        first = next(n for n, _, miss, _ in rows if miss <= .0001)
        assert first == stop
        for n, p, miss, v in rows[stop-2:stop]:
            print(f"answers {m}  levels {n}  fallback {p:.10f}  shortfall {miss:.10f}  variance factor {v:.6f}")
        p, v = fallback(4096, m)
        close(p*v, 5*m/14, .00002)
        for delta in (1., .25, .01, .001, .0001):
            n = floor(sqrt(10*m/delta))
            p, v = fallback(n, m)
            assert p <= delta and delta*v <= 5*m/7


if __name__ == "__main__":
    generator = np.random.default_rng(23107)
    for spectrum, levels, outcomes in (
            ([-.25, 1.], 1, 2), ([-.25, 1.], 5, 3),
            ([0., 1., sqrt(2)], 3, 4), ([0., 0., 1., 1.], 2, 6),
            ([3., 3., 3.], 2, 2)):
        check_system(spectrum, levels, outcomes, generator)
    scores()
    print("PASS: isometry, conservation, normalized effects, calibration, variance and cutoffs")
