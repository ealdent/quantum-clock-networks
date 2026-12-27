"""How much of a common reading can an internal memory keep?

Tensor coordinates are energy indices of A, B and a finite memory.
Contract explicit vectors and reduced states. For the tight interaction
also compute the Hermitian correction's norm on its two-dimensional
support and compare against complete matrices for small examples.
"""
from math import pi, sqrt

import numpy as np

from check_clock_register import find_levels
from check_clock_memory import close


def fourier(d):
    return np.exp(2j*pi*np.outer(np.arange(d), np.arange(d))/d)/sqrt(d)


def operator(n, rng):
    return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]


def clock_terms(d, delta):
    indices = np.arange(d)
    E = (d-1)*(2+delta)
    energies = E+delta*(indices[None, :]-indices[:, None])
    cost = indices*(d-indices)
    return E, energies, cost


def time_state(F, tags):
    return np.einsum("it,jt,ty->ijy", F, F.conj(), tags, optimize=True)


def time_statistics(F, psi):
    clocks = np.einsum("it,js,ijy->tsy", F.conj(), F, psi, optimize=True)
    tags = np.einsum("tty->ty", clocks)
    memory = clocks.transpose(0, 2, 1) @ clocks.conj()
    return tags, memory, np.trace(memory, axis1=1, axis2=2).real


def sq(v):
    return np.vdot(v, v).real


def random_cases(d, delta, rng):
    E, energies, c = clock_terms(d, delta)
    F = fourier(d)
    for k in (1, d, d+1):
        H = operator(k, rng)
        H = (H + H.conj().T)/2
        # Arbitrary nonorthogonal vectors including one case with a zero prior.
        raw = rng.normal(size=(d, k))+1j*rng.normal(size=(d, k))
        if k == d+1:
            raw[-1] *= 0
        w = raw/np.linalg.norm(raw)
        psi = time_state(F, w)
        close(sq(psi), 1)
        tags, posterior, prior = time_statistics(F, psi)
        close(tags, w)
        close(posterior, w[:, :, None] * w.conj()[:, None, :])
        close(prior, np.sum(abs(w)**2, axis=1))
        freq = F @ w
        masses = np.sum(abs(freq)**2, axis=1)
        q = np.arange(d)
        close(psi, freq[(q[:, None]-q[None, :]) % d]/sqrt(d))
        e = rng.uniform(-1, 1)
        residual = (energies-E-e)[:, :, None]*psi + psi @ H.T
        close(sq(residual), sq(w @ H.T-e*w)+delta**2*(c @ masses))
        # General complete effects, obtained from a random isometry.
        V = operator(k*d, rng)[:, :k].reshape(d, k, k)
        score = sq(np.einsum("ty,try->tr", tags, V))
        for a in (0, .001, .01, .1, .2, 1, 10, 100, 1e5):
            weights = 1+a*c
            bound = np.mean(1/weights)*(weights @ masses)
            assert score <= bound+1e-11


def sharp(d, delta, a):
    E, energies, c = clock_terms(d, delta)
    F = fourier(d)
    reciprocal = 1/(1+a*c)
    r = reciprocal/np.linalg.norm(reciprocal)
    w = F.conj()*r
    psi = time_state(F, w)
    tags, _, prior = time_statistics(F, psi)
    close(tags, w)
    close(prior, 1/d)
    pointer = (F.T @ tags.T).T
    score = sq(np.diag(pointer))
    variance = sq((energies-E)[:, :, None]*psi)
    close(variance, delta**2*(c @ r**2))
    close(score, reciprocal.mean()*(1+a*variance/delta**2), tol=2e-10)
    # Optimal guessing within the common-reading subspace is attained by
    # an explicit d-state memory. An interaction cancels the energy error.
    v = psi.ravel()
    diagonal = np.repeat(energies.ravel(), d)
    z = (diagonal-E)*v
    close(np.vdot(v, z), 0)
    strength = np.linalg.norm(z)
    W = np.column_stack((v, z/strength))
    close(W.T.conj() @ W, np.eye(2), tol=1e-8)
    T = -strength*np.array([[0, 1], [1, 0]])
    close(diagonal*v+W @ T @ (W.T.conj() @ v), E*v)
    if d <= 6 and a in (0, 1):
        V = -np.outer(v, z.conj())-np.outer(z, v.conj())
        close(V, W @ T @ W.T.conj())
        eigen = np.linalg.eigvalsh(V)
        close(eigen[1:-1], 0)
        close(eigen[[0, -1]], [-strength, strength])
    if a == 0:
        close(tags @ tags.conj().T, np.eye(d)/d)
        close(score, 1)
        close(strength, delta*sqrt((d**2-1)/6))
        close(strength*2*pi/(d*delta), 2*pi*sqrt((1-d**-2)/6))
    return score, strength


def outside(d, rng):
    # Both meters act on more than the clock subspace. Direct independent
    # POVM evaluation tests the support reduction of the theorem.
    m = d+2
    A, B = (operator(m, rng)[:, :d] for _ in range(2))

    def meter(A):
        R = (np.eye(m)-A @ A.conj().T)/d
        return np.array([np.outer(a, a.conj())+R for a in A.T])

    u = rng.normal(size=(m, m, 3))+1j*rng.normal(size=(m, m, 3))
    u /= np.linalg.norm(u)
    M, N = meter(A), meter(B)
    close(M.sum(axis=0), np.eye(m))
    close(N.sum(axis=0), np.eye(m))
    table = np.einsum("ija,tik,sjl,kla->ts", u.conj(), M, N, u, optimize=True)
    selected = np.einsum("it,js,ijy->tsy", A.conj(), B.conj(), u, optimize=True)
    close(table.sum(), 1)
    close(np.trace(table), sq(np.einsum("tty->ty", selected))+(1-sq(selected))/d)
    assert np.trace(table).real < 1-1e-8


def main():
    rng = np.random.default_rng(701)
    delta = find_levels(6, 4)
    print(f"Ring n=6, q=4. Spacing {delta:.10g}. Sharp coupling for a full copy")
    for d in range(2, 13):
        random_cases(d, delta, rng)
        outside(d, rng)
        curve = np.array([sharp(d, delta, a) for a in (0, .001, .02, .1, 1, 10, 200)])
        assert np.all(np.diff(curve, axis=0) < 0)
        score, strength = curve[0]
        print(f"d={d:2} norm={strength:.8f} norm*tick={strength*2*pi/(d*delta):.7f} "
              f"exact copy={score:.4f} partial (a=.1)={curve[3, 0]:.7f}")
    print("PASS: agreement, full meters, energy decomposition, arbitrary tags and sharp interaction")


if __name__ == "__main__":
    main()
