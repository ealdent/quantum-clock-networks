"""Small deterministic operator checks for redundant records of a Fourier clock.

Run with Python 3 and NumPy. Energies use hbar=1. Clock coordinates are
energy labels, world coordinates are the readers' computational labels.
All comparisons below are floating point checks, not formal proofs.
"""
import os
for name in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import combinations
import numpy as np

if not __debug__:
    raise RuntimeError("Please run without Python's -O option.")
tol = 2e-10


def close(a, b):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def width(h):
    vals = np.linalg.eigvalsh(h)
    return vals[-1] - vals[0]


def norm(x):
    return np.linalg.norm(x, ord=2)


def comm(x, y):
    return x @ y - y @ x


def clock(d, omega=1.):
    """Z is diagonal on ticks. The weighted shift B solves [H,B] = gZ."""
    n = np.arange(d)
    t = np.exp(-2j*np.pi*np.outer(n, n)/d) / np.sqrt(d)
    a = d // 2
    g = a * omega
    phase = np.exp(2j*np.pi*a*n/d)
    z = (t * phase) @ t.conj().T
    shift = np.roll(np.eye(d), a, axis=0)
    close(z, shift)
    h = np.diag(omega*n)
    b = shift * (g / (omega*((n+a) % d - n)))
    close(comm(h, b), g*z)
    close(norm(b), 1)
    return h, t, z, b, phase, g


def labels(d, m):
    return np.array(np.unravel_index(np.arange(d**m), (d,)*m)).T


def counts(votes, d):
    return (votes[:, :, None] == np.arange(d)).sum(axis=1)


def majority(votes, d, m, k, phase):
    weights = np.clip((4*counts(votes, d) - 2*m)/(m-2*k), 0., 1.)
    return weights @ phase.conj()


def majority_check(d, m, k, omega, psi, local_terms, v):
    """Check both commutator inequalities, including their sector restrictions."""
    assert 0 <= 2*k < m
    h, t, z, b, phase, g = clock(d, omega)
    votes = labels(d, m)
    tau = .75 - k/(2*m)
    radius = k/m/(tau-.5)
    md = majority(votes, d, m, k, phase)
    M = np.diag(md)
    assert norm(M) <= 1+tol
    probs = abs(t.conj().T @ psi)**2
    close(probs.sum(), 1)
    mistakes = m - counts(votes, d).T
    bad = 4*mistakes > m-2*k
    err = np.sum(probs * mistakes) / m
    tail = np.sum(probs[bad])
    scores = np.real(np.outer(phase, md))
    assert np.min(scores - (1 - 4*mistakes/m)) >= -tol
    assert np.min(scores - (1 - 2*bad)) >= -tol

    def mean(x, y):
        return np.vdot(psi, x @ psi @ y.T)

    close(mean(z, M).real, np.sum(probs*scores))
    w = v.copy()
    j = 0.
    residual = g * mean(z, M) + mean(b, comm(v, M))
    for touched, term in local_terms:
        assert len(touched) <= k
        w += term
        diameter = width(term)
        j += diameter
        out = np.delete(votes, touched, axis=1)
        out_diag = majority(out, d, m, k, phase)
        close(comm(term, np.diag(out_diag)), 0)
        assert np.max(abs(md - out_diag)) <= radius + tol
        unfrozen = 4*counts(out, d).max(axis=1) < 3*m-2*k
        cm = comm(term, M)
        close(cm[~unfrozen, :], 0)
        close(cm[:, ~unfrozen], 0)
        assert norm(cm) <= diameter * radius + tol
        q = np.sum(probs[:, unfrozen])
        assert q <= tail + tol
        assert q <= err/(tau-.5) + tol
        contribution = mean(b, cm)
        assert abs(contribution) <= q * radius * diameter + tol
        residual += contribution
    eig = h @ psi + psi @ w.T
    close(eig, np.vdot(psi, eig)*psi)
    close(residual, 0)
    assert g*(1-2*tail) <= width(v) + radius*j*tail + tol
    assert g*(1-4*err) <= width(v) + 16*k/m*j*err/(1-2*k/m)**2 + tol
    return err, tail, g, j, mean(z, M).real


def perfect(d):
    """Three exact copies with one world term of minimal spectral diameter."""
    m = 3
    h, t, *_ = clock(d)
    states = np.eye(d**m)[:, np.arange(d)*(1+d+d**2)]
    code = t.conj().T @ h @ t
    v = states @ ((d-1)/2*np.eye(d) - code.T) @ states.T
    psi = t @ states.T / np.sqrt(d)
    close(width(v), d-1)
    close(majority_check(d, m, 1, 1., psi, [], v)[:2], 0)
    for i in range(m):
        for label in range(d):
            proj = np.diag(labels(d, m)[:, i] == label)
            tick = np.outer(t[:, label], t[:, label].conj())
            close(psi @ proj, tick @ psi)


def embed(u, d, m, support):
    """Embed a possibly entangling operator on specified sites, testing all cuts."""
    v = labels(d, m)
    outside = np.delete(v, support, axis=1)
    same = np.all(outside[:, None, :] == outside[None, :, :], axis=-1)
    ix = np.ravel_multi_index(v[:, support].T, (d,)*len(support))
    return u[np.ix_(ix, ix)] * same


def random_sectors(rng, d, m, k):
    """Dense local tests, with an exact product eigenstate for the full system."""
    terms = []
    for size in range(1, k+1):
        for support in combinations(range(m), size):
            u = rng.normal(size=(d**size, d**size)) + 1j*rng.normal(size=(d**size, d**size))
            terms.append((support, embed((u+u.conj().T)/2, d, m, support)))
    w = sum(l for _, l in terms)
    psi = np.zeros((d, d**m), dtype=complex)
    psi[0] = np.linalg.eigh(w)[1][:, 0]
    majority_check(d, m, k, 1., psi, terms, np.zeros_like(w))
    return len(terms)


def ising_chain():
    """A genuinely local interacting example with a nonzero clock gap.

    Use the lowest doublet of an open transverse-field Ising chain. Its
    splitting sets the clock gap. The conditional states are localized near
    opposite magnetizations. All witnesses measure individual spins.
    """
    m = 6
    x = np.array([[0., 1.], [1., 0.]])
    z = np.diag([1., -1.])
    terms = [((i,), embed(-.6*x, 2, m, (i,))) for i in range(m)]
    terms += [((i, i+1), embed(-np.kron(z, z), 2, m, (i, i+1))) for i in range(m-1)]
    w = sum(l for _, l in terms)
    energy, u = np.linalg.eigh(w)
    omega = energy[1] - energy[0]
    psi = np.array([u[:, 1], u[:, 0]])/np.sqrt(2)
    psi *= np.sign(psi[:, :1])
    err, tail, g, j, correlation = majority_check(2, m, 2, omega, psi, terms, np.zeros_like(w))
    assert g > .001 and correlation > .8 and 0 < err < .1 and 0 < tail < .5
    print(f"Ising m=6, k=2, g={g:.9f}, J={j:.2f}, error={err:.8f}, "
          f"tail={tail:.8f}, correlation={correlation:.8f}")


def half_tick():
    # Energy-one state (|100>/sqrt(2) + (|010>+|001>)/2) with two local guesses.
    psi = np.array([0, .5, .5, 0, 1/np.sqrt(2), 0, 0, 0]).reshape(2, 4)
    t = clock(2)[1]
    close(np.diag([0, 1]) @ psi + psi @ np.diag([0, 1, 1, 2]), psi)
    probs = abs(t.conj().T @ psi @ np.kron(t, t).conj())**2
    guesses = labels(2, 2)
    eq_a = np.arange(2)[:, None] == guesses[None, :, 0]
    eq_b = np.arange(2)[:, None] == guesses[None, :, 1]
    p = probs[eq_a].sum()
    q = probs[eq_b].sum()
    close([p, q], .5 + 1/(2*np.sqrt(2)))
    half = np.diag([1, -1j]) @ t
    shifted = abs(half.conj().T @ psi @ np.kron(t, half).conj())**2
    close(shifted[eq_b].sum(), q)
    close(p + q, 1 + np.max(abs(t.conj().T @ half)))
    print(f"Two qubit witnesses, success probability each={p:.9f}")


def coarse(d):
    """Test every nonconstant binary label of d ticks and the even-d parity case."""
    h, t, *_ = clock(d)
    for mask in range(1, (1 << d)-1):
        chosen = (mask >> np.arange(d)) & 1
        p = chosen.mean()
        proj = (t * chosen) @ t.conj().T
        assert 2*np.linalg.norm(comm(h, proj)[:, 0]) >= d*np.sqrt(p*(1-p)) - tol
    if d % 2 == 0:
        # The clock occupies only 0 and d/2. Three readers record even or odd.
        a = d//2
        psi = np.zeros((d, 8), complex)
        psi[0, [0, 7]] = [.5, .5]
        psi[a, [0, 7]] = [.5, -.5]
        v = np.zeros((8, 8))
        v[0, 7] = v[7, 0] = a/2
        close(h @ psi + psi @ v.T, (a/2)*psi)
        close(width(v), d/2)
        probs = abs(t.conj().T @ psi)**2
        close(probs[:, 7], (np.arange(d) % 2)/d)
        close(probs[:, 0], (1 - np.arange(d) % 2)/d)
    return (1 << d)-2


if __name__ == "__main__":
    rng = np.random.default_rng(20261218)
    for d in range(2, 5):
        perfect(d)
    print("Exact perfect-record spectra passed for d=2,3,4")
    cases = [(2, 5, 2), (2, 7, 2), (3, 3, 1), (4, 3, 1)]
    print("Random local operator checks passed:", sum(random_sectors(rng, *args) for args in cases))
    ising_chain()
    half_tick()
    print("Binary clock partitions checked:", sum(coarse(d) for d in range(2, 10)))
