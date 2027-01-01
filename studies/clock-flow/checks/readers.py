"""Same apparatus, same instrument effects and the same two local outputs."""
from itertools import product
import numpy as np
from scipy.optimize import brentq


def cancel(p):
    j = p.argmax()
    z = np.ones(p.size, complex)
    if p[j] >= .5:
        z[j] = -1
        return z
    signed = 0.
    mask = []
    for a, t in enumerate(p):
        if a == j:
            continue
        if signed > 0:
            signed -= t
            mask.append(a)
        else:
            signed += t
    assert abs(signed) <= p[j]+1e-14
    u = p[mask].sum()
    v = p.sum()-u-p[j]
    angle = brentq(lambda t: abs(v+u*np.exp(1j*t))-p[j], 0., np.pi)
    z[mask] = np.exp(1j*angle)
    z[j] = -(u*np.exp(1j*angle)+v)/p[j]
    return z


def orbit():
    # Hilbert order: a pair of qutrits, 7 clock positions, memory bit.
    n = 7
    p = np.array([.25, .25, .5])
    idle = np.diag(np.sqrt(p)).ravel()
    keep = np.outer(idle, idle)
    pos = np.arange(n)
    F = np.exp(2j*np.pi*np.outer(pos, pos)/n)/np.sqrt(n)
    energy = 2*np.pi*pos/n
    H = np.kron((F*energy) @ F.conj().T, np.eye(2))
    start = np.eye(2*n)[0]
    # Conjugate so the memory says 1 on all positions except 0.
    perm = np.arange(2*n)
    perm[2:] ^= 1
    H = H[np.ix_(perm, perm)]
    K = np.kron(np.eye(9)-keep, H)
    eig, basis = np.linalg.eigh(K)
    assert min(eig) > -1e-12 and np.linalg.norm(K @ np.kron(idle, start)) < 1e-12
    P = np.diag([1., 1., 0.])
    raw = []
    for A in (P, np.diag([1., -1., 0.])):
        assert np.allclose(A.T @ A, P) and np.allclose(P @ A, A)
        x = (np.kron(A, np.eye(3)) @ idle).reshape(3, 3)
        q = np.vdot(x, x).real
        assert abs(q-.5) < 1e-13
        raw.append((x @ x.T/q, x.T @ x/q))
        v = np.kron(x.ravel()/np.sqrt(q), start)
        target = abs(idle @ x.ravel())**2/q
        assert abs(np.vdot(v, K @ v)-(1-target)*np.pi*(1-1/n)) < 2e-12
        for j in range(n+1):
            y = basis @ (np.exp(-1j*j*eig)*(basis.conj().T @ v))
            blank = np.linalg.norm(y[::2])**2
            assert abs(blank-(1 if j in (0, n) else target)) < 1e-12
    assert np.allclose(raw[0], raw[1])

    # A deterministic phase operation with no recorded outcome activates
    # the writer too. Both local reductions equal their idle values.
    kick = np.diag([1., 1., -1.])
    x = (np.kron(kick, np.eye(3)) @ idle).reshape(3, 3)
    assert np.allclose(x @ x.T, np.diag(p)) and np.allclose(x.T @ x, np.diag(p))
    assert abs(np.vdot(idle, x.ravel())) < 1e-13
    v = np.kron(x.ravel(), start)
    for j in range(n+1):
        y = basis @ (np.exp(-1j*j*eig)*(basis.conj().T @ v))
        assert abs(np.linalg.norm(y[::2])**2-int(j in (0, n))) < 1e-12


def random_checks():
    rng = np.random.default_rng(239)
    for n, _ in product(range(2, 10), range(25)):
        p = rng.dirichlet(np.full(n, .3))
        phases = cancel(p)
        assert max(abs(abs(phases)-1)) < 1e-11
        low = max(0., 2*max(p)-1)
        assert abs(abs(p @ phases)-low) < 1e-12
        # A general coherent matrix with each prescribed marginal can be
        # mixed with an incoherent coupling with the same marginal.
        D = np.outer(p, p)
        for _ in range(100):
            a, b = rng.choice(n, size=2, replace=False)
            c, d = rng.choice(n, size=2, replace=False)
            shift = rng.random()*min(D[a, d], D[b, c])
            D[a, c] += shift
            D[b, d] += shift
            D[a, d] -= shift
            D[b, c] -= shift
        assert np.allclose(D.sum(0), p) and np.allclose(D.sum(1), p)
        assert np.sqrt(np.sum(p*np.diag(D))) >= low-1e-12


if __name__ == "__main__":
    orbit()
    random_checks()
    print("126-dimensional fixed Hamiltonian, matched effects and marginals, phase-only control, 24 reads")
    print("200 phase optima and 200 incoherent competitors")
