"""Check local elimination, order from ranks, simple spectra and the
positive-semidefinite realization directly in physical matrix coordinates.
All positions and the internal path coordinates are counted.
"""
from itertools import product

import numpy as np

from resonance import bare, calibrate, close, scalar_response


def path(d, b):
    N = len(d)
    D = np.diff(np.eye(N), axis=0)
    M = np.diag(d[:-1]+d[1:]).astype(complex)
    M += np.diag(1j*b - d[1:-1], 1) + np.diag(-1j*b - d[1:-1], -1)
    H = D.T @ np.linalg.solve(M, D)
    return D, M, H


def test_cut_rank(H):
    n = len(H)
    count = 0
    # Up to exchange of the two shores. Neither shore may be empty.
    for pattern in product([False, True], repeat=n-1):
        mask = np.array((False,)+pattern)
        if not mask.any():
            continue
        runs = (mask & ~np.roll(mask, 1)).sum()
        block = H[np.ix_(mask, ~mask)]
        assert np.linalg.matrix_rank(block, tol=1e-9) == runs
        count += 1
    return count


def test_principal(H, rng):
    # Every principal block and one independent diagonal perturbation per block.
    n = len(H)
    count = 0
    for bits in product([False, True], repeat=n):
        if sum(bits) < 2:
            continue
        support = np.flatnonzero(bits)
        matrix = H[np.ix_(support, support)] + np.diag(rng.uniform(-.5,.5,len(support)))
        ev, vec = np.linalg.eigh(matrix)
        assert np.min(np.diff(ev)) > 1e-8
        assert np.min(np.abs(vec)) > 1e-9
        count += 1
    return count


def block(H, V):
    """H tensor identity plus independent Hermitian terms on the visible sites."""
    m = len(V[0])
    A = np.kron(H, np.eye(m))
    for i, term in enumerate(V):
        A[m*i:m*(i+1), m*i:m*(i+1)] += term
    return A


def schur(A, n):
    return A[:n,:n] - A[:n,n:] @ np.linalg.solve(A[n:,n:], A[n:,:n])


def local_test(d, b, rng):
    N = len(d)
    D, M, H = path(d, b)
    close(H, bare(d, b, range(N-1)))
    close(H, H.conj().T)
    assert np.min(np.abs(H[~np.eye(N, dtype=bool)])) > 1e-7
    Hlocal = np.block([[np.zeros((N,N)), D.T], [D, -M]])
    close(Hlocal, Hlocal.conj().T)
    close(schur(Hlocal, N), H)
    z = rng.normal(size=(N,3,3)) + 1j*rng.normal(size=(N,3,3))
    V = z + z.conj().transpose(0,2,1)
    close(schur(block(Hlocal, V), 3*N), block(H, V))
    # Local contacts have no direct edge. The middle modes have degree at most four.
    assert np.max((abs(Hlocal-np.diag(np.diag(Hlocal))) > 1e-9).sum(axis=1)) <= 4
    return H


def positive_test(N, b, rng):
    edge = b/np.tan(np.pi/N)
    d = edge + 2.4
    D, M, H = path(np.full(N,d),b)
    assert np.min(np.linalg.eigvalsh(M)) > 0
    lam = 1/(d-edge)
    close(np.linalg.eigvalsh(H)[-1], lam)
    J = np.block([[lam*np.eye(N), D.T], [D, M]])
    ev = np.linalg.eigvalsh(J)
    close(ev[0], 0.)
    assert ev[1] > 1e-6
    Hnew = lam*np.eye(N) - H
    close(schur(J,N), Hnew)
    ev0, states = np.linalg.eigh(Hnew)
    close(ev0[0], 0.)
    # Align the new visible null amplitudes. This is a diagonal unitary.
    x = np.sqrt(N)*states[:,0]
    close(abs(x),1.)
    gauged = np.diag(x.conj()) @ Hnew @ np.diag(x)
    m = abs(1-lam*(d+1j*b))**2
    expected = (lam*(d*d+b*b)-d)/m
    orientation = -b/m
    close(gauged, bare(np.full(N,expected),orientation, range(N-1)))
    for _ in range(3):
        t = rng.uniform(-.02, .02, N-1)
        close(scalar_response(gauged, t), scalar_response(Hnew, t))
    if N >= 5:
        fitted, b2, triples, target = calibrate(gauged)
        close(fitted, expected)
        close(b2, orientation**2)
        close(triples, target)


def main():
    rng = np.random.default_rng(26002)
    cuts = blocks = 0
    for N in range(3, 12):
        b = .8
        # Sign-indefinite, random calibration and its positive realization.
        H = local_test(rng.uniform(-.6,.6,N), b, rng)
        cuts += test_cut_rank(H)
        blocks += test_principal(H, rng)
        positive_test(N, b, rng)
    print("N=3..11. Local path matches dense rule for independent qutrit detunings.")
    print(f"{cuts} distinct cuts matched the run count. {blocks} perturbed principal blocks simple.")
    print("9 positive local ground models with N-1 auxiliaries, no direct edges, maximum degree four.")


if __name__ == "__main__":
    main()
