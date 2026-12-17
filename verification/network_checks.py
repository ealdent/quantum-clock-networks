#!/usr/bin/env python3
"""Reproduce finite checks for mixed quantum clock links and a four-node tree.

Run with Python 3.10+ and NumPy. No network, input files or output files needed.
Energy is in units of one level spacing. Agreement is the magnitude of a
canonical relative-phase Fourier moment. The star test compares the six
measured moments with the path products in Theorem 1.
"""
from itertools import combinations, product
from math import comb
import numpy as np

TOL = 3e-11


def check(actual, expected):
    np.testing.assert_allclose(actual, expected, atol=TOL, rtol=TOL)


def density(rho):
    check(rho, rho.conj().T)
    check(np.trace(rho), 1)
    if np.linalg.eigvalsh(rho)[0] < -TOL:
        raise AssertionError("Density operator has a negative eigenvalue")


def tensor(matrices):
    result = np.array([[1.0]])
    for matrix in matrices:
        result = np.kron(result, matrix)
    return result


def mode_norm(rho, q, k=1):
    """Trace norm of the kth mode, as a sum over its disjoint blocks."""
    return sum(np.linalg.svd(rho[np.ix_(q == n, q == n + k)],
                             compute_uv=False).sum()
               for n in range(int(q.max()) + 1 - k))


def phase_seed(rho, q, k):
    """Construct isometries V_n whose Gram matrix is an optimal phase seed.

    Each row of vectors labels a string in the input. Columns on a fixed
    charge block of V are orthonormal. The contraction between blocks n and
    n+k is chosen to achieve the trace norm of their coherence block.
    """
    size = len(q)
    V = np.zeros((size, size), complex)
    blocks = [np.flatnonzero(q == n) for n in range(q.max() + 1)]
    fresh = 0
    for n, ix in enumerate(blocks):
        width = len(ix)
        if n < k:
            V[fresh:fresh + width, ix] = np.eye(width)
        else:
            prev = blocks[n - k]
            A = rho[np.ix_(prev, ix)]
            U, _, Vh = np.linalg.svd(A, full_matrices=False)
            D = Vh.conj().T @ U.conj().T
            V[:, ix] = V[:, prev] @ D.conj().T
            # D is a partial isometry. I-DD* is its own positive square root.
            V[fresh:fresh + width, ix] = np.eye(width) - D @ D.conj().T
        fresh += width
        check(V[:, ix].conj().T @ V[:, ix], np.eye(width))
    T = V.conj().T @ V
    if np.linalg.eigvalsh(T)[0] < -TOL:
        raise AssertionError("Phase seed is not positive")
    check(np.sum(rho * T.T * ((q[None, :] - q[:, None]) == k)),
          mode_norm(rho, q, k))
    return V


def compress(R, copies, k=1):
    """Apply both physical local maps, retaining every Fourier outcome.

    Input basis x labels |x>_A |complement(x)>_B, so Bob's physical charge
    is Q-q[x]. Output matrix indexes |n>_A |Q-n>_B, n=0,...,Q.
    """
    density(R)
    rho = tensor([R] * copies)
    d = len(R)
    q = np.array([sum(s) for s in product(range(d), repeat=copies)])
    Q = int(q.max())
    V = phase_seed(rho, q, k)
    multiplicity = np.bincount(q)
    D = int(multiplicity.max())
    label = np.empty(len(q), int)
    for n, width in enumerate(multiplicity):
        label[q == n] = np.arange(width)
    Acheck = np.zeros_like(rho, dtype=complex)
    outputs = []
    col = np.arange(len(q))
    for r in range(D):
        phase = np.exp(2j * np.pi * r * label / D)
        A = np.zeros((Q + 1, len(q)), complex)
        A[q, col] = phase / np.sqrt(D)
        Acheck += A.conj().T @ A
        # Bob applies the known diagonal correction and an isometry. The
        # leading array index is the zero-energy ancilla that he discards.
        B = np.zeros((len(q), Q + 1, len(q)), complex)
        B[:, Q - q, col] = V * phase.conj()[None, :]
        check(B.reshape(-1, len(q)).conj().T @ B.reshape(-1, len(q)),
              np.eye(len(q)))
        # Restrict the product of the two local Kraus maps to the occupied
        # fixed-total input and output subspaces.
        K = A[None, :, :] * B[:, ::-1, :]
        out = np.sum(K @ rho @ K.conj().transpose(0, 2, 1), axis=0)
        check(np.trace(out), 1 / D)
        outputs.append(D * out)
    check(Acheck, np.eye(len(q)))
    for out in outputs:
        check(out, outputs[0])
    out = outputs[0]
    density(out)
    best = mode_norm(rho, q, k)
    check(np.trace(out, offset=k), best)
    print(f"  d={d}, m={copies}, k={k}, outcomes={D}, "
          f"attained={np.trace(out, offset=k).real:.10f}, upper={best:.10f}")
    return out, best


def tree_check(links):
    """Three independent links meeting at vertex 0. Leaves 1,2,3."""
    matrices, moments = zip(*links)
    d = len(matrices[0])
    Q = d - 1
    q = np.array(list(product(range(d), repeat=3)))
    N = np.column_stack((q.sum(axis=1), Q - q))
    lookup = {tuple(row): i for i, row in enumerate(N)}
    if len(lookup) != len(N):
        raise AssertionError("Tree map was not injective")
    rho = tensor(matrices)
    # Each leaf retains the complementary occupation. In the occupied basis
    # the relative-angle measurement at the center acts by a diagonal phase
    # followed by replacing its three charge labels with their sum.
    corrected = np.zeros_like(rho)
    complete = np.zeros_like(rho)
    for j, l in product(range(d), repeat=2):
        delta = 2 * np.pi * np.array([0, j, l]) / d
        z = np.exp(1j * (q @ delta)) / d
        center = np.zeros((3 * Q + 1, len(q)), complex)
        center[N[:, 0], np.arange(len(q))] = z
        complete += center.conj().T @ center
        correction = np.exp(1j * (N[:, 1:] @ delta))
        w = center[N[:, 0], np.arange(len(q))] * correction
        branch = w[:, None] * rho * w.conj()[None, :]
        check(d**2 * branch, rho)
        corrected += branch
    check(complete, np.eye(len(q)))
    density(corrected)
    print(f"Four-node star, {d**2} relay outcomes, all retained")
    for a, b in combinations(range(4), 2):
        g = np.eye(4, dtype=int)[a] - np.eye(4, dtype=int)[b]
        z = sum(corrected[i, lookup[tuple(row + g)]]
                for i, row in enumerate(N) if tuple(row + g) in lookup)
        path = [v - 1 for v in (a, b) if v != 0]
        expected = np.prod([moments[e] for e in path])
        check(z, expected)
        print(f"  {a}-{b}: measured={z.real:.10f}, path={expected:.10f}")


def main():
    print("Mixed fixed-total links, direct channel checks")
    rng = np.random.default_rng(20261216)
    links = []
    for _ in range(3):
        x = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        R = x @ x.conj().T
        R /= np.trace(R)
        links.append(compress(R, 2))
    # Separate harmonic optimization. No simultaneous claim for arbitrary
    # complex mixed states. For the pure qubit benchmark the bound is an
    # independent binomial overlap calculation.
    compress(R, 2, k=2)
    compress(R, 3)
    m = 4
    pure = np.ones((2, 2)) / 2
    _, best = compress(pure, m)
    check(best, sum(np.sqrt(comb(m, n) * comb(m, n + 1))
                    for n in range(m)) / 2**m)
    tree_check(links)
    print("All checks passed.")


if __name__ == "__main__":
    main()
