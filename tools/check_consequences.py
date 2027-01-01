"""Numerical spot checks for the two written Paper V corollaries in DISCOVERIES.md.

Run from the repository root with NumPy installed:
    python3 -W error tools/check_consequences.py

Use natural logs, n >= 2 and finite-dimensional complex states. For an ensemble
with positive prior p, A averages root fidelity over independent labels drawn
from p, conditional on distinct labels. The ceiling holds for every p and is
attained with uniform p. For a density matrix split into n orthogonal subspaces,
b sums trace norms of all off-diagonal blocks, counting both directions.
The arbitrary-weight optimization is outside these tests of the sharp curves.
"""

from math import log, sqrt

import numpy as np


TOL = 1e-10


def entropy(rho):
    values = np.linalg.eigvalsh(rho)
    if values.min() < -TOL or abs(values.sum() - 1) > TOL:
        raise ValueError("Expected a positive semidefinite matrix of trace one")
    positive = values[values > 0]
    return -positive @ np.log(positive)


def h(n, a):
    """Entropy of one mass a and n-1 equal remaining masses."""
    if not 1 / n - TOL <= a <= 1 + TOL:
        raise ValueError(f"Invalid probability {a} for n={n}")
    return 0.0 if a >= 1 else -a * log(a) - (1 - a) * log((1 - a) / (n - 1))


def factor(rng, d, rank):
    z = rng.standard_normal((d, rank)) + 1j * rng.standard_normal((d, rank))
    return z / np.linalg.norm(z)


def ensemble_slack(p, factors):
    # For rho_i = B_i B_i*, root fidelity equals ||B_i* B_j||_1.
    n = len(p)
    states = [z @ z.conj().T for z in factors]
    chi = entropy(np.tensordot(p, states, axes=1)) - p @ [entropy(x) for x in states]
    weights = [p[i] * p[j] for i in range(n) for j in range(i)]
    roots = [np.linalg.norm(x.conj().T @ y, "nuc")
             for i, x in enumerate(factors) for y in factors[:i]]
    average = np.average(roots, weights=weights)
    return h(n, (1 + (n - 1) * average) / n) - chi


def block_slack(x, sizes):
    n = len(sizes)
    ends = np.cumsum(sizes)
    blocks = [slice(end - size, end) for end, size in zip(ends, sizes)]
    pinched = np.zeros_like(x)
    for s in blocks:
        pinched[s, s] = x[s, s]
    b = sum(np.linalg.norm(x[s, t], "nuc") for s in blocks for t in blocks if s != t)
    return entropy(pinched) - entropy(x) - (log(n) - h(n, (1 + b) / n))


def check_curves():
    rng = np.random.default_rng(1234543)
    samples, equalities = [], []
    for n in range(2, 9):
        for _ in range(80):
            d = rng.integers(1, 7)
            p = rng.dirichlet(np.ones(n))
            signals = [factor(rng, d, rng.integers(1, d + 1)) for _ in range(n)]
            sizes = rng.integers(1, 7, size=n)
            z = factor(rng, sizes.sum(), rng.integers(1, sizes.sum() + 1))
            samples.append((ensemble_slack(p, signals), block_slack(z @ z.conj().T, sizes)))

        for t in np.linspace(0, 1, 15):
            # Unit vectors with common overlap t, including both endpoints.
            r = sqrt(1 - t)
            vectors = r * np.eye(n) + (sqrt(1 + (n - 1) * t) - r) / n
            gram = vectors @ vectors.T / n
            equalities.append((ensemble_slack(np.full(n, 1 / n), vectors[:, :, None]),
                               block_slack(gram, [1] * n)))

    if not np.all(np.asarray(samples) >= -TOL):
        raise AssertionError(f"Minimum slacks {np.min(samples, axis=0)}")
    np.testing.assert_allclose(equalities, 0, atol=TOL, rtol=0, equal_nan=False)
    print(f"Each bound passed {len(samples)} random cases and {len(equalities)} "
          f"saturation cases at tolerance {TOL:g}.")


def compare_three_labels():
    # Nasser and Renes, https://arxiv.org/pdf/1701.03397#page=3, Prop. 1(ii)–(iii).
    q, f = 3, 0.5
    ceiling = h(q, (1 + (q - 1) * f) / q)
    ii = log(q / 2) + log(2) * sqrt(1 - f**2)
    iii = log(1 + sqrt(q**2 - (1 + (q - 1) * f)**2))
    np.testing.assert_allclose([ceiling, ii, iii], [0.868, 1.006, 1.174], atol=0.0005, rtol=0)
    print(f"Three uniform labels, A = 1/2. Ceiling {ceiling:.6f} nats. "
          f"Nasser–Renes (ii) {ii:.6f}, (iii) {iii:.6f} nats.")


if __name__ == "__main__":
    check_curves()
    compare_three_labels()
