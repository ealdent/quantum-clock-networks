"""Deterministic numerical checks of appendix B. Requires Python 3 and NumPy.

Finite grids illustrate the identities and inequalities. They do not prove
the continuum bounds. All norm calculations here use the sampled grid.
"""

import numpy as np


def check_wirings(rng):
    """Two binary channels and the cross-copy wiring at both sites."""
    a, b = rng.random((2, 4096, 2))
    p, q = (np.stack((1.0 - x, x), axis=1) for x in (a, b))
    mass = np.einsum("bji,bij->b", p, q)
    predicted = 1.0 + (a[:, 1] - a[:, 0]) * (b[:, 1] - b[:, 0])
    np.testing.assert_allclose(mass, predicted, atol=1e-15, rtol=0)
    print("B1    4,096 binary wirings verified")


def check_chains(rng):
    """Each chain ends at the swap of its first pair of response values."""
    paths = rng.random((2048, 13, 2))
    paths[:, -1] = paths[:, 0, ::-1]
    # Smooth many paths to exercise the strictly positive lower bound.
    for _ in range(4):
        paths[:1024, 1:-1] = (
            paths[:1024, :-2] + 2 * paths[:1024, 1:-1] + paths[:1024, 2:]
        ) / 4
    delta = paths.max(axis=2).min(axis=1)
    kappa = np.abs(np.diff(paths, axis=1)).max(axis=(1, 2))
    defect = paths.prod(axis=2).max(axis=1)
    nontrivial = np.count_nonzero(delta > kappa)
    assert nontrivial > 100
    assert np.all(defect >= delta * (delta - kappa) - 1e-15)
    # Two vertices attain the scalar bound.
    a = rng.random(512)
    b = a * rng.random(512)
    pair = np.stack((a, b), axis=-1)
    tight = np.stack((pair, pair[:, ::-1]), axis=1)
    actual = tight.prod(axis=2).max(axis=1)
    np.testing.assert_allclose(actual, a * (a - (a - b)), atol=2e-16, rtol=0)
    print(f"B1    {nontrivial} positive chain bounds and 512 equality cases verified")


def log_k(d):
    j = np.arange(1, d + 1)
    return 4 * np.log(2 * np.cos((2 * j - 1) * np.pi / (8 * d))).sum() - np.log(2)


def check_probes(rng):
    t = 2 * np.pi * np.arange(4096) / 4096
    half = t.size // 2
    np.testing.assert_allclose(np.exp(log_k(1)), 3 + 2 * np.sqrt(2))
    for d in range(1, 17):
        k = np.exp(log_k(d))
        phase = np.outer(np.arange(1, d + 1), t)
        modes = np.vstack((np.ones_like(t), np.cos(phase), np.sin(phase)))
        f = rng.normal(size=(32, 2 * d + 1)) @ modes
        f /= np.abs(f).max(axis=1, keepdims=True)
        product = f[:, :half] * f[:, half:]
        assert np.all(np.abs(product).max(axis=1) >= 1 / k - 1e-13)
        # Test the minimum exact reconstruction grid from B3.
        m = 2 * d + 1
        arg = np.pi * np.arange(2 * m) / m
        phi = np.outer(np.arange(1, d + 1), arg)
        grid = np.vstack((np.ones(2 * m), np.cos(phi), np.sin(phi)))
        params = rng.normal(size=(32, 2 * d + 1))
        samples = params @ grid
        pair_max = np.abs(samples[:, :m] * samples[:, m:]).max(axis=1)
        dense_peak = np.abs(params @ modes).max(axis=1)
        assert np.all(pair_max >= dense_peak**2 / (k * np.sqrt(m)) - 1e-13)
        theta = (2 * np.arange(1, d + 1) - 1) * np.pi / (4 * d)
        f_star = np.prod(2 * (np.cos(t) + np.cos(theta)[:, None]), axis=0) / np.sqrt(2)
        np.testing.assert_allclose(np.max(np.abs(f_star)) ** 2, k, rtol=1e-13)
        actual = f_star[:half] * f_star[half:]
        exact = (-1) ** d * np.cos(2 * d * t[:half])
        np.testing.assert_allclose(actual, exact, atol=2e-12, rtol=0)
    print("B2–B3 512 sampled probes, 512 finite grids and extremal products for d = 1,...,16 verified")


def check_midpoint():
    j = np.arange(200000, dtype=float)
    catalan = np.sum(1 / (4 * j + 1) ** 2 - 1 / (4 * j + 3) ** 2)
    for d in range(1, 257):
        error = log_k(d) + np.log(2) - 8 * catalan * d / np.pi
        assert 0 <= error <= np.pi**2 / (48 * d)
    print("B3    midpoint error checked for d = 1,...,256")


if __name__ == "__main__":
    random = np.random.default_rng(628)
    check_wirings(random)
    check_chains(random)
    check_probes(random)
    check_midpoint()
