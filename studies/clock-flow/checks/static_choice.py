"""Finite, time-independent selection of instruments from a diagonal pair."""
from itertools import product
import numpy as np


def choi(ops):
    # Indices are output, input, output, input.
    return np.einsum("lab,lcd->abcd", ops, ops.conj())


def act(kernel, x):
    return np.einsum("abcd,bd->ac", kernel, x)


def verify(n, rng):
    p = np.arange(1, n+1, dtype=float)
    p /= p.sum()
    rho = np.diag(p)
    constraint = np.diag(np.arange(n))
    # Three generic Kraus operators, normalized by a single isometry.
    raw = rng.normal(size=(3*n, n))+1j*rng.normal(size=(3*n, n))
    ops = np.linalg.qr(raw)[0].reshape(3, n, n)
    k = choi(ops)
    avg = np.zeros_like(k)
    # Cube roots distinguish all the weights from -2 through 2 from zero.
    for phases in product(range(3), repeat=n):
        z = np.exp(2j*np.pi*np.asarray(phases)/3)
        twist = z[:, None]*z.conj()
        np.testing.assert_allclose(twist*rho, rho, atol=1e-13)
        np.testing.assert_allclose(twist*constraint, constraint, atol=1e-13)
        avg += choi(ops*twist)
    avg /= 3**n
    same = np.zeros_like(avg)
    for a, b, c, d in np.ndindex(avg.shape):
        if (a == b and c == d) or (a == c and b == d):
            same[a, b, c, d] = k[a, b, c, d]
    assert np.linalg.norm(avg-same) < 1e-12
    weights = np.einsum("abab->ab", avg)
    assert np.max(abs(weights.sum(0)-1)) < 1e-12
    assert np.linalg.norm(act(avg, rho)-np.diag(weights@p)) < 1e-12
    assert np.linalg.norm(act(avg, rho)-rho) > .01
    # Both identity and replacement by the same stationary state fit.
    replace = np.einsum("ac,bd->abcd", rho, np.eye(n))
    idle = choi(np.eye(n)[None, :, :])
    for law in (idle, replace):
        assert np.linalg.norm(act(law, rho)-rho) < 1e-13
    assert np.linalg.norm(act(idle-replace, np.diag(np.eye(n)[0]))) > .3
    # Move to a different energy with a single ray, invisible in its phase.
    jump = np.zeros((1, n, n), complex)
    jump[0, 0, -1] = 1
    assert np.linalg.norm(choi(jump*twist)-choi(jump)) < 1e-12
    assert abs(act(choi(jump), rho)[0, 0]-p[-1]) < 1e-13
    # Two phase filters isolate every off-diagonal matrix unit.
    x = ops[0]
    for i, j in product(range(n), repeat=2):
        if i == j:
            continue
        def turn(t, angle, matrix):
            z = np.ones(n, complex)
            z[t] = np.exp(1j*angle)
            return z[:, None]*matrix*z.conj()
        across = x-turn(i, np.pi, x)
        row = (across-1j*turn(i, np.pi/2, across))/4
        isolated = (row-turn(j, np.pi, row))/2
        assert np.linalg.norm(isolated-np.outer(np.eye(n)[i], np.eye(n)[j])*x[i, j]) < 1e-13


if __name__ == "__main__":
    rng = np.random.default_rng(527)
    for n in range(2, 6):
        for _ in range(5):
            verify(n, rng)
    print("20 instruments in dimensions 2 to 5, exact finite phase averages and 200 entry tests")
    print("Matched stationary states for idle and replacement laws, nonunitary jump controls")
