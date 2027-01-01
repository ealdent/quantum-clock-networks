"""Find all single-gap axes without using the pairing formula as input."""
from functools import reduce
import numpy as np


def solve(n, d):
    # General complex Hermitian matrix supported on the two d-diagonals.
    basis = []
    for j in range(n-d):
        for phase in (1., 1j):
            x = np.zeros((n, n), complex)
            x[j, j+d] = phase
            x[j+d, j] = np.conj(phase)
            basis.append(x)
    rows = np.asarray(basis).sum(-1).T
    eq = np.vstack((rows.real, rows.imag))
    rhs = np.r_[np.ones(n), np.zeros(n)]
    coeff, _, rank, _ = np.linalg.lstsq(eq, rhs, rcond=None)
    assert rank == len(basis)
    if np.linalg.norm(eq @ coeff-rhs) > 1e-10:
        assert n % (2*d)
        return None
    assert n % (2*d) == 0
    return np.einsum("p,pij->ij", coeff, basis)


def recover(terms):
    k, other = sorted(terms, key=lambda x: np.linalg.eigvalsh(x)[0])
    n = k.shape[0]
    assert np.linalg.eigvalsh(other)[0] >= 1.-1e-9
    p = k+other-n*np.eye(n)
    rho = (np.eye(n)-p)/(n-1)
    assert abs(rho.trace()-1) < 1e-10
    assert np.linalg.norm(p@rho) < 1e-10
    spectrum, u = np.linalg.eigh(k)
    assert np.linalg.norm(spectrum-np.arange(n)) < 1e-10
    # Fix each otherwise arbitrary column phase with the distinguished ray.
    _, v = np.linalg.eigh(p)
    r = u.conj().T @ v[:, -1]
    assert np.linalg.norm(abs(r)-1/np.sqrt(n)) < 1e-10
    u *= r/abs(r)
    axes = {}
    for d in range(1, n):
        x = solve(n, d)
        if x is None:
            continue
        assert np.linalg.norm(x@x-np.eye(n)) < 1e-9
        x = u @ x @ u.conj().T
        assert np.linalg.norm(x@p-p) < 1e-9
        y = k@x-x@k
        assert np.linalg.norm(k@y-y@k-d*d*x) < 1e-8
        z = (x@k@x-k)/d
        assert np.linalg.norm(z@z-np.eye(n)) < 1e-9
        assert np.linalg.norm(x@z+z@x) < 1e-9
        axes[d] = (x, z)
    return axes


def run(n, rng):
    a = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
    u = np.linalg.qr(a)[0]
    k = u @ np.diag(np.arange(n)) @ u.conj().T
    p = u @ (np.ones((n, n))/n) @ u.conj().T
    axes = recover((n*np.eye(n)+p-k, k))
    for d, (x, z) in axes.items():
        pairs = [j+d if j % (2*d) < d else j-d for j in range(n)]
        assert np.linalg.norm(x-u[:, pairs]@u.conj().T) < 1e-9
        assert np.linalg.norm(z@k-k@z) < 1e-9
    if n & (n-1) == 0:
        count = n.bit_length()-1
        assert set(axes) == {1 << j for j in range(count)}
        for d, (x, z) in axes.items():
            for local, actual in (([[0, 1], [1, 0]], x), ([[1, 0], [0, -1]], z)):
                reference = reduce(np.kron, [
                    local if (1 << j) == d else np.eye(2) for j in reversed(range(count))])
                assert np.linalg.norm(actual-u@reference@u.conj().T) < 1e-9
    if n == 6:
        # Surviving gap solutions need not be mutually local outside powers of 2.
        assert set(axes) == {1, 3}
        assert np.linalg.norm(axes[1][1]@axes[3][0]-axes[3][0]@axes[1][1]) > 1
    return len(axes)


if __name__ == "__main__":
    random = np.random.default_rng(912391)
    count = sum(run(n, random) for n in range(2, 25))
    print(f"276 gap tests in 23 randomly rotated systems, {count} unique solutions and a nonlocal control")
