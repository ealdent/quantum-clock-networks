"""Checks for CHIRAL.md and examples in ORIENTATION.md. Requires NumPy."""
from itertools import product
from math import pi
import numpy as np

rng = np.random.default_rng(4967)


def adj(a):
    return a.conj().T


def orbit(u, p, t):
    w = np.linalg.matrix_power(u, t)
    return w @ p @ adj(w)


def cycle_effect():
    f, a, b, c = np.eye(4)
    u = np.array([f, b, c, -a]).T
    np.testing.assert_allclose(np.linalg.matrix_power(u, 6), np.eye(4))
    p = np.outer(f+a, f+a)/2 + np.outer(b, b)
    A, B, C, D = (orbit(u, p, j) for j in range(4))
    K = A @ D
    assert np.array_equal(K, D @ A)
    assert np.array_equal(K @ B @ K, K/2) and not np.any(K @ C @ K)
    triplets = [[A, B, D], [D, C, A]]
    v = np.zeros((64, 64))
    for i, j, k in product(range(4), repeat=3):
        v[16*k+4*i+j, 16*i+4*j+k] = 1
    effect = (np.eye(64) + v + adj(v))/3
    np.testing.assert_allclose(effect @ effect, effect)
    for rep in range(8):
        w = np.linalg.qr(rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4)))[0]
        frame = np.kron(w, np.kron(w, w))
        np.testing.assert_allclose(frame @ effect, effect @ frame, atol=1e-14)
        pplus, pminus = [np.trace(effect @ frame @ (np.kron(x, np.kron(y, z))/8)
                                  @ adj(frame)) for x, y, z in triplets]
        np.testing.assert_allclose([pplus, pminus, (1+pplus-pminus)/2],
                                   [3/8, 1/3, 25/48], atol=1e-14)
    # Every ordered pair of dates has the same principal angles in both lists.
    for i, j in product(range(3), repeat=2):
        values = [np.linalg.svd(a[i] @ a[j], compute_uv=False) for a in triplets]
        np.testing.assert_allclose(*values, atol=1e-14)
    e, q = np.linalg.eig(u)
    np.testing.assert_allclose(adj(q) @ q, np.eye(4), atol=1e-14)
    return adj(q) @ p @ q


def projection(r):
    if r == 2:
        return cycle_effect()
    if r == 3:
        v = np.exp(2j*pi*np.outer(np.arange(3), np.arange(3))/3)/np.sqrt(3)
        return np.block([[np.eye(3), v], [adj(v), np.eye(3)]])/2
    a = np.zeros((r, 2*r), dtype=complex)
    for j in range(r):
        a[j, 2*j:2*j+2] = 0.5
        a[(j+1) % r, 2*j:2*j+2] = np.array([1, -1])*(1j if j == 0 else 1)/2
    return adj(a) @ a


def find_cycle(a, ell):
    """Search all simple cycles through ell in both directions, removing rotations."""
    edges = [np.flatnonzero(abs(row) > 1e-11) for row in a]
    nonreal = np.zeros(ell+1, dtype=int)
    counts = np.zeros_like(nonreal)

    def visit(path, z):
        i = path[-1]
        for j in edges[i]:
            if j == path[0] and len(path) >= 3:
                counts[len(path)] += 1
                w = z*a[i, j]
                assert abs(w) > 1e-13
                nonreal[len(path)] += abs(w.imag) > 1e-9*abs(w)
            elif len(path) < ell and j > path[0] and j not in path:
                visit(path+[j], z*a[i, j])
    for j in range(len(a)):
        visit([j], 1)
    assert list(np.flatnonzero(nonreal)) == [ell]
    return sum(counts), nonreal[-1]


def empirical_witness(p, ell):
    """Evaluate the signed difference for normalized states. Repeat for conjugation."""
    energy = 2.**np.arange(len(p))
    assert len(np.unique(energy[:, None]-energy)) == len(p)*(len(p)-1)+1
    rho = p/p.trace()

    def loop(times):
        x = np.eye(len(p))
        for t in times:
            u = np.exp(1j*t*energy)
            x = x @ (u[:, None]*rho*u.conj())
        return x.trace()
    signal = 0
    for _ in range(24):
        t = rng.uniform(size=ell)
        diff = loop(t)-loop(-t)
        signal = max(signal, abs(diff.real))
        for k in range(2, ell):
            assert abs((loop(t[:k])-loop(-t[:k]).conjugate())) < 5e-14
    assert signal > (0.18/p.trace().real)**ell
    return signal


def scalar_tests():
    # Uniform distribution on {0,1,2} is reflection symmetric, Exp(1) has no ceiling.
    t = np.linspace(1e-3, 1, 1000)

    def b(f):
        return f(t)**2*f(2*t).conj()
    assert max(abs(b(lambda x: (1+np.exp(1j*x)+np.exp(2j*x))/3).imag)) < 1e-14
    f = b(lambda x: 1/(1-1j*x))
    np.testing.assert_allclose(f.imag, 2*t**3/((1+t*t)**2*(1+4*t*t)), rtol=1e-9)
    # Power tail with infinite mean from a nonnegative stable law of exponent 1/2.
    g = b(lambda x: np.exp(-np.sqrt(-1j*x)))
    assert min((f*g).imag) > 0


if __name__ == "__main__":
    scalar_tests()
    for r in range(2, 10):
        p = projection(r)
        np.testing.assert_allclose(p @ p, p, atol=1e-14)
        assert np.linalg.matrix_rank(p) == r
        ell = {2: 3, 3: 4}.get(r, r)
        total, n = find_cycle(p, ell)
        assert find_cycle(np.eye(len(p))-p, ell) == (total, n)
        signal = empirical_witness(p, ell)
        print(f"rank {r}, shortest {ell}, {n}/{total} nonreal, real trace change {signal:.4g}")
    for d in range(3, 11):
        w = np.roll(np.eye(d, dtype=complex), 1, axis=1)
        w[-1, 0] = 1j
        a = 3*np.eye(d)+w+adj(w)
        assert np.linalg.eigvalsh(a)[0] > 0
        assert find_cycle(a, d) == (2, 2)
    print("cycle probabilities 3/8 and 1/3; success 25/48; scalar and mixed checks passed")
