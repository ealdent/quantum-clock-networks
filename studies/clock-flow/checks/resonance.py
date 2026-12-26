"""Independent bare-matrix checks of the finite resonance experiment.

Build H before testing any inverse inference. No choice of time step,
iteration of a propagator, or postselected branch enters scalar_response.
"""
from itertools import combinations, permutations, product

import numpy as np

TOL = 4e-10


def close(x, y):
    np.testing.assert_allclose(x, y, atol=TOL, rtol=TOL)


def signs(order):
    rank = np.argsort(order)
    return np.sign(rank[None, :] - rank[:, None])


def bare(d, b, order, orientation=None):
    """All-ones null vector. Position 0 is the reference."""
    n = len(d) - 1
    assert sorted(order) == list(range(n))
    S = signs(order) if orientation is None else orientation
    L = d[0] + np.diag(d[1:]) + 1j*b*S
    close(L, L.conj().T)
    C = np.column_stack((-np.ones(n), np.eye(n)))
    H = C.T @ np.linalg.solve(L, C)
    close(H, H.conj().T)
    close(H.sum(axis=1), 0)
    assert np.linalg.matrix_rank(H, tol=1e-9) == n
    return H


def response(H, terms):
    """Return minus the required reference term using only the raw law."""
    m = len(terms[0])
    A = np.kron(H, np.eye(m))
    for j, T in enumerate(terms, 1):
        A[j*m:(j+1)*m, j*m:(j+1)*m] += T
    X = np.linalg.solve(A[m:, m:], -A[m:, :m])
    F = A[:m, :m] + A[:m, m:] @ X
    close(F, F.conj().T)
    return F


def scalar_response(H, t):
    v = response(H, np.asarray(t)[:, None, None])[0, 0]
    close(v.imag, 0)
    return v.real


def calibrate(H, r=0.037, s=-0.041, t=0.052):
    n = len(H) - 1

    def drive(sites, strength):
        return np.array([strength if j in sites else 0 for j in range(n)])

    a = np.array([1/scalar_response(H, drive([j], r)) - 1/r for j in range(n)])

    def read(sites, strength, ref):
        u = drive(sites, strength)
        raw = u / (1 - (a-ref)*u)
        f = scalar_response(H, raw)
        return f / (1-ref*f)

    readings = np.array([[read(ij, y, 0) for y in (r, s)]
                         for ij in combinations(range(n), 2)])
    f, g = readings[0]
    close(readings, np.tile([f, g], (len(readings), 1)))
    assert abs(f-g) > 1e-4
    h, m = np.linalg.solve([[2, -f], [2, -g]], [(2*r-f)/r**2, (2*s-g)/s**2])
    b2 = m - h*h
    assert b2 >= -TOL
    triples = np.array([read(ijk, t, h) for ijk in combinations(range(n), 3)])
    target = t*(3-b2*t**2)/(1-3*b2*t**2)
    return np.r_[h, a-h], b2, triples, target


def probe(H, d, b, a, j):
    """0-based nonreference labels. Read nullities of a closed matrix."""
    X = np.array([[0, 1], [1, 0]])
    Y = np.array([[0, -1j], [1j, 0]])
    Z = np.diag([1, -1])
    A = np.kron(H, np.eye(2))
    for i, P in [(0, Z), (a+1, X), (j+1, Y)]:
        # Calibrated +P/b, excluding poles
        T = np.linalg.solve(b*np.eye(2) - d[i]*P, P)
        A[2*i:2*i+2, 2*i:2*i+2] += T
    ev = np.abs(np.linalg.eigvalsh(A))
    assert np.min(ev[ev > 1e-9]) > 1e-6
    return np.count_nonzero(ev <= 1e-9)


def physical_gauge(H, rng):
    n = len(H)
    psi = rng.uniform(.5, 1.5, n) * np.exp(1j*rng.uniform(-3, 3, n))
    psi /= np.linalg.norm(psi)
    Dinv = np.diag(1/psi)
    raw = Dinv.conj().T @ H @ Dinv
    close(raw @ psi, 0)
    p = np.abs(psi)**2
    T = rng.normal(0, .02, n-1)
    close(scalar_response(raw, T)*p[0], scalar_response(H, p[1:]*T))


def main():
    rng = np.random.default_rng(26001)
    d = np.array([1.7, 2., 2.25, 2.5, 2.75])
    b = .75
    # Same real scalar data, different orders. Deliberately nonuniform weights.
    t = rng.uniform(-.2, .2, (20, 4))
    orders = list(permutations(range(4)))
    base = bare(d, b, orders[0])
    predictions = [scalar_response(base, z) for z in t]
    for order in orders:
        H = bare(d, b, order)
        physical_gauge(H, rng)
        inferred, b2, tests, target = calibrate(H)
        close(inferred, d)
        close(b2, b*b)
        close(tests, target)
        close([scalar_response(H, z) for z in t], predictions)
        # +iX then +iY after +iZ gives minus identity. Swapping gives identity.
        for i, j in combinations(range(4), 2):
            assert probe(H, d, b, i, j) == 2 * (order.index(j) < order.index(i))
    print("24 orders agree on 20 further scalar settings. All 144 qubit comparisons recover the pair order.")
    # Include every tournament through five nonreference sites, whether or not it works.
    for n in (3, 4, 5):
        pairs = list(combinations(range(n), 2))
        d = np.arange(n+1)*.1 + 8.
        count = good = uniform = 0
        for bits in product([-1, 1], repeat=len(pairs)):
            S = np.zeros((n, n))
            for (i, j), v in zip(pairs, bits):
                S[i, j], S[j, i] = v, -v
            H = bare(d, 1., range(n), S)
            assert np.linalg.eigvalsh(H)[1] > 0
            inferred, b2, tests, target = calibrate(H)
            close(inferred, d)
            close(b2, 1)
            cycles = [abs(S[i,j]+S[j,k]+S[k,i]) == 3 for i,j,k in combinations(range(n), 3)]
            close(tests, np.where(cycles, 3*.052, target))
            good += int(not any(cycles))
            uniform += int(np.ptp(tests) < TOL)
            count += 1
        assert (good, uniform) == {3:(6,8), 4:(24,24), 5:(120,120)}[n]
        print(f"{n} sites plus reference. Pairs pass {count}/{count}, uniform triples {uniform}, ordered {good}.")
    zero = bare(d, 0., range(5))
    _, b2, tests, target = calibrate(zero)
    close(b2, 0)
    close(tests, target)
    print("The zero-gap branch gives the additive law.")
    # Explicitly break a pair and check rejection.
    bad = base.copy()
    diff = np.array([0., 1., -1., 0., 0.])
    bad += np.outer(diff, diff)*.2
    try:
        calibrate(bad)
    except AssertionError:
        pass
    else:
        raise AssertionError("Unequal pair responses went undetected")
    print("Unequal pairs rejected.")


if __name__ == "__main__":
    main()
