"""Numerical ranks for the parity stability condition in STABLE-BITS.
Use a basis of quadratic vector fields B satisfying x.B(x)=0 identically.
The test is deterministic on the specified dates. Singular values are
diagnostics, independent of the analytic almost-everywhere proof.
"""
from itertools import combinations_with_replacement as combinations
import numpy as np
from scipy.linalg import svdvals
from feedback import date, g, W
from symmetry import F, actual, g as start


def constraints(xs):
    k = xs.shape[1]
    # A polynomial coefficient is indexed by (output index, unordered monomial).
    # Within each degree-three scalar monomial the sum must vanish, leaving
    # the differences of the unit vectors as a basis.
    columns = []
    for tri in combinations(range(k), 3):
        values = sorted(set(tri))
        first, last = values[0], list(tri[1:])
        for r in values[1:]:
            a = list(tri)
            a.remove(r)
            columns.append((r, a, first, last))
    assert len(columns) == k*(k+1)*(k-1)//3
    J = np.kron(np.eye(k//2), np.array([[0., -1.], [1., 0.]]))
    rows = []
    for x in xs:
        y = J@x
        b = np.zeros((k, len(columns)))
        for i, (s, a, t, d) in enumerate(columns):
            b[s, i], b[t, i] = x[a[0]]*x[a[1]], -x[d[0]]*x[d[1]]
        rows.append(b-np.outer(y, y@b)/(y@y))
    return rows


def check(model, times, low, force):
    eigenvectors, ground, settings = model
    x = np.stack([(eigenvectors.conj().T@(settings(t)@ground))[1:] for t in times])
    assert np.max(np.ptp(abs(x), axis=0)) < 1e-13
    ys = np.stack((x.real, x.imag), -1).reshape(len(times), -1)
    k = ys.shape[1]
    target = k*(k*k-4)//3
    rows = constraints(ys/np.linalg.norm(ys[0]))
    results = []
    for n in [low-1, low, low+1, len(times)]:
        m = np.vstack(rows[:n])
        s = svdvals(m)
        r = int(np.sum(s > 1e-9))
        assert r <= min(target, n*(k-2))
        results.append(r)
        print(k, "real excited coordinates,", n, "dates, rank", r, "of", target,
              "last / next", float(s[r-1]), float(s[r]) if len(s)>r else 0.)
    if force:
        assert results[1] == target
    return results


if __name__ == "__main__":
    rng = np.random.default_rng(291226)
    times = rng.uniform(-9000, 9000, size=90)
    check((W, g, lambda t: date(0, t, False)), times, 27, True)
    check((F, start, lambda t: actual(0, t)), times, 40, False)

