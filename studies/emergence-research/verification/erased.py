"""Traceable exact certificates and independent numerical checks for ERASED and CYCLES.

The six-level and four-level matrices and the Taylor coefficients use rational
arithmetic or Q(sqrt(2)). No symbolic packages, phase fitting or sampling.
"""
from dataclasses import dataclass
from fractions import Fraction as F
from itertools import product
from math import sqrt

import numpy as np
from numpy.linalg import norm


def mat(rows):
    return np.array(rows, dtype=object)


def eye(n):
    return mat(np.eye(n, dtype=int))


def full(n):
    return mat(np.ones((n, n), dtype=int))


@dataclass(frozen=True)
class Quad:
    """a + sqrt(2) b. Both coefficients may be matrices."""
    a: object
    b: object

    def __add__(self, other):
        return Quad(self.a+other.a, self.b+other.b)

    def __neg__(self):
        return Quad(-self.a, -self.b)

    def __sub__(self, other):
        return self + (-other)

    def __matmul__(self, other):
        return Quad(self.a@other.a+2*self.b@other.b, self.a@other.b+self.b@other.a)

    def times(self, r):
        return Quad(self.a*r, self.b*r)

    def eq(self, other):
        return np.array_equal(self.a, other.a) and np.array_equal(self.b, other.b)

    def embed(self):
        return Quad(np.pad(self.a, ((1, 0), (1, 0))), np.pad(self.b, ((1, 0), (1, 0))))


def rational(m):
    return Quad(m, m*0)


def six():
    # Excited-space matrices. J exchanges the first pair and last pair.
    d = mat([[0, 0, 1, -1, 0], [0, 0, -1, 0, 1], [1, -1, 0, 1, -1],
             [-1, 0, 1, 0, 0], [0, 1, -1, 0, 0]])
    j = eye(5)[[1, 0, 2, 4, 3]]
    a = eye(5)-F(1, 5)*full(5)
    b = (d@d-a)*F(1, 4)
    f = a-b
    assert np.array_equal(j@d, -d@j)
    assert np.array_equal(b@b, b) and np.array_equal(f@f, f)
    assert np.array_equal(b@f, 0*b)
    assert np.array_equal(j@b, b@j) and np.array_equal(j@f, f@j)
    q, h = rational(full(6)*F(1, 6)), rational(mat(np.diag(range(6))))
    data, moments = [], []
    for s in [1, -1]:
        r = Quad(a*F(1, 2)+(2*j@b+s*d)*F(1, 6), j@f*F(1, 3))
        p = q+r.embed()
        data.append(p)
        assert (p@p).eq(p)
        assert np.array_equal(p.a, p.a.T) and np.array_equal(p.b, p.b.T)
        assert np.array_equal(p.a[:, 0], q.a[:, 0]) and np.all(p.b[:, 0] == 0)
        assert (p.a.trace(), p.b.trace()) == (3, 0)
        assert list(p.a.diagonal()) == [F(1, 6), F(1, 2), F(1, 2), F(5, 6), F(1, 2), F(1, 2)]
        assert np.all(p.b.diagonal() == 0)
        m = p@h@p
        power = q
        values = []
        for _ in range(5):
            values.append(Quad(power.a.trace(), power.b.trace()))
            power = power@m
        moments.append(values)
    change = data[0]-data[1]
    assert change.eq(rational(d*F(1, 3)).embed())
    for u in range(1, 6):
        for i in range(1, u):
            assert change.a[u, i]+change.a[u, u-i] == 0
    delta = [x-y for x, y in zip(*moments)]
    assert all(x.eq(rational(0)) for x in delta[:3])
    assert delta[3].eq(rational(F(-2, 27))) and delta[4].eq(rational(F(-22, 27)))
    assert moments[0][1].eq(rational(F(5, 2)))
    coef = (delta[4]-delta[3].times(10)).times(F(-1, 12))
    assert coef.eq(rational(F(1, 162)))
    print("exact six-level difference in m3, m4, signal t^4", delta[3].a, delta[4].a, coef.a)
    return data


def four():
    h = mat(np.diag([0, 1, 3, 4]))
    q = full(4)*F(1, 4)
    for w, variance in [([0, 1, -3, 2], 0), ([0, 1, -1, 0], F(1, 2))]:
        x = mat(w)
        p = q+np.outer(x, x)*F(1, x@x)
        assert np.array_equal(p@p, p) and np.array_equal(p[:, 0], q[:, 0])
        a = p@h@p
        assert (q@a).trace() == 2 and (q@a@a).trace()-4 == variance
        if variance:
            assert (h@np.outer(x, x)).trace() == 2*(x@x)
    print("exact four-level speeds squared 0, 1/2")


def physical(projections, weights, n):
    """Compute expected parity from the two actual outcome maps. Input |0>."""
    x = np.eye(len(projections[0]), dtype=complex)
    history = [1.]
    for _ in range(n):
        other = np.eye(len(x))-projections
        x = np.tensordot(weights, projections@x@projections - other@x@other, axes=1)
        history.append(x[0, 0].real)
    return history


def raw_moments(projections):
    """All mixtures on the integer simplex through four. Integer powers
    of the sum of yes effects follow by shifting the random sign by one.
    Recover the symmetric multilinear forms by inclusion-exclusion.
    """
    from math import factorial, comb
    from itertools import combinations_with_replacement, combinations, permutations
    from functools import lru_cache
    d = len(projections)

    @lru_cache(None)
    def measure(word):
        j = np.bincount(word, minlength=d)
        p = j/len(word)
        law = physical(projections, p, 4)
        return [sum(comb(n, k)*law[k] for k in range(n+1))*(len(word)/2)**n
                for n in range(5)]

    table = {}
    for n in range(1, 5):
        s = np.empty((d,)*n)
        for w in combinations_with_replacement(range(d), n):
            value = sum((-1)**(n-r)*measure(sub)[n] for r in range(1, n+1)
                        for sub in combinations(w, r))/factorial(n)
            for u in set(permutations(w)):
                s[u] = value
        table[n] = s
    return table, measure.cache_info().currsize


def infer(t, times, levels):
    """Only t (from parity) and the chosen frequency/date calibration enter.
    Recover the matrix in the basis of the visible energy projections.
    """
    from math import factorial
    k = len(levels)
    freq = np.r_[0, levels[1:], -levels[1:]]
    lines = np.exp(-1j*np.outer(times, freq))
    left = np.linalg.pinv(lines)
    assert norm(left@lines-np.eye(len(freq))) < 1e-10
    names = {f: r for f, r in zip(freq, left)}

    def read(*indices):
        u = t[len(indices)]
        for j in indices:
            u = np.tensordot(names[j], u, axes=1)
        return u*factorial(len(indices))

    p = read(0).real
    m = np.array([p*p]+[read(-a, a).real for a in levels[1:]])
    diag = np.array([p]+[read(-a, 0, a).real/m[i]-2*p
                        for i, a in enumerate(levels) if i > 0])
    r = np.outer(np.sqrt(m), np.sqrt(m))
    w = np.diag(m*diag).astype(complex)
    w[:, 0] = w[0, :] = p*m
    edges = [(u, a) for u in range(1, k) for a in range(1, u)]
    # The test below uses consecutive integer levels.
    assert list(levels) == list(range(k))
    unit = dict(zip(edges, np.eye(len(edges))))
    rows, rhs = [], []
    fourth = []
    for u, a in edges:
        b = u-a
        if b < a:
            continue
        z = read(-u, a, b)
        v = read(-u, a, b, 0)-2*p*z
        rows.append(unit[u, a]+unit[u, b])
        rhs.append(z)
        fourth.append(((diag[u]+diag[a])*unit[u, a]+(diag[u]+diag[b])*unit[u, b], v))
    # w 1 = m. Entries above the diagonal enter conjugated. Split the
    # column equations by subtracting the already known lower-row sum.
    for a in range(1, k-1):
        lower = sum(read(-a, j, a-j) for j in range(1, a))/2
        rows.append(sum(unit[u, a] for u in range(a+1, k)))
        rhs.append((m[a]-w[a, 0]-w[a, a]-lower).conjugate())
    cubic_rank = np.linalg.matrix_rank(rows, tol=1e-9)
    for row, y in fourth:
        rows.append(row)
        rhs.append(y)
    out, _, rank, _ = np.linalg.lstsq(rows, rhs, rcond=1e-9)
    for (u, j), value in zip(edges, out):
        w[u, j] = value
        w[j, u] = value.conjugate()
    return w/r, cubic_rank, rank


def reconstruct(data):
    levels = np.arange(6)
    times = np.arange(11)*2*np.pi/11
    z = np.exp(-1j*np.outer(times, levels))
    raw = []
    for p in data:
        P = np.array(p.a, float)+sqrt(2)*np.array(p.b, float)
        # Convention e_j = projection_j P g / norm(...). Already positive here.
        plist = z[:, :, None]*P*z[:, None, :].conj()
        table, count = raw_moments(plist)
        raw.append(table)
        reconstructed, r3, r4 = infer(table, times, levels)
        err = norm(P-reconstructed)
        print("parity reconstruction", count, "weight lists, cubic and quartic ranks",
              r3, r4, "of 10, matrix error", err)
        assert (r3, r4) == (9, 10) and err < 1e-9
    diff = [np.max(abs(raw[0][j]-raw[1][j])) for j in range(1, 5)]
    print("symmetric tensor differences", [float(x) for x in diff])
    assert max(diff[:3]) < 1e-13 and diff[3] > 1.e-4


if __name__ == "__main__":
    four()
    reconstruct(six())

