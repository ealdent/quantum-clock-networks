"""Exact finite checks for Galerkin.md. No external packages or file I/O."""

from fractions import Fraction as R
from itertools import product

I = range(3)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def mat(f):
    return tuple(tuple(R(f(i, j)) for j in I) for i in I)


def pair(A, B):
    return sum(dot(a, b) for a, b in zip(A, B))


def mul(A, B):
    return mat(lambda i, j: sum(A[i][k] * B[k][j] for k in I))


def inv(A):
    # The test matrix is positive definite, so all leading pivots exist.
    aug = [[*map(R, row), *(R(i == j) for j in I)] for i, row in enumerate(A)]
    for j in I:
        aug[j] = [x / aug[j][j] for x in aug[j]]
        for i in I:
            if i != j:
                aug[i] = [x - aug[i][j] * y for x, y in zip(aug[i], aug[j])]
    return mat(lambda i, j: aug[i][j+3])


def symbol(k, A):
    # General off-diagonal metric. Suppress w and a^2 in (21).
    q = ((3, 1, -1), (1, 4, 1), (-1, 1, 5))
    K = ((6, 1, -2), (1, 7, 2), (-2, 2, 11))
    g = inv(q)
    v = tuple(dot(row, k) for row in g)
    lam = dot(k, v)
    P = mat(lambda i, j: R(i == j) - R(k[i] * k[j], dot(k, k)))
    E = mat(lambda i, j: g[i][j] - v[i] * v[j] / lam)
    assert all(dot(row, k) == 0 for row in E)
    assert mul(mul(E, q), P) == P

    def tt(B):
        C = mul(mul(P, B), P)
        return mat(lambda i, j: C[i][j] - P[i][j] * pair(P, C) / 2)

    u = tt(A)
    rhs = lam * pair(g, u) - dot(v, tuple(dot(row, v) for row in u))
    # Compute trace-adjusted Hessian by raising the two indices directly.
    hess = mat(lambda i, j: -k[i] * k[j])
    raised = mul(mul(g, hess), g)
    B = mat(lambda i, j: raised[i][j] - g[i][j] * pair(g, hess))
    f = rhs / (2 * pair(K, B))
    shifted = tt(mat(lambda i, j: f * B[i][j]))
    E0 = tt(E)
    assert shifted == mat(lambda i, j: lam * E0[i][j] * pair(E0, u) / (2 * pair(K, E)))
    # DeWitt lowering gives exactly the raw Hessian, including the mixed term.
    qBq = mul(mul(q, B), q)
    assert mat(lambda i, j: qBq[i][j] - pair(q, B) * q[i][j] / 2) == hess
    assert pair(B, hess) == 0


def axial(e, root, H, a, n, X, V):
    # Work with amplitudes multiplying diag(0,1,-1) cos(n x).
    d = 1 - e*e
    assert root**2 == d
    w = a**3 * root
    q2, q3 = a*a*(1+e), a*a*(1-e)
    dr = n*n*X*(1/q2 - 1/q3)
    # Solve trace + transverse momentum test instead of using the formula for S.
    B3 = (w*dr/(2*H) - 2*q2*V/(a*a)) / (q2+q3)
    B2 = B3 + 2*V/(a*a)
    t2, t3 = q2*B2, q3*B3
    averaged_kinetic = (t2*t2 + t3*t3 - (t2+t3)**2/2) / w
    S = a*e**2*n*n/(2*H*root**3)
    M = 2*root**3/a**3
    V0 = a*n*n/(2*root)
    assert averaged_kinetic == M*(V-S*X)**2
    assert M*S**2 == e**4*n**4/(2*H**2*a*root**3)
    assert M*(V0+H*S) == n*n/(a*a)


def transport(m, y, k):
    # Frequencies of M, Y, and the first f. Integrate f Y (M f'')' in 1D.
    # Both sides have three derivatives, hence a common i^3. Symmetrize f,f.
    l = -m-y-k
    lhs = (m+k)*k*k + (m+l)*l*l
    rhs = (3*y+m)*k*l + (m+y)*y*(k+l)
    assert lhs == rhs


def edge(n):
    # The Frobenius factor 2 cancels the 2 in theta = 2H.
    # Average cos^2(2x) cos(nx) cos((n+4)x) by exact convolution.
    total = sum(sum(a*b for a, b in zip(signs, (2, 2, n, n+4))) == 0
                for signs in product((-1, 1), repeat=4))
    assert R(total, 16) == R(1, 8)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are active.")
    basis = [mat(lambda i, j: (i, j) in ((s, t), (t, s))) for s in I for t in range(s, 3)]
    waves = [k for k in product(range(-1, 2), repeat=3) if any(k)]
    for k, A in product(waves, basis):
        symbol(k, A)
    triples = [(R(0), R(1)), (R(3, 5), R(4, 5)), (R(-5, 13), R(12, 13))]
    for (e, root), H, n, (x, v) in product(triples, (R(2, 3), R(-5, 7)), (1, 3, 127),
                                              ((1, 0), (0, 1), (1, 1), (-2, 3))):
        axial(e, root, H, R(7, 5), n, R(x), R(v))
    for k, l in product(waves, repeat=2):
        # Flat weighted Bochner identity (15) on each Fourier triple N,f,f.
        p = tuple(-x-y for x, y in zip(k, l))
        assert dot(k, l)**2 - dot(k, k)*dot(l, l) == dot(p, p)*dot(k, l) - dot(p, k)*dot(p, l)
    for args in product(range(-5, 6), repeat=3):
        transport(*args)
    for n in range(1, 102, 2):
        edge(n)
    print("Passed 156 symbol, 72 axial, 676 Bochner, 1331 transport and 51 edge cases.")
