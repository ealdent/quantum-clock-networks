"""Exact finite-list comparisons, including noncommuting charges and a partial map."""
from itertools import count

from sympy import I, Matrix, diag, eye, kronecker_product as kron, zeros
from linear_options import commutant, edge, options


def compare(T, M, N):
    n = M.rows
    fixed = commutant(n, T)
    if any(M.H*A*M != N.H*A*N for A in fixed):
        return None
    X = Matrix.hstack(*(A*M for A in fixed))
    Y = Matrix.hstack(*(A*N for A in fixed))
    assert X.H*X==Y.H*Y
    # Use only an independent subset in this check.
    cols = list(X.rref()[1])
    B = X[:, cols]
    C = Y[:, cols]
    V = C*(B.H*B).inv()*B.H
    assert V*X==Y and V.H*Y==X and V*V.H*V==V
    assert all(V*A==A*V for A in fixed)
    E = eye(n)-V.H*V
    F = eye(n)-V*V.H
    for j in count():
        z = (1+I*j)/(1-I*j)
        if (z*eye(n)-V.H).det():
            break
    U = (V+F*(z*eye(n)-V.H).inv()*E).applyfunc(lambda a: a.expand(complex=True))
    assert U.H*U==eye(n) and U*M==N
    assert all(U*A==A*U for A in fixed)
    exchange = all(M.H*A*N==N.H*A*M for A in fixed)
    if exchange:
        Z = X-Y
        L = Z[:, list(Z.rref()[1])]
        J = eye(n)-2*L*(L.H*L).inv()*L.H
        assert J*M==N and J*N==M and J*J==eye(n) and J.H==J
        assert all(J*A==A*J for A in fixed)
    return U, exchange, B.rank()


def lists():
    n = 3
    D = [diag(0, 1, 2), edge(n, 0, 1)+edge(n, 1, 2)]
    T = options(n, D, [])
    a, b, c = eye(n).columnspace()
    assert compare(T, a, b)[1:] == (True, 1)
    assert compare(T, a, c)[1:] == (True, 1)
    # Two targets can be reached separately but fail as a common prescription.
    assert compare(T, Matrix.hstack(a, a), Matrix.hstack(b, c)) is None
    # Two orthogonal lists can require a cycle rather than an exchange.
    p, q = Matrix.hstack(a, b), Matrix.hstack(b, c)
    assert compare(T, p, q)[1:] == (False, 2)
    assert compare(T, p, Matrix.hstack(b, a))[1:] == (True, 2)
    assert compare(T, a, I*a)[1:] == (False, 1)
    assert compare(T, p, p)[1:] == (True, 2)
    assert compare(T, 5*a, 3*b+4*I*c)[1:] == (True, 1)
    assert compare(options(n, D, [diag(0, 0, 1)]), p, q) is None


def charges():
    X, Z, J = edge(2, 0, 1), diag(1, -1), eye(2)
    H = [kron(X, J), kron(Z, J)]
    D = H+[kron(J, X), kron(J, Z)]
    T = options(4, D, H)
    assert len(T)==4
    a, b, c, d = eye(4).columnspace()
    U, flip, span = compare(T, a+d, b+c)
    assert U==kron(J, X) and flip and span==4
    # Conserving the two listed means would allow a transition forbidden by XZ.
    p, q = a+I*c, a-I*c
    assert all(p.H*A*p==q.H*A*q for A in H)
    assert p.H*H[0]*H[1]*p != q.H*H[0]*H[1]*q
    assert compare(T, p, q) is None
    assert compare(T, a, b)[1:] == (True, 2)


if __name__ == "__main__":
    lists()
    charges()
    print("Orbit, completion, exchange and noncommuting charges on three and four levels")
