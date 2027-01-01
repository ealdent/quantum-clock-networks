"""Exact linear tests for symmetry-selected reversible changes."""
from itertools import product

from sympy import I, Matrix, Rational, diag, eye, zeros


def commutant(n, family):
    basis = []
    for a, b in product(range(n), repeat=2):
        X = zeros(n)
        X[a, b] = 1
        basis.append(Matrix([v for D in family for v in X*D-D*X]))
    if not family:
        return [x.reshape(n, n) for x in eye(n*n).columnspace()]
    return [x.reshape(n, n) for x in Matrix.hstack(*basis).nullspace()]


def close_under_adjoint(family):
    return list(family)+[X.H for X in family if X != X.H]


def options(n, D, H):
    symmetry = commutant(n, close_under_adjoint(D))
    return commutant(n, symmetry+close_under_adjoint(H))


def edge(n, a, b):
    X = zeros(n)
    X[a, b] = X[b, a] = 1
    return X


def status(D, H, rho, i, j):
    space = options(rho.rows, D, H)
    return (len(space), any(X*rho != rho*X for X in space),
            any(X[j, i] != 0 for X in space))


def example():
    H = diag(0, 0, 1)
    rho = diag(3, 2, 1)/6
    A, B = edge(3, 0, 2), edge(3, 1, 2)
    assert H*rho == rho*H
    for terms in [[], [A], [B]]:
        assert status([rho, H]+terms, [H], rho, 0, 1)==(3, False, False)
    assert status([rho, H, A], [], rho, 0, 2)==(5, True, True)
    assert status([rho, H, A, B], [H], rho, 0, 1)==(5, True, True)
    assert status([rho, H, A, B], [H], rho, 0, 2)==(5, True, False)
    assert status([rho, H, A, B], [H, rho], rho, 0, 1)==(3, False, False)
    V = A*B+B*A+H
    assert V.H*V==eye(3) and V*H==H*V
    assert V*rho*V.H==diag(2, 3, 1)/6
    assert all(V*S==S*V for S in commutant(3, [rho, H, A, B]))
    # With no distinguished state, a directed matrix needs its adjoint.
    N = Matrix([[0, 1], [0, 0]])
    assert len(options(2, [N], []))==4
    assert len(options(2, [], []))==1
    assert len(options(2, [N], [N]))==1
    assert len(options(2, [N+N.H], []))==2


def degenerate_example():
    # The two copies must move together. The basis of a single copy is
    # unavailable as a distinguished physical copy.
    H = zeros(4)
    rho = diag(3, 1, 3, 1)/8
    X = edge(4, 0, 1)+edge(4, 2, 3)
    D = [H, rho, X]
    ops = options(4, D, [H])
    assert len(ops)==4
    assert all(A[:2, :2]==A[2:, 2:] and A[:2, 2:]==A[2:, :2]==zeros(2)
               for A in ops)
    assert status(D, [H], rho, 0, 1)==(4, True, True)
    assert status(D, [H], rho, 0, 3)==(4, True, False)
    # A charge distinguishing levels only in copy two affects both
    # copies unless it also enters the data that distinguish the copies.
    J = diag(0, 0, 0, 1)
    assert status(D+[J], [J], rho, 0, 1)==(6, True, True)
    assert status(D, [J], rho, 0, 1)==(2, False, False)
    # A phase-sensitive entry is also included in the test.
    Y = Matrix([[0, -I], [I, 0]])
    assert status([Y], [], diag(Rational(2, 3), Rational(1, 3)), 0, 1)==(2, True, True)


if __name__ == "__main__":
    example()
    degenerate_example()
    print("Exact commutants, three levels, duplicate sectors and complex phases")
