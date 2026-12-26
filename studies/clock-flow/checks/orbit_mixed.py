"""Exact determinants, forecast algebras and the support of a reference."""
from sympy import I, Matrix, diag, eye, kronecker_product, symbols, zeros
from linear_options import commutant, edge, options


def span(basis, v, n):
    return sum((B*c for B, c in zip(basis, v)), zeros(n))


def solutions(T, inputs, outputs):
    n = T[0].rows
    assert all(p.H==p for p in inputs+outputs) and len(inputs)==len(outputs)
    rows = Matrix.hstack(*(Matrix([x for A, B in zip(inputs, outputs)
                                   for x in U*A-B*U]) for U in T))
    return [span(T, v, n) for v in rows.nullspace()]


def determinant(T, n):
    return span(T, symbols(f"c0:{len(T)}"), n).det().expand()


def forecasts(T, inputs):
    R = solutions(T, inputs, inputs)
    return commutant(T[0].rows, R)


def uncovered(T, M):
    return len(Matrix.hstack(*(Matrix(list(X*M)) for X in T)).nullspace())


def examples():
    # Full qubit control. A single probe can change. Its output alone cannot
    # specify the phase of that change.
    X, Z = edge(2, 0, 1), diag(1, -1)
    A, B = (3*eye(2)+Z)/6, (3*eye(2)+X)/6
    D = [X, Z, A]
    T = options(2, D, [])
    assert uncovered(T, A)==0 and uncovered(T, diag(1, 0))==2
    for inputs, freedom in [([A], 2), ([A, eye(2)-A], 2), ([A, B], 1)]:
        maps = solutions(T, inputs, [X*M*X for M in inputs])
        assert len(maps)==freedom and determinant(maps, 2)!=0
        assert len(forecasts(T, inputs))==4//freedom
    # A nonzero intertwiner can fail the determinant test.
    n = 3
    H = diag(0, 1, 2)
    T = options(n, [H, edge(n, 0, 1)+edge(n, 1, 2)], [H])
    maps = solutions(T, [diag(2, 3, 1)/6], [diag(3, 2, 1)/6])
    assert len(maps)==1 and determinant(maps, n)==0
    # Removing the input from D can allow a single nonsymmetric probe to
    # determine an operation. The common commutant consists of scalars.
    diagT = options(2, [Z], [Z])
    assert len(solutions(diagT, [B], [Z*B*Z]))==1
    assert len(forecasts(diagT, [B]))==4
    # Restrict attention to a second qubit. One pure joint state can
    # determine its action when we are given the initial entanglement.
    D = [kronecker_product(eye(2), M) for M in [X, Z]]
    T = options(4, D, [])
    M = Matrix([1, 0, 0, I])
    assert uncovered(T, M)==0 and uncovered(T, Matrix([1, 0, 0, 0]))==2
    assert len(forecasts(T, [M*M.H/2]))==16


if __name__ == "__main__":
    examples()
    print("Exact determinant, conditional forecasts, phase freedom and full and partial support")
