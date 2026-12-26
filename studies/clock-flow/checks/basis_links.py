"""Distinguished labels, stationary pairs and changes of conserved populations."""
from itertools import combinations, permutations, product

from sympy import I, Matrix, Rational, diag, eye, kronecker_product, zeros
from linear_options import options


def reachable(n, A):
    R = [{j} for j in range(n)]
    for i, j in combinations(range(n), 2):
        if A[i, j] or A[j, i]:
            R[i].add(j)
            R[j].add(i)
    for k in range(n):
        for r in R:
            if k in r:
                r.update(R[k])
    return R


def check(n, A, e):
    R = reachable(n, A)
    ok = {(i, j) for j in range(n) for i in R[j] if e[i]==e[j]}
    # A single diagonal datum suffices. Entries of A are directed and non-real.
    space = options(n, [diag(*range(n)), A], [diag(*e)])
    assert len(space)==len(ok)
    assert {(i, j) for X in space for i, j in product(range(n), repeat=2)
            if X[i, j]} == ok
    for p in [[1]*n, list(range(1, n+1))]:
        maximum = sum(p[j] for j in range(n) if any(
            i != j and (i, j) in ok for i in range(n)))
        assert maximum == max(sum(p[j] for j, i in enumerate(f) if i != j)
                              for f in permutations(range(n))
                              if all((i, j) in ok for j, i in enumerate(f)))


def joint():
    # A 3-cycle on the equal-charge triple, and a second, complex example.
    e = diag(0, 0, 1, 0)
    p = [Rational(1, 5), Rational(1, 5), Rational(2, 5), Rational(1, 5)]
    M = diag(*p)
    cycle = eye(4)[:, [1, 3, 2, 0]]
    V = Matrix([[3, 4*I], [4*I, 3]])/5
    for U, target in [(eye(4), 0), (cycle, Rational(3, 5)),
                      (diag(V, I, 1), Rational(32, 125))]:
        assert U.H*U==eye(4) and U*M*U.H==M and U*e==e*U
        T = Matrix.hstack(*(kronecker_product(eye(4)[:, j], U[:, j]) for j in range(4)))
        assert T.H*T==eye(4)
        W = T*M*T.H
        Q = kronecker_product(eye(4), e)+kronecker_product(diag(4, 2, 9, 3), eye(4))
        assert Q*W==W*Q
        assert sum((W[i::4, i::4] for i in range(4)), zeros(4))==M
        assert sum((W[4*i:4*i+4, 4*i:4*i+4] for i in range(4)), zeros(4))==M
        assert 1-sum(W[5*j, 5*j] for j in range(4))==target


if __name__ == "__main__":
    for keep in product([False, True], repeat=3):
        A = zeros(3)
        for b, (i, j) in zip(keep, combinations(range(3), 2)):
            if b:
                A[i, j] = I+i+j
        for e in [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2)]:
            check(3, A, e)
    joint()
    print("All three-label graphs and charge partitions, two four-label stationary pairs and identity")
