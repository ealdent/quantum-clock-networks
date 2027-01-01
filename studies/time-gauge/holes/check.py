"""Exact checks with fractions, independent of the Lean files. A pair is a matrix X: the left part has the rows and the right part has the columns.

1. A pair does not change if the left part gets phases and the right part gets the opposite ones.
2. If the left part moves by U and the right part can undo it, then U does not connect states with different weights. With equal weights every U can be undone.
3. A question about the left part alone has the same answer at every moment.
4. The overlaps of K moments of a two-sided black hole obey the bound with Z(2b) / Z(b)^2.
"""
import random
from fractions import Fraction as Q

random.seed(3)


class C:
    """Complex numbers with rational parts."""

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, o):
        return C(self.a + o.a, self.b + o.b)

    def __mul__(self, o):
        return C(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def conj(self):
        return C(self.a, -self.b)

    def sq(self):
        return self.a ** 2 + self.b ** 2


def total(xs):
    s = C(0)
    for x in xs:
        s = s + x
    return s


def phase():
    m, n = random.randint(-9, 9), random.randint(1, 9)
    return C(Q(m * m - n * n, m * m + n * n), Q(2 * m * n, m * m + n * n))


def times(A, B):
    return [[total(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def dagger(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A[0]))]


def diagonal(x):
    return [[x[i] if i == j else C(0) for j in range(len(x))] for i in range(len(x))]


def turning(d, blocks):
    """A unitary matrix with rational entries that mixes only states in the same block."""
    U = diagonal([phase() for _ in range(d)])
    for _ in range(3 * d):
        b = random.choice([b for b in blocks if len(b) > 1])
        i, j = random.sample(b, 2)
        p = phase()
        G = diagonal([C(1)] * d)
        G[i][i], G[j][j], G[i][j], G[j][i] = C(p.a), C(p.a), C(-p.b), C(p.b)
        U = times(U, G)
    return U


root = [C(Q(1, 2)), C(Q(1, 2)), C(Q(1, 2)), C(Q(1, 6)), C(Q(1, 6))]  # square roots of the weights 1/4, 1/4, 1/4, 1/36, 1/36
X = diagonal(root)
f = [phase() for _ in root]
assert times(times(diagonal(f), X), diagonal([x.conj() for x in f])) == X
print("1: a pair does not change")

U = turning(5, [[0, 1, 2], [3, 4]])
assert times(times(U, X), dagger(U)) == X
R = turning(5, [[0, 1, 2, 3, 4]])
rho = times(X, dagger(X))
assert times(times(R, rho), dagger(R)) != rho  # so no movement of the right part can undo R
flat = diagonal([C(Q(1, 3))] * 5)
assert times(times(R, flat), dagger(R)) == flat
print("2: a time must respect the weights")

L = [[C(random.randint(-4, 4), random.randint(-4, 4)) for _ in range(5)] for _ in range(5)]


def left(Y):
    LY = times(L, Y)
    return total(Y[i][j].conj() * LY[i][j] for i in range(5) for j in range(5))


assert left(times(diagonal(f), X)) == left(X)
print("3: one side alone shows no time")

# exp(-b E) is a rational number x^E here, and the phases of the moments are rational powers.
x, levels = Q(2, 3), [0, 1, 1, 2, 3, 5, 5, 6]
Z1, Z2 = sum(x ** e for e in levels), sum(x ** (2 * e) for e in levels)
for K in (2, 4, 6):
    u = [phase() for _ in range(K)]

    def power(z, e):
        out = C(1)
        for _ in range(e):
            out = out * z
        return out

    both = [[total(C(x ** e / Z1) * power(u[i], e).conj() * power(u[j], e) for e in levels).sq() for j in range(K)] for i in range(K)]
    most = max(both[i][j] for i in range(K) for j in range(K) if i != j)
    assert K * Z2 / Z1 ** 2 <= 1 + (K - 1) * most
print("4: the number of moments of a black hole")
