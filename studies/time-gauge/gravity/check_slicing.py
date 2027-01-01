"""Exact, finite algebra checks for Slicing.md. Standard library only."""

from fractions import Fraction as F
from itertools import product

D = range(3)


def matrix(entry):
    return tuple(tuple(entry(i, j) for j in D) for i in D)


def dot(x, y):
    return sum(a * b for a, b in zip(x, y))


def mv(A, x):
    return tuple(dot(row, x) for row in A)


def mm(A, B):
    return tuple(mv(tuple(zip(*B)), row) for row in A)


def tr(A):
    return sum(A[i][i] for i in D)


I = matrix(lambda i, j: F(i == j))
basis = [matrix(lambda i, j: F((i, j) in ((a, b), (b, a))))
         for a in D for b in range(a, 3)]


def check_symbol(k, T):
    # U = i Yhat removes all imaginary units. The input need not be projected.
    k = tuple(map(F, k))
    norm_sq = dot(k, k)
    t, b = tr(T), mv(T, k)
    if norm_sq:
        c = tuple(b[i] - t * k[i] / 3 for i in D)
        U = tuple((c[i] - dot(k, c) * k[i] / (4 * norm_sq)) / norm_sq for i in D)
        # Independent reconstruction from trace and longitudinal column (§11).
        d = (t - dot(k, b) / norm_sq) / 2
        P = matrix(lambda i, j:
                   (b[i] * k[j] + b[j] * k[i]) / norm_sq
                   - dot(k, b) * k[i] * k[j] / norm_sq**2
                   + d * (I[i][j] - k[i] * k[j] / norm_sq))
    else:
        U = (F(0),) * 3
        P = matrix(lambda i, j: t * I[i][j] / 3)
    lapse = (t - 2 * dot(k, U)) / 6
    S = matrix(lambda i, j: 2 * lapse * I[i][j] + k[i] * U[j] + k[j] * U[i])
    assert S == P and tr(S) == t and mv(S, k) == b
    assert norm_sq * dot(U, U) <= sum(dot(row, row) for row in T)


def check_scalar(ell):
    # Non-diagonal Q with known inverse and non-unit volume density.
    Q = ((F(1), F(1, 4), 0), (F(1, 4), F(17, 16), 0), (0, 0, F(9, 4)))
    V = ((F(17, 16), F(-1, 4), 0), (F(-1, 4), F(1), 0), (0, 0, F(4, 9)))
    w = F(3, 2)
    assert mm(Q, V) == I
    A = mm(V, ell)
    K = matrix(lambda i, j: I[i][j] + A[i][j])
    AV = mm(A, V)
    p = matrix(lambda i, j: w * (AV[i][j] - tr(A) * V[i][j]))
    B = mm(Q, p)
    assert tr(B) == -2 * w * tr(A)
    assert tr(K)**2 - tr(mm(K, K)) - 6 == (
        -2 * tr(B) / w + (tr(B)**2 / 2 - tr(mm(B, B))) / w**2)


def check_profile(f, mean_square):
    # Pointwise identities in §10. The mean enters only as a single parameter.
    x, y, z = 1 + f*f/2, 1 + f, 1 - f
    assert y + z == 2 and 2 * (x*y + y*z + z*x) == 6
    lapse = 3 / (3 + mean_square/2)
    shift_derivative = lapse * (mean_square - f*f) / 2
    first = 2 * lapse * x + 2 * shift_derivative
    assert first == 2 * lapse * (1 + mean_square/2)
    assert first + 2 * lapse * (y + z) == 6
    assert (first == 2) == (mean_square == 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so the assertions are active")
    for wavevector in product(range(-2, 3), repeat=3):
        for tensor in basis:
            check_symbol(wavevector, tensor)
    # A quadratic identity can be checked by basis directions and their sums.
    for left in basis:
        for right in basis:
            check_scalar(matrix(lambda i, j: left[i][j] + right[i][j]))
    for value, mean in product(range(-5, 6), range(6)):
        check_profile(F(value, 17), F(mean, 23))
    print("Passed 750 Fourier cases, 36 scalar identities and 66 profile cases.")
