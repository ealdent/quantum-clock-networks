"""An exact, independent replay of the independence certificate.

Use polynomial arithmetic modulo each prime and the selected factor.
The formal proof also lifts the argument to characteristic zero, where
integer coefficients cannot hide by vanishing modulo a prime.
"""
from math import lcm
from itertools import permutations

from check_clock_spectrum import F


STEPS = [(0, 7, 4), (3, 11, 6), (5, 11, 2), (1, 19, 10), (2, 19, 2), (4, 7, 1)]


def multiply(a, b, f, p):
    """Ascending coefficients, in the quotient by the monic polynomial f."""
    d = len(f)-1
    assert len(a) == len(b) == d and f[-1] == 1
    c = [0]*(2*d-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    for k in range(d-2, -1, -1):
        for j in range(d):
            c[k+j] -= c[k+d]*f[j]
    return tuple(t % p for t in c[:d])


def determinant(A):
    """Integer Leibniz formula for the small coefficient matrices."""
    total = 0
    for perm in permutations(range(len(A))):
        term = 1
        for i, j in enumerate(perm):
            term *= A[i][j]*(-1)**sum(k > j for k in perm[:i])
        total += term
    return total


def orbit(i, p):
    f = F[5+i][::-1]
    d = len(f)-1
    unit = [tuple(int(a == b) for b in range(d)) for a in range(d)]
    derivative = [(k+1)*f[k+1] for k in range(d)]
    # Multiplication by the derivative is invertible exactly when f is squarefree.
    assert determinant([multiply(derivative, a, f, p) for a in unit]) % p
    chain = [unit[1]]
    for _ in range(lcm(*range(1, d+1))):
        x = unit[0]
        for _ in range(p):
            x = multiply(x, chain[-1], f, p)
        if x == chain[0]:
            return chain
        assert x not in chain
        chain.append(x)
    raise AssertionError("prime power orbit did not close")


def rows(chain, p, k):
    d, r = len(chain[0]), len(chain)
    A = [[1]+[0]*(d-1)]
    for t in range(d-1):
        a, b = chain[(t+k) % r], chain[t % r]
        A.append([(x-y) % p for x, y in zip(a, b)])
    return A


def replay():
    def good(i, p, k, later):
        return (all(k % len(orbit(j, p)) == 0 for j in later)
                and determinant(rows(orbit(i, p), p, k)) % p != 0)

    # Certify the timing of every elimination. Dropping an iteration or
    # fixing the target too must fail a test.
    later = set(range(6))
    for target, p, k in STEPS:
        later.remove(target)
        chain = orbit(target, p)
        periods = [len(orbit(j, p)) for j in sorted(later)]
        assert k == lcm(*periods)
        assert good(target, p, k, later)
        assert not good(target, p, lcm(k, len(chain)), later)
        if k > 1:
            assert not good(target, p, k-1, later)
        print(f"f{target}  prime {p:2d}  steps {k:2d}  target period {len(chain)}"
              f"  later periods {periods}")
        A = rows(chain, p, k)
        for row in A:
            print("    " + " ".join(f"{x:2d}" for x in row))
        print(f"    determinant mod {p} = {determinant(A) % p}")
    assert not later
    degrees = [len(f)-1 for f in F[5:]]
    traces = [-f[1] for f in F[5:]]
    rank = sum(d-1 for d in degrees)+1
    assert traces[0] and rank == 18
    print(f"degrees {degrees}   traces {traces}   independent gaps {rank}")


if __name__ == "__main__":
    replay()
