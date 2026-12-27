"""Exact minor identities and finite cycle-cover checks. Requires SymPy."""
from itertools import combinations

from sympy import Matrix, expand, symbols


def minors():
    u, v = symbols("u v")
    X, Y = symbols("X Y", nonzero=True)  # regular case
    mat = Matrix([[u, 1, 1, 1], [1, X, 1, X], [1, 1, Y, Y], [1, X, Y, v*X*Y]])
    # Matrix.minor deletes a row and column, both indexed from zero.
    assert expand(mat.minor(3, 0) + (X-1)*(Y-1)) == 0
    for fixed, other in ((X, Y), (Y, X)):
        cut = mat.subs(fixed, 1)
        # If other != 1, the coefficients of u-1 and v-1 are nonzero.
        assert expand(cut.minor(3, 3) - (other-1)*(u-1)) == 0
        assert expand(cut.minor(0, 0) - other*(other-1)*(v-1)) == 0
        assert cut.subs({u: 1, v: 1}).rank() == 2
    both = mat.subs({X: 1, Y: 1})
    assert expand(both.minor(1, 1) - (u-1)*(v-1)) == 0
    assert all(both.subs(z, 1).rank() <= 2 for z in (u, v))
    print("Verified exact conditions for rank at most two with nonzero X and Y")


def covers():
    for n in range(4, 14):
        edges = [(a, (a+1) % n) for a in range(n)]
        for size in range(n+1):
            best = [c for c in combinations(range(n), size)
                    if all(a in c or b in c for a, b in edges)]
            if best:
                break
        assert size == (n+1)//2 and len(best) == (n if n % 2 else 2)
        for c in best:
            if n % 2 == 0:
                assert all((a in c) != (b in c) for a, b in edges)
            else:
                internal = [(a, b) for a, b in edges if a in c and b in c]
                assert len(internal) == 1
                a, b = internal[0]
                left, right = (a-1) % n, (b+1) % n
                assert left != right and left not in c and right not in c
        print(f"N={n:2} minimum size={size} covers={len(best)}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are disabled. Run without -O.")
    minors()
    covers()
