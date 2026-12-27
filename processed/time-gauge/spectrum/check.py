#!/usr/bin/env python3
"""Exact checks for what the spectrum of a constraint decides. Integers and fractions only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product

# ------------------------------------------------------------------ four levels
# Some labelling of four energies by (clock level, system level) is a sum of a
# clock part and a system part exactly when outer and inner pairs have equal sums.
tested = splits = moving = 0
for e in combinations_with_replacement(range(8), 4):
    found = False
    two_dimensional = False
    for lab in permutations(e):
        e00, e01, e10, e11 = lab
        if e00 + e11 != e01 + e10:
            continue
        found = True
        # Clock energies 0 and e10 - e00, system energies e00 and e01. Two
        # different pairs with the same total, at different clock levels.
        if e10 != e00 and e01 == e10:
            two_dimensional = True
    assert found == (e[0] + e[3] == e[1] + e[2])
    assert two_dimensional == (e[1] == e[2] and e[0] + e[3] == 2 * e[1] and e[0] != e[1])
    tested += 1
    splits += found
    moving += two_dimensional

# ------------------------------------------------------------- rectangle rule
grids = additive = 0
for flat in product(range(3), repeat=6):
    e = [flat[0:3], flat[3:6]]
    rect = all(e[i][j] + e[k][l] == e[i][l] + e[k][j]
               for i, k, j, l in product(range(2), range(2), range(3), range(3)))
    a = [0, e[1][0] - e[0][0]]
    b = list(e[0])
    direct = all(e[i][j] == a[i] + b[j] for i in range(2) for j in range(3))
    exists = any(all(e[i][j] == a0 + (a1 if i else 0) + bb[j] for i in range(2) for j in range(3))
                 for a0 in (0,) for a1 in range(-2, 3) for bb in product(range(3), repeat=3))
    assert rect == direct == exists
    grids += 1
    additive += rect

# ------------------------------------------------------------- cancellation
def total(A, B):
    return Counter(a + b for a in A for b in B)


def multisets(values, sizes):
    for size in sizes:
        yield from combinations_with_replacement(values, size)


cancelled = 0
for A in multisets(range(4), (1, 2, 3)):
    seen = {}
    for B in multisets(range(4), (0, 1, 2, 3)):
        key = frozenset(total(A, B).items())
        # A nonempty clock spectrum and the total spectrum fix the system spectrum.
        assert key not in seen, (A, B, seen.get(key))
        seen[key] = B
        cancelled += 1

# The total spectrum alone does not: two different clocks for the same six levels.
assert total((0, 1), (0, 2, 4)) == total((0, 3), (0, 1, 2)) == Counter(range(6))

# ---------------------------------------------- one constraint, two descriptions
H = [[0, 0, 0, 0], [0, -1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 0]]
W = [[F(3, 5), 0, 0, F(4, 5)], [0, 1, 0, 0], [0, 0, 1, 0], [F(-4, 5), 0, 0, F(3, 5)]]


def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))]
            for i in range(len(a))]


Wt = [[W[j][i] for j in range(4)] for i in range(4)]
assert mm(Wt, W) == [[int(i == j) for j in range(4)] for i in range(4)]
assert mm(H, W) == mm(W, H)
move = [[F(3, 5)], [0], [0], [F(4, 5)]]
still = [[1], [0], [0], [0]]
assert mm(H, move) == [[0]] * 4 and mm(W, move) == still


def signal(v):
    """System observable X, given clock reading + and given clock reading -."""
    out = []
    for sign in (1, -1):
        c0 = F(v[0][0] + sign * v[2][0], 2)  # system amplitudes at this reading,
        c1 = F(v[1][0] + sign * v[3][0], 2)  # up to a common factor
        out.append(F(2 * c0 * c1, c0 * c0 + c1 * c1))
    return out


assert signal(move) == [F(24, 25), F(-24, 25)]
assert signal(still) == [0, 0]
# The change of description is not a product of a clock part and a system part:
# rearranged as a map from clock matrices to system matrices it has rank two.
rows = [[W[a * 2 + i][b * 2 + j] for i in range(2) for j in range(2)] for a in range(2) for b in range(2)]
minors = [rows[r][c] * rows[s][d] - rows[r][d] * rows[s][c]
          for r in range(4) for s in range(4) for c in range(4) for d in range(4)]
assert any(m != 0 for m in minors)

print(f"four levels: {tested} ordered quadruples, {splits} split without interaction, "
      f"{moving} of those have a two-dimensional physical space")
print(f"rectangle rule: {grids} labelled spectra, {additive} additive")
print(f"cancellation: {cancelled} (clock, system) pairs, no two systems give one total")
print("{0,...,5} = {0,1} + {0,2,4} = {0,3} + {0,1,2}")
print("one constraint, one stationary vector: signal 24/25, -24/25 in one description, 0, 0 in the other")
