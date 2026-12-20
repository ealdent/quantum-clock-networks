"""Recover the sharp signal powers for the seven geometric calibration lists.

The search is rational throughout. Both simplex outcomes are checked by
integer substitution and the decisive tables are compared to the Lean files.
The Lean proofs only need the tables. They do not depend on this solver.
"""
from ast import literal_eval
from fractions import Fraction as Q
from math import gcd, lcm
from pathlib import Path


def integers(vector):
    """Clear denominators and remove a common positive factor."""
    scale = lcm(*(x.denominator for x in vector))
    row = [int(scale*x) for x in vector]
    factor = gcd(*row) or 1
    return [x//factor for x in row]


def solve(matrix):
    """Return a separator c with Ac > 0, or nonzero w >= 0 with w^T A = 0.

    Phase I minimizes the sum of artificial identity columns for
    A^T w = 0, sum w = 1. Bland's rule breaks ties in degenerate pivots.
    At positive minimum the dual variables on the moment rows, negated,
    strictly separate the rows of A. Read them from the reduced costs.
    """
    size = len(matrix)
    width = len(matrix[0])
    assert all(len(row) == width for row in matrix)
    rows = list(zip(*matrix)) + [(1,)*size]
    count = width+1
    basis = list(range(size, size+count))
    tableau = []
    for i, row in enumerate(rows):
        artificial = [int(i == j) for j in range(count)]
        tableau.append(list(map(Q, [*row, *artificial, int(i == width)])))
    costs = [-sum(col) for col in zip(*tableau)]
    for j in basis:
        costs[j] += 1
    while True:
        j = next((j for j, cost in enumerate(costs[:-1]) if cost < 0), None)
        if j is None:
            break
        _, _, i = min((row[-1]/row[j], base, i)
                      for i, (base, row) in enumerate(zip(basis, tableau)) if row[j] > 0)
        pivot = tableau[i][j]
        pivot_row = [x/pivot for x in tableau[i]]
        tableau[i] = pivot_row
        basis[i] = j
        for k, row in enumerate(tableau):
            if k != i and row[j]:
                tableau[k] = [x-row[j]*y for x, y in zip(row, pivot_row)]
        costs = [x-costs[j]*y for x, y in zip(costs, pivot_row)]
    if costs[-1] < 0:
        c = integers([x-1 for x in costs[size:-2]])
        assert len(c) == width
        assert all(sum(x*y for x, y in zip(c, row)) > 0 for row in matrix)
        return True, c
    w = [0]*size
    for j, row in zip(basis, tableau):
        if j < size:
            w[j] = row[-1]
    w = integers(w)
    assert min(w) >= 0 and max(w) > 0
    assert all(sum(x*y for x, y in zip(w, col)) == 0 for col in zip(*matrix))
    return False, w


def search(ports, degree, ratios, radii=(9, 16, 21, 24), signs=(1, -1, 1, -1)):
    """Positive common rescalings of the radii or ratios leave signs unchanged."""
    assert ports >= 3 and degree >= 0 and min(ratios) > 0
    assert len(radii) == len(signs) and min(radii) > 0 and all(abs(s) == 1 for s in signs)
    powers = [(a, e) for a in range((ports-3)//2+1)
              for e in range(a, min(2*a, degree)+1)]
    matrix = [[s*r**a*u**e for a, e in powers]
              for s, r in zip(signs, radii) for u in ratios]
    positive, cert = solve(matrix)
    if positive:
        return True, [(a, e, c) for (a, e), c in zip(powers, cert) if c]
    m = len(ratios)
    return False, [cert[i:i+m] for i in range(0, len(cert), m)]


def lean_table(source, name):
    text = Path(__file__).with_name("ClockLagProfile"+source+".lean").read_text()
    body = text.split("def "+name+" :", 1)[1].split(":=", 1)[1].split("\n\n", 1)[0]
    return literal_eval(body.strip().replace("!", ""))


def profile():
    print("Steps | min ports | power at minimum | power at 15 | first cap at best power")
    for m in range(1, 8):
        ratios = [2**j for j in range(m)]
        # A single ratio already needs nine ports. The full-interval
        # construction guarantees degree six with fifteen ports.
        rates = {}
        for n in range(9, 16, 2):
            works, _ = search(n, n-3, ratios)
            if not works:
                continue
            lo, hi = 2, n-3
            while hi-lo > 1:
                mid = (lo+hi)//2
                if search(n, mid, ratios)[0]:
                    hi = mid
                else:
                    lo = mid
            rates[n] = 2*hi+3
        cap = min(rates)
        best = next(n for n, power in rates.items() if power == rates[15])
        print(m, cap, rates[cap], rates[15], best, sep=" | ")
        assert cap == 9+2*((m-1)//2)
        for n, power in rates.items():
            assert power == (21 if m == 6 and n < 15 else min(2*m+7, 15))
        if m <= 6:
            ok, table = search(cap, (rates[cap]-3)//2, ratios)
            assert ok and table == lean_table("Positive", "table"+str(m))
        if m in (2, 3, 4, 6):
            degree = (rates[cap]-5)//2
            n = 14 if m == 6 else 2*degree+3
            ok, table = search(n, degree, ratios)
            assert not ok and table == lean_table("Negative", "weights"+str(m))
    print("All six separating polynomials and four cancellation arrays match Lean.")


if __name__ == "__main__":
    profile()
