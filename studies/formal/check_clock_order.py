"""Order coherence with no payload. Test the two alternating sublattices.

Each local operator receives just its own color/row pairs. The last party
has a private ancilla in state 0. A row symbol is 0 (blank), 1 (root),
2 (points left), 3 (points right), or 4 (two parents). Use all five.
"""
from itertools import product
from math import comb, gcd, sqrt

import numpy as np
from check_clock_token import arcs, tag


def laboratory(side, q, n, x):
    """One lab's Z sign, X permutation, and chosen local coordinate."""
    rows, colors, bit = x
    step, arrow = (-1, 2) if side else (1, 3)
    ok = [a in (1, arrow) for a in rows]
    marks = [i for i, a in enumerate(ok) if a and not ok[(i+step) % len(ok)]]
    z = (-1)**(rows.count(1)+bit+1-side)
    if len(marks) != 1:
        return z, (rows, colors, bit ^ side), None
    i = marks[0]
    a, c = list(rows), list(colors)
    a[i] = arrow if rows[i] == 1 else 1
    if side:
        c[i] = (colors[i] + (n if rows[i] == arrow else -n)) % q
    return z, (tuple(a), tuple(c), bit), i


def split(row, colors):
    return tuple((row[j::2], colors[j::2], 0) for j in (0, 1))


def state(n, q):
    # Different phases AND different magnitudes on distinct ground sectors.
    d = gcd(n, q)
    sectors = np.array([(1+g)*np.exp(0.6j*g) for g in range(d)])
    sectors /= np.linalg.norm(sectors)*sqrt(len(arcs(n))*q/d)
    psi = {}
    for t, a, b in arcs(n):
        row = tuple(map(int, tag(n, t, a, b)))
        for c in range(q):
            colors = tuple((c-((t-i) % n)) % q for i in range(n))
            x = split(row, colors)
            assert x not in psi
            psi[x] = sectors[(c-t) % d]
    assert abs(sum(abs(w)**2 for w in psi.values())-1) < 1e-11
    return psi


def raw(n, q):
    """Exhaust the local row alphabet, with an arbitrary color word."""
    for side in (0, 1):
        for r in product(range(5), repeat=n//2):
            for b in range(side+1):
                x = r, tuple(i % q for i in range(n//2)), b
                z, y, p = laboratory(side, q, n, x)
                k, u, t = laboratory(side, q, n, y)
                assert u == x and t == p and (not side or k == -z)


def experiment(n, q):
    psi = state(n, q)
    zz = xx = 0j
    E = np.zeros((2, 2), dtype=complex)
    diagonal = np.zeros_like(E)
    for x, w in psi.items():
        a, xa, i = laboratory(0, q, n, x[0])
        b, xb, j = laboratory(1, q, n, x[1])
        zz += abs(w)**2*a*b
        dst = xa, xb
        if dst in psi:
            assert i is not None and i == j
            before = x[0][0][i], x[1][0][i]
            after = xa[0][i], xb[0][i]
            assert {before, after} == {(1, 2), (3, 1)}
            assert psi[dst] == w
            xx += w*psi[dst].conjugate()
        # Direct contraction of all four signed product operations.
        for l, (r, y) in enumerate(((a, x[0]), (1, xa))):
            for m, sign in enumerate((1, -1)):
                for s, z in ((b, x[1]), (sign, xb)):
                    d = y, z
                    part = w*r*s*psi.get(d, 0j).conjugate()/sqrt(2)
                    E[l, m] += part
                    if d == x:
                        diagonal[l, m] += part
    B = 1+comb(n, 2)
    score = E.sum()-2*E[1, 1]
    erased = diagonal.sum()-2*diagonal[1, 1]
    want = sqrt(2)*(2-(n+2)/B)
    np.testing.assert_allclose([zz, xx, score, erased],
                               [1-2/B, 1-n/B, want, sqrt(2)*(1-2/B)], atol=1e-11, rtol=0)
    print(f"{n:2d} {q:2d} {gcd(n, q):2d}    {zz.real:.7f}   {xx.real:.7f}   "
          f"{score.real:.7f}   {erased.real:.7f}")


def run():
    print(" n  q  d       ZZ          XX         score      dephased")
    for n in range(4, 17, 2):
        raw(n, 5)
        for q in (3, 4, 5, 6):
            if n % q:
                experiment(n, q)
    print("Unit payload. All trials including all blank. Complex orbit amplitudes.")
    print(f"Limit {2*sqrt(2):.7f}")


if __name__ == "__main__":
    run()
