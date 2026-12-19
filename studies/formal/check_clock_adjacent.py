"""CHSH on two adjacent clocks. Trace out every other site before testing.

Use explicit Hermitian matrices on all five rows times all incoming colors.
In the second preparation, trace out the diagram as well. Check every
bond, arbitrary rotations, odd rings and a superposition across sectors.
"""
from math import comb, cos, gcd, sin, sqrt

import numpy as np
from scipy.sparse import coo_matrix

from check_clock_order import state


def trace(psi, n, q, site, copy):
    """Two-clock reduced density matrix. Keep the incoming colors."""
    dim = 5*q
    unseen = {}
    r, c, values = [], [], []
    for (x, y), w in psi.items():
        rows = tuple((x, y)[j % 2][0][j//2] for j in range(n))
        colors = tuple((x, y)[j % 2][1][j//2] for j in range(n))
        local = tuple(q*a+b for a, b in zip(rows, colors))
        local = local[site:]+local[:site]
        # A blank and an occupied root have the same arrow diagram.
        arrows = tuple(a if a >= 2 else 0 for a in rows) if copy else ()
        env = local[2:], arrows
        c.append(unseen.setdefault(env, len(unseen)))
        r.append(dim*local[0]+local[1])
        values.append(w)
    m = coo_matrix((values, (r, c)), shape=(dim**2, len(unseen))).tocsr()
    assert m.nnz == len(psi)
    rho = (m @ m.getH()).tocoo()
    assert abs(rho.diagonal().sum()-1) < 2e-12
    return rho


def matrix(n, q, side, setting, cs):
    """Real reflection with a fixed answer off its two-level blocks."""
    c, s = cs
    out = np.zeros((5*q, 5*q))
    other = 2 if side else 3
    for a in range(5):
        for color in range(q):
            j = a*q + color
            if a not in (1, other):
                out[j, j] = (-1)**(side+(a == 0 and setting == 0))
            else:
                out[j, j] = c*(-1)**(side+(a == other))
                new = other if a == 1 else 1
                shift = (n if a == other else -n) if side else 0
                out[new*q + (color+shift) % q, j] = s*(-1)**side
    assert np.array_equal(out.T, out)
    assert np.max(abs(out @ out-np.eye(5*q))) < 1e-14
    return out


def measured(rho, n, q, axes):
    k = 5*q
    tests = [[matrix(n, q, side, j, coords) for j, coords in enumerate(axes)]
             for side in range(2)]
    E = np.array([[rho.data @ (a[rho.col//k, rho.row//k]*b[rho.col % k, rho.row % k])
                   for b in tests[1]] for a in tests[0]])
    assert np.max(abs(E.imag)) < 2e-12
    return E.real.sum()-2*E.real[1, 1]


def forecast(n, axes, b):
    (a, d), (c, s) = axes
    pair = a*a+2*a*c-c*c+b*(s*s-d*d-2*d*s)
    total = n*(1+comb(n, 2))
    return 2+(4*(n-1)*(c-1)+4*comb(n-1, 3)*(a-1)+(n-1)*(n-2)*(pair-2))/total


def original(n):
    if n == 4:
        return (24/25, -7/25), (4/5, 3/5)
    c = min(1, n/(2*(n-2)))
    return (1, 0), (c, sqrt(1-c*c))


def threshold(n):
    k = n-2
    R = (k+5)/3
    t = k*R-2
    return (4*R)/(sqrt(t*t+16*k*R)+t)


def trial(n, b):
    k = n-2
    R = (k+5)/3
    slope = b/(b+R)
    s = sqrt(max(0, (k*b*(1+slope)-2)/(2*(k+5))))
    d = -s*slope
    return (sqrt(1-d*d), d), (sqrt(1-s*s), s)


def experiment(n, q, rng):
    psi = state(n, q)
    fixed = original(n)
    tests = [(fixed, 1), (trial(n, 1), 1), (trial(n, .5), .5)]
    cut = threshold(n)
    if n > 3:
        tests.append((trial(n, cut+.01), cut+.01))
    for _ in range(3):
        tests.append(([(cos(t), sin(t)) for t in rng.uniform(-3, 3, size=2)], rng.random()))
    for site in range(n):
        live, copy = (trace(psi, n, q, site, mode) for mode in (False, True))
        np.testing.assert_allclose(live.diagonal(), copy.diagonal(), atol=1e-14, rtol=0)
        for axes, b in tests:
            x, y = (measured(r, n, q, axes) for r in (live, copy))
            assert abs(x-forecast(n, axes, 1)) < 2e-11
            assert abs(y-forecast(n, axes, 0)) < 2e-11 and abs(y) <= 2+2e-11
            z = x*b+(1-b)*y
            assert abs(z-forecast(n, axes, b)) < 2e-11
            if b <= cut:
                assert z <= 2+2e-11
            if b == cut+.01:
                assert z > 2
    u, v = (measured(r, n, q, fixed) for r in (live, copy))
    print(f"{n:2d} {q:2d} {gcd(n, q):2d}    {u:.8f}   {v:.8f}   "
          f"{cut:.7f}    {measured(live, n, q, trial(n, 1)):.8f}")
    return n*len(tests)


def run():
    print(" n  q  d     original     copied     cutoff b     trial(b=1)")
    rng = np.random.default_rng(603)
    total = count = 0
    for n in range(3, 13):
        for q in (3, 4, 5, 6):
            if n % q:
                total += experiment(n, q, rng)
                count += n
    print(f"{count} bonds. {total} setting pairs, each checked intact and after copying.")
    assert abs(threshold(3)-sqrt(2)) < 1e-14
    print("Cutoff is strict. On a triangle it exceeds one and is unreachable.")
    print("   n      n(S-2) for b = 0.2, 0.5, 1.0")
    for n in (12, 80, 1024, 65536):
        values = []
        for b in (.2, .5, 1):
            c = 1/(1+b)
            axes = (1, 0), (c, sqrt(1-c*c))
            values.append(n*(forecast(n, axes, b)-2))
            # Check the finite-size correction as well as its leading limit.
            limit = 2*b*b/(1+b)
            correction = (n*limit+4*b*(n-1)/(1+b))/(1+comb(n, 2))
            assert 0 < correction and abs(values[-1]+correction-limit) < 1e-10
        print(f"{n:5d}    "+"  ".join(f"{v:.7f}" for v in values))


if __name__ == "__main__":
    run()
