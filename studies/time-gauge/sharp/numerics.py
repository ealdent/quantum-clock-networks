#!/usr/bin/env python3
"""Floating-point tables for the test of the gain constraint with the quantum field.

The matter on the two rays is one current on a circle of circumference 2 pi.
At reading s the right ray is the arc (-sigma, sigma) and the left ray the arc
(pi - sigma, pi + sigma), with tan(sigma) = exp(s) = sinh(w / 2L). The point
at affine fraction q of the right ray sits at angle 2 atan(q exp(s)) - sigma.

A solution of the constraint with a sharp gain has the same state of the two
rays at every reading, at fixed fractions. Here it is taken through the lowest
state of the strip at the reading s0 of a diamond of width 4 L. Its state at
another reading is the lowest state relabelled by a map H of the circle that
carries the rays at s to the rays at s0 and keeps fractions. On the rays H is
fixed by that. In the two wedges between them it is free, and the choice of
least energy is used.

A. the relabelled state has the kernel of s0 at every reading, and the lowest
   state of one spacetime does not.
B. the energy of the relabelled state: none on the rays, a constant density in
   the wedges, a weight at each of the four ends. The closed expression
   against direct integration, and against other choices in the wedges.
C. the two side by side.
D. a finite set of modes at fixed fractions: in one spacetime the state of
   each ray stays and the joint entropy falls.

Mutual information and negativity come from ../field/numerics.py. Nothing
here is exact.
"""
import importlib.util
import math
from pathlib import Path

_spec = importlib.util.spec_from_file_location(
    "field_numerics", Path(__file__).resolve().parent.parent / "field" / "numerics.py")
field = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(field)

BASE = 4.0                                   # the width at which the solution is the lowest state
WIDTHS = (1, 2, 3, 4, 5, 6, 8)


def half_angle(w):
    return math.atan(math.sinh(w / 2))


def rate(sg, sg0):
    """The wedge map of least energy: sin(v l) / v = 2 sin(sg) cot(sg0), or its hyperbolic twin."""
    ell = math.pi - 2 * sg
    rhs = 2 * math.sin(sg) / math.tan(sg0)
    if rhs < ell:
        lo, hi, fn = 1e-12, math.pi / ell - 1e-12, lambda v: math.sin(v * ell) / v - rhs
        for _ in range(200):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if fn(mid) > 0 else (lo, mid)
        return "circular", (lo + hi) / 2
    lo, hi, fn = 1e-12, 1.0, lambda v: math.sinh(v * ell) / v - rhs
    while fn(hi) < 0:
        hi *= 2
    for _ in range(200):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if fn(mid) < 0 else (lo, mid)
    return "hyperbolic", (lo + hi) / 2


def relabel(sg, sg0):
    """H, H' and H''/H' of the map that carries the rays at sg to the rays at sg0.

    On every piece tan(H / 2) is a ratio N / D of two solutions of f'' = -c f:
    c = 1/4 on a ray, and c = v^2 or -v^2 in a wedge.
    """
    ell = math.pi - 2 * sg
    kind, v = rate(sg, sg0)
    k = math.tan(sg0) / math.tan(sg)
    g1, g2 = math.tan(sg0 / 2), 1 / math.tan(sg0 / 2)
    slope = 0.5 * (1 + g1 * g1) * math.sin(2 * sg0) / math.sin(2 * sg)
    sn, cs = (math.sin, math.cos) if kind == "circular" else (math.sinh, math.cosh)
    amp = slope * sn(v * ell) / (v * (g2 - g1))

    def jets(th, wedge=None):
        th = (th + sg) % (2 * math.pi) - sg
        turn = 0.0
        if th > math.pi - sg:
            th, turn = th - math.pi, math.pi
        if wedge is None:
            wedge = th > sg
        if not wedge:
            x = (th + sg) / 2
            n, d, dn, dd, base = k * math.sin(x), math.cos(x), k * math.cos(x) / 2, -math.sin(x) / 2, -sg0
        else:
            a, b = v * (th - sg), v * (math.pi - sg - th)
            n, d = g2 * amp * sn(a) + g1 * sn(b), amp * sn(a) + sn(b)
            dn, dd, base = v * (g2 * amp * cs(a) - g1 * cs(b)), v * (amp * cs(a) - cs(b)), 0.0
        p = n * n + d * d
        return 2 * math.atan2(n, d) + base + turn, 2 * (dn * d - n * dd) / p, -2 * (n * dn + d * dd) / p
    return jets, kind, v


def simpson(fn, lo, hi, n=2000):
    h = (hi - lo) / n
    return h / 3 * (fn(lo) + fn(hi) + sum((4 if k % 2 else 2) * fn(lo + k * h) for k in range(1, n)))


def parts(sg, sg0):
    """The closed expression: energy in the two wedges, at the two corners, at the two tips."""
    ell = math.pi - 2 * sg
    kind, v = rate(sg, sg0)
    if kind == "circular":
        density, cot = (1 - 4 * v * v) / 24, v / math.tan(v * ell)
    else:
        density, cot = (1 + 4 * v * v) / 24, v / math.tanh(v * ell)
    return (density, 2 * ell * density, (math.tan(sg) - 2 * cot) / 6,
            (math.tan(sg0) ** 2 / math.tan(sg) - 2 * cot) / 6)


def least(sg, sg0):
    return sum(parts(sg, sg0)[1:])


def integrated(sg, sg0, bump=None):
    """(1/24) times the integral of 1 - H'^2 + (H''/H')^2 over the four smooth pieces.

    With bump = (eps, b, b', b'') the map in each wedge is H(theta + eps b(theta)),
    which leaves H and H' at the two ends of the wedge where they were.
    """
    jets = relabel(sg, sg0)[0]

    def on_ray(th):
        _, h1, r = jets(th, wedge=False)
        return 1 - h1 * h1 + r * r

    def in_wedge(th):
        if bump is None:
            _, h1, r = jets(th, wedge=True)
            return 1 - h1 * h1 + r * r
        eps, b, b1, b2 = bump
        _, h1, r = jets(th + eps * b(th), wedge=True)
        stretch = 1 + eps * b1(th)
        assert stretch > 0
        return 1 - (h1 * stretch) ** 2 + (r * stretch + eps * b2(th) / stretch) ** 2
    return 2 * (simpson(on_ray, -sg, sg, 6000) + simpson(in_wedge, sg, math.pi - sg, 6000)) / 24


def second_family(shift):
    """Energy of the relabelling tan F = exp(-shift) tan(theta), which is smooth."""
    return math.pi / 2 * math.sinh(shift / 2) ** 2


def both(sigma):
    """Mutual information and negativity of the two rays of half angle sigma, lowest state."""
    y = math.cos(sigma) ** 2
    coarse, fine = field.rays(48, y), field.rays(64, y)
    return field.info(y), field.limit(coarse[1], fine[1], 48, 64)


def cross_fraction(n, s, nodes=None):
    """Covariance between the modes of the two rays, the modes fixed functions of the fraction.

    With q = (1 + x) / 2 on each ray the kernel is the second derivative of
    log(1 + (e^{2s} / 4) (1 + x) (1 + x')), expanded in x as in field.cross_diamond.
    """
    nodes = nodes or max(600, 12 * n)
    c = math.exp(2 * s) / 4
    g = [[0.0] * n for _ in range(n)]
    for k in range(nodes):
        phi = (k + 0.5) * math.pi / nodes
        big = c * (1 + math.cos(phi))
        b = big / (1 + big)
        rho = -b / (1 + math.sqrt(1 - b * b))
        cosn = [math.cos(j * phi) for j in range(1, n + 1)]
        p = 1.0
        for m in range(1, n + 1):
            p *= rho
            w = p / (4 * m) * math.pi / nodes
            row = g[m - 1]
            for j in range(n):
                row[j] += w * cosn[j]
    return g


def entropies(n, x):
    """Entropy of one ray's modes, of both rays' modes together, and the negativity."""
    com = field.commutators(n)
    diag = [math.pi / (8 * (m + 1)) for m in range(n)]
    same = [[0.0] * (2 * n) for _ in range(2 * n)]
    flip = [[0.0] * (2 * n) for _ in range(2 * n)]
    cov = [[0.0] * (2 * n) for _ in range(2 * n)]
    for i in range(n):
        cov[i][i] = cov[n + i][n + i] = diag[i]
        for j in range(n):
            same[i][j] = same[n + i][n + j] = flip[i][j] = com[i][j]
            flip[n + i][n + j] = -com[i][j]
            cov[i][n + j] = cov[n + j][i] = x[i][j]
    low = field.cholesky(cov)
    one = field.values(com, [[(math.sqrt(diag[i]) if i == j else 0.0) for j in range(n)] for i in range(n)])
    return (field.gauss_entropy(one), field.gauss_entropy(field.values(same, low)),
            field.log_negativity(field.values(flip, low)))


def main():
    sg0 = half_angle(BASE)
    b0 = math.tan(sg0)
    s0 = math.log(b0)

    print(f"A. the two rays at fixed fractions; the solution is the lowest state at width {BASE:g} L")
    print("   width   lowest state against b^2/(1+b^2 q q')^2   relabelled state against b0^2/(1+b0^2 q q')^2"
          "   one ray, relabelled, against 1/(q-q')^2")
    fracs = (0.05, 0.3, 0.5, 0.8, 0.97)
    for w in WIDTHS:
        sg = half_angle(w)
        b = math.tan(sg)
        jets = relabel(sg, sg0)[0]
        worst = [0.0, 0.0, 0.0]
        for q in fracs:
            for qp in fracs:
                x, y = 2 * math.atan(q * b) - sg, math.pi + 2 * math.atan(qp * b) - sg
                dx, dy = 2 * b / (1 + q * q * b * b), 2 * b / (1 + qp * qp * b * b)
                (hx, h1x, _), (hy, h1y, _) = jets(x), jets(y)
                plain = dx * dy / (4 * math.sin((x - y) / 2) ** 2)
                moved = h1x * h1y * dx * dy / (4 * math.sin((hx - hy) / 2) ** 2)
                worst[0] = max(worst[0], abs(plain * (1 + b * b * q * qp) ** 2 / (b * b) - 1))
                worst[1] = max(worst[1], abs(moved * (1 + b0 * b0 * q * qp) ** 2 / (b0 * b0) - 1))
                if q != qp:
                    z = 2 * math.atan(qp * b) - sg
                    hz, h1z, _ = jets(z)
                    own = h1x * h1z * dx * dy / (4 * math.sin((hx - hz) / 2) ** 2)
                    worst[2] = max(worst[2], abs(own * (q - qp) ** 2 - 1))
        assert max(worst) < 1e-11
        print(f"   {w:<6g}  {worst[0]:.1e}                                  {worst[1]:.1e}"
              f"                                         {worst[2]:.1e}")
    print("   the lowest state's kernel carries the reading b = exp(s); the relabelled state's does not")

    print("B. the energy of the relabelled state above the lowest state")
    print("   width   branch       rate v      on the rays   wedge density   by point splitting   "
          "two wedges   two corners   two tips    total       integrated")
    rows = {}
    for w in WIDTHS:
        sg = half_angle(w)
        jets, kind, v = relabel(sg, sg0)
        ell = math.pi - 2 * sg
        density, wedges, corners, tips = parts(sg, sg0)

        def split(th, h, wedge):
            (fx, dx, _), (fy, dy, _) = jets(th - h / 2, wedge), jets(th + h / 2, wedge)
            return -0.5 * (dx * dy / (4 * math.sin((fx - fy) / 2) ** 2) - 1 / (4 * math.sin(h / 2) ** 2))

        def density_at(th, wedge, h):
            return (4 * split(th, h / 2, wedge) - split(th, h, wedge)) / 3
        on_rays = max(abs(density_at(f * sg, False, 2e-2)) for f in (-0.8, -0.3, 0.0, 0.4, 0.8))
        seen = [density_at(sg + f * ell, True, ell / 50) for f in (0.2, 0.35, 0.5, 0.65, 0.8)]
        assert on_rays < 1e-8
        assert max(abs(x - density) for x in seen) < 1e-6 * (1 + abs(density))
        # H and H' are continuous at the ends; H''/H' jumps by the amount the closed expression uses
        tip = jets(-sg, wedge=False)                  # the tip of the left ray, half a turn on
        for before, after, weight in (
                (jets(sg, wedge=False), jets(sg, wedge=True), corners),
                (jets(math.pi - sg, wedge=True), (tip[0] + math.pi, tip[1], tip[2]), tips)):
            assert abs(before[0] - after[0]) < 1e-12 and abs(before[1] / after[1] - 1) < 1e-10
            assert abs(-(after[2] - before[2]) / 6 - weight) < 1e-9 * (1 + abs(weight))
        total, direct = wedges + corners + tips, integrated(sg, sg0)
        assert abs(total - direct) < 1e-8 * (1 + abs(total))
        assert total > 1e-3 if w != BASE else abs(total) < 1e-12
        rows[w] = total
        print(f"   {w:<6g}  {kind:<11s}  {v:<10.6f}  {on_rays:.1e}       {density:<+14.6f}  {seen[2]:<+19.6f}  "
              f"{wedges:<+11.5f}  {corners:<+12.5f}  {tips:<+10.5f}  {total:<10.6f}  {direct:.6f}")
    print("   the energy is zero only where the reading is the one the solution was built at")

    print("   other choices in the wedges, each keeping H and H' at the ends: the energy added")
    print("   width   least over the trials   trials   added / eps^2 at eps = 0.005, 0.01")
    for w in (2, 4, 6):
        sg = half_angle(w)
        ell = math.pi - 2 * sg
        base = integrated(sg, sg0)
        added, ratio = [], []
        for m in (1, 2, 3, 5):
            for phase in (0.0, 0.9):
                arg = lambda th: math.pi * (th - sg) / ell
                b = lambda th, m=m, p=phase: ell * math.sin(arg(th)) ** 2 * math.sin(m * arg(th) + p)
                b1 = lambda th, m=m, p=phase: math.pi * (math.sin(2 * arg(th)) * math.sin(m * arg(th) + p)
                                                         + m * math.sin(arg(th)) ** 2 * math.cos(m * arg(th) + p))
                b2 = lambda th, m=m, p=phase: math.pi ** 2 / ell * (
                    2 * math.cos(2 * arg(th)) * math.sin(m * arg(th) + p)
                    + 2 * m * math.sin(2 * arg(th)) * math.cos(m * arg(th) + p)
                    - m * m * math.sin(arg(th)) ** 2 * math.sin(m * arg(th) + p))
                for eps in (0.02, 0.04, -0.03, 0.08 / m):
                    added.append(integrated(sg, sg0, (eps, b, b1, b2)) - base)
                if m == 2 and phase == 0.0:
                    ratio = [(integrated(sg, sg0, (e, b, b1, b2)) - base) / (e * e) for e in (0.005, 0.01)]
        assert min(added) > 0 and abs(ratio[0] / ratio[1] - 1) < 0.03
        print(f"   {w:<6g}  {min(added):<22.3e}  {len(added):<7d}  {ratio[0]:.4f}, {ratio[1]:.4f}")
    print("   every trial costs more, and the cost grows as the square of the change")

    print("   the second family, tan F = exp(s0 - s) tan(theta): closed energy against integration")
    for w in (1, 2, 6):
        shift = math.log(math.sinh(w / 2)) - s0
        lam = math.exp(-shift)
        n = 200000
        tot = 0.0
        for k in range(n):
            t = math.tan((k + 0.5) * 2 * math.pi / n)
            tot += ((lam * (1 + t * t) / (1 + lam * lam * t * t)) ** 2 - 1) / 8
        tot *= 2 * math.pi / n
        assert abs(tot - second_family(shift)) < 1e-9 * (1 + tot)
        assert abs(math.atan(lam * math.tan(half_angle(w))) - sg0) < 1e-12
        print(f"   width {w:<3g} offset {shift:+.4f}: {second_family(shift):.6f} and {tot:.6f}")

    print(f"C. one spacetime against the constraint, the solution taken through the lowest state at {BASE:g} L")
    print("   width   reading    one spacetime: I   E_N        constraint: I   E_N        "
          "least energy   second family")
    rule = both(sg0)
    table = []
    for w in (1, 2, 4, 6, 8):
        sg = half_angle(w)
        s = math.log(math.tan(sg))
        info, neg = both(sg)
        table.append((info, neg))
        print(f"   {w:<6g}  {s:+.4f}    {info:.6f}           {neg:.6f}   {rule[0]:.6f}        {rule[1]:.6f}   "
              f"{rows[w]:<13.4f}  {second_family(s - s0):.4f}")
    assert all(x[0] < y[0] and x[1] < y[1] for x, y in zip(table, table[1:]))
    assert table[2] == rule
    print(f"   one spacetime: I from {table[0][0]:.4f} to {table[-1][0]:.4f}, E_N from {table[0][1]:.2e} "
          f"to {table[-1][1]:.4f}. The constraint: {rule[0]:.4f} and {rule[1]:.4f} at every reading.")

    print("D. 32 modes on each ray, fixed functions of the fraction, lowest state of one spacetime")
    print("   width   entropy of one ray   entropy of both   mutual information   closed value   negativity")
    seen = []
    for w in (1, 2, 4, 6, 8):
        s = math.log(math.sinh(w / 2))
        x = cross_fraction(32, s)
        assert max(abs(x[i][j] - x[j][i]) for i in range(32) for j in range(32)) < 1e-14
        one, joint, neg = entropies(32, x)
        closed = field.info(1 / math.cosh(w / 2) ** 2)
        assert 0.95 * closed < 2 * one - joint < closed
        seen.append((one, joint, neg))
        print(f"   {w:<6g}  {one:.6f}             {joint:.6f}          {2 * one - joint:.6f}             "
              f"{closed:.6f}       {neg:.6f}")
    assert all(a[0] == b[0] and a[1] > b[1] and a[2] < b[2] for a, b in zip(seen, seen[1:]))
    print("   the state of each ray is the same at every reading; the entropy of the pair falls by "
          f"{seen[0][1] - seen[-1][1]:.4f}")
    finer = [entropies(n, cross_fraction(n, s0)) for n in (32, 48)]
    mi = field.limit(2 * finer[0][0] - finer[0][1], 2 * finer[1][0] - finer[1][1], 32, 48)
    en = field.limit(finer[0][2], finer[1][2], 32, 48)
    assert abs(mi / rule[0] - 1) < 2e-3 and abs(en / rule[1] - 1) < 2e-2
    print(f"   these modes against the modes of the field note at {BASE:g} L, N = 32 and 48 extrapolated: "
          f"I {mi:.6f} and {rule[0]:.6f}, E_N {en:.6f} and {rule[1]:.6f}")
    print("PASS")


if __name__ == "__main__":
    main()
