#!/usr/bin/env python3
"""Exact checks behind the test of the gain constraint with the quantum field.

Rational arithmetic throughout.

1. A rule without interaction. Two rays and a third system in a random
   state. A step that acts on each of the three separately leaves the
   spectra of the joint state of the rays, of its partial transpose and of
   each ray where they were. A step that makes the rays interact keeps the
   joint spectrum and can move the others. A step that couples a ray to the
   third system moves the joint spectrum.
2. An exchange with the rest. Six two-level systems: each ray entangled
   with a partner outside, and a pair outside entangled with each other.
   Exchanging each ray with its own member of that pair leaves the state
   of each ray alone, takes the joint state of the rays from blank to pure,
   and uses no term between the rays.
3. The frames. The map that keeps affine fractions of a ray, as a linear
   fractional map of the circle coordinate, with its two end slopes. The
   two rays need two different maps, and no single one serves both. The
   kernel of the two rays at fixed fractions, in the lowest state of one
   spacetime and in the relabelled state that solves the rule.
4. The identities behind the least energy, and the primitive that gives the
   energy of the second family.
"""
from fractions import Fraction as Fr
from itertools import product
import random

random.seed(20261225)


# ---------------------------------------------------------------- matrices
def eye(n):
    return [[Fr(int(i == j)) for j in range(n)] for i in range(n)]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(row, col)) for col in cols] for row in a]


def tr(a):
    return [list(r) for r in zip(*a)]


def kron(a, b):
    return [[x * y for x in ra for y in rb] for ra in a for rb in b]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def inverse(a):
    n = len(a)
    m = [row[:] + e for row, e in zip(a, eye(n))]
    for c in range(n):
        piv = next(r for r in range(c, n) if m[r][c] != 0)
        m[c], m[piv] = m[piv], m[c]
        m[c] = [x / m[c][c] for x in m[c]]
        for r in range(n):
            if r != c and m[r][c] != 0:
                m[r] = [x - m[r][c] * y for x, y in zip(m[r], m[c])]
    return [row[n:] for row in m]


def rotation(n):
    """A random orthogonal matrix with rational entries, by the Cayley transform."""
    s = [[Fr(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            s[i][j] = Fr(random.randint(-3, 3), random.randint(1, 3))
            s[j][i] = -s[i][j]
    plus = [[eye(n)[i][j] + s[i][j] for j in range(n)] for i in range(n)]
    minus = [[eye(n)[i][j] - s[i][j] for j in range(n)] for i in range(n)]
    u = mul(minus, inverse(plus))
    assert mul(u, tr(u)) == eye(n)
    return u


def charpoly(a):
    """Coefficients of det(x - a), highest power first (Faddeev and LeVerrier)."""
    n = len(a)
    coeffs, m = [Fr(1)], eye(n)
    for k in range(1, n + 1):
        am = mul(a, m)
        c = -trace(am) / k
        coeffs.append(c)
        m = [[am[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


def rest_out(m, dp, dw):
    """State of the first factor of a matrix on (p x w)."""
    return [[sum(m[i * dw + k][j * dw + k] for k in range(dw)) for j in range(dp)] for i in range(dp)]


def first_out(m, dp, dw):
    return [[sum(m[i * dw + k][i * dw + l] for i in range(dp)) for l in range(dw)] for k in range(dw)]


def partial_transpose(m, dm, dn):
    out = [[Fr(0)] * (dm * dn) for _ in range(dm * dn)]
    for i, j, k, l in product(range(dm), range(dn), range(dm), range(dn)):
        out[i * dn + j][k * dn + l] = m[i * dn + l][k * dn + j]
    return out


def spectra(m, dm, dn, dw):
    """The four characteristic polynomials that `flat` keeps."""
    pair = rest_out(m, dm * dn, dw)
    return (charpoly(pair), charpoly(partial_transpose(pair, dm, dn)),
            charpoly(rest_out(pair, dm, dn)), charpoly(first_out(pair, dm, dn)))


def no_interaction():
    dm, dn, dw = 2, 2, 3
    n = dm * dn * dw
    moved_by_interaction = moved_by_rest = 0
    for _ in range(6):
        b = [[Fr(random.randint(-4, 4)) for _ in range(n)] for _ in range(n)]
        state = mul(b, tr(b))
        state = [[x / trace(state) for x in row] for row in state]
        before = spectra(state, dm, dn, dw)

        a, bb, c = rotation(dm), rotation(dn), rotation(dw)
        u = kron(kron(a, bb), c)
        after_state = mul(mul(u, state), tr(u))
        pair, pair_after = rest_out(state, dm * dn, dw), rest_out(after_state, dm * dn, dw)
        local = kron(a, bb)
        assert pair_after == mul(mul(local, pair), tr(local))          # rid_local
        assert spectra(after_state, dm, dn, dw) == before             # flat

        both = rotation(dm * dn)                                       # the rays interact
        u = kron(both, c)
        closed = spectra(mul(mul(u, state), tr(u)), dm, dn, dw)
        assert closed[0] == before[0]                                  # closed
        moved_by_interaction += closed[1:] != before[1:]

        # the second ray and the rest are coupled, the first ray is left alone
        u = kron(eye(dm), rotation(dn * dw))
        opened = spectra(mul(mul(u, state), tr(u)), dm, dn, dw)
        assert opened[2] == before[2]
        moved_by_rest += opened[0] != before[0]
    assert moved_by_interaction == 6 and moved_by_rest == 6
    print("1. six random states of two rays and a third system, dimensions 2, 2 and 3")
    print("   a step on each separately: all four spectra kept, six times of six")
    print("   a step that makes the rays interact: joint spectrum kept, the others moved, six of six")
    print("   a step that couples one ray to the third system: joint spectrum moved, six of six")


# ------------------------------------------------ an exchange with the rest
def exchange():
    names = ("R", "L", "a", "b", "wR", "wL")

    def reduced(psi, keep):
        """Density matrix on the listed systems, from a vector on six two-level systems."""
        idx = [names.index(k) for k in keep]
        d = 1 << len(idx)
        out = [[Fr(0)] * d for _ in range(d)]
        norm = sum(v * v for v in psi.values())
        for x, vx in psi.items():
            for y, vy in psi.items():
                if all(x[i] == y[i] for i in range(6) if i not in idx):
                    r = sum(x[i] << (len(idx) - 1 - n) for n, i in enumerate(idx))
                    c = sum(y[i] << (len(idx) - 1 - n) for n, i in enumerate(idx))
                    out[r][c] += vx * vy / norm
        return out

    # R with a, L with b, wR with wL, each pair in |00> + |11>
    before = {(r, l, r, l, w, w): Fr(1) for r, l, w in product(range(2), repeat=3)}
    # exchange R with wR, then L with wL: two steps, neither touches both rays
    step1 = {(x[4], x[1], x[2], x[3], x[0], x[5]): v for x, v in before.items()}
    after = {(x[0], x[5], x[2], x[3], x[4], x[1]): v for x, v in step1.items()}

    half = [[Fr(1, 2), 0], [0, Fr(1, 2)]]
    for psi in (before, step1, after):
        assert reduced(psi, ("R",)) == half and reduced(psi, ("L",)) == half
    blank = reduced(before, ("R", "L"))
    linked = reduced(after, ("R", "L"))
    assert blank == [[Fr(int(i == j), 4) for j in range(4)] for i in range(4)]
    bell = [[Fr(int(i in (0, 3) and j in (0, 3)), 2) for j in range(4)] for i in range(4)]
    assert linked == bell
    # (x - 1/4)^4 against x^3 (x - 1): no step on the two rays alone relates them
    assert charpoly(blank) == [1, -1, Fr(3, 8), Fr(-1, 16), Fr(1, 256)]
    assert charpoly(linked) == [1, -1, 0, 0, 0]
    # the partial transpose of the second has the value -1/2: (x - 1/2)^3 (x + 1/2)
    assert charpoly(partial_transpose(linked, 2, 2)) == [1, -1, 0, Fr(1, 4), Fr(-1, 16)]
    assert charpoly(partial_transpose(blank, 2, 2)) == charpoly(blank)
    print("2. six two-level systems, each ray exchanged with its own member of an outside pair")
    print("   each ray alone: one half of the identity before, between and after")
    print("   the two rays together: spectrum 1/4 four times before, and 1, 0, 0, 0 after")
    print("   mutual information 0 bits before and 2 bits after; the partial transpose gains -1/2")


# ----------------------------------------------------------------- frames
def mobius_apply(m, z):
    (a, b), (c, d) = m
    return (a * z + b) / (c * z + d)


def mobius_slope(m, z):
    (a, b), (c, d) = m
    return (a * d - b * c) / (c * z + d) ** 2


def mat2(m, n):
    return [[sum(m[i][k] * n[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def frames():
    cases = 0
    for a0, a in ((Fr(1, 3), Fr(1, 2)), (Fr(2, 5), Fr(1, 4)), (Fr(3, 7), Fr(5, 8)), (Fr(1, 2), Fr(1, 2))):
        sin0, cos0, tan0 = 2 * a0 / (1 + a0 ** 2), (1 - a0 ** 2) / (1 + a0 ** 2), 2 * a0 / (1 - a0 ** 2)
        sin1, cos1, tan1 = 2 * a / (1 + a ** 2), (1 - a ** 2) / (1 + a ** 2), 2 * a / (1 - a ** 2)
        k = tan1 / tan0
        # z = tan(theta/2) -> affine distance u = tan((theta + sigma)/2), and back
        to_u = lambda h: [[Fr(1), h], [-h, Fr(1)]]
        from_u = lambda h: [[Fr(1), -h], [h, Fr(1)]]
        scale = [[k, Fr(0)], [Fr(0), Fr(1)]]
        right = mat2(from_u(a), mat2(scale, to_u(a0)))            # ray at a0 -> ray at a
        turn = [[Fr(0), Fr(-1)], [Fr(1), Fr(0)]]                   # the half turn z -> -1/z
        left = mat2(turn, mat2(right, [[Fr(0), Fr(1)], [Fr(-1), Fr(0)]]))
        assert mobius_apply(right, -a0) == -a and mobius_apply(right, a0) == a
        assert mobius_apply(left, 1 / a0) == 1 / a and mobius_apply(left, -1 / a0) == -1 / a
        for q in (Fr(1, 7), Fr(1, 2), Fr(4, 5)):
            z = mobius_apply(from_u(a0), q * tan0)                 # the point at fraction q
            assert mobius_apply(to_u(a), mobius_apply(right, z)) == q * tan1
        # slopes in the angle: (dz'/dz) (1 + z^2) / (1 + z'^2)
        angle = lambda m, z: mobius_slope(m, z) * (1 + z ** 2) / (1 + mobius_apply(m, z) ** 2)
        tip, corner = angle(right, -a0), angle(right, a0)
        assert tip == k and corner == (2 * sin1 * cos1) / (2 * sin0 * cos0)
        assert tip * corner == sin1 ** 2 / sin0 ** 2               # slopes_product
        # one map for both rays? it would have to keep the cross ratio of the four ends
        ends = lambda h: (-h, h, 1 / h, -1 / h)
        cr = lambda p: (p[1] - p[0]) * (p[3] - p[2]) / ((p[2] - p[0]) * (p[3] - p[1]))
        assert cr(ends(a)) == sin1 ** 2 and cr(ends(a0)) == sin0 ** 2
        same = [mobius_apply(right, e) for e in ends(a0)] == list(ends(a))
        assert same == (a == a0) and (cr(ends(a)) == cr(ends(a0))) == (a == a0)
        # the two rays at fixed fractions. z on the right ray, w on the left, both at reading a
        b0, b1 = tan0, tan1
        for q, qp in ((Fr(1, 5), Fr(2, 3)), (Fr(1, 2), Fr(1, 2)), (Fr(9, 10), Fr(1, 10))):
            def point(h, b, frac):
                z = mobius_apply(from_u(h), frac * b)
                dz = b * mobius_slope(from_u(h), frac * b)
                return z, dz
            z, dz = point(a, b1, q)
            y, dy = point(a, b1, qp)
            w, dw = -1 / y, dy / y ** 2
            lowest = dz * dw / (z - w) ** 2
            assert lowest == b1 ** 2 / (1 + b1 ** 2 * q * qp) ** 2            # fraction_kernel
            back_r, back_l = inverse(right), inverse(left)
            relabelled = (mobius_slope(back_r, z) * mobius_slope(back_l, w) * dz * dw
                          / (mobius_apply(back_r, z) - mobius_apply(back_l, w)) ** 2)
            assert relabelled == b0 ** 2 / (1 + b0 ** 2 * q * qp) ** 2
            assert (lowest == relabelled) == (a == a0)                        # vacuum_moves
            big = b1 / b0                                                     # magnified
            assert (big ** 2 * b1 * b1 / (big ** 2 + q * b1 * qp * b1) ** 2
                    == b0 ** 2 / (1 + b0 ** 2 * q * qp) ** 2)
        cases += 1
    print(f"3. {cases} pairs of readings in the half-angle variable")
    print("   the map that keeps fractions is linear fractional on each ray, with slopes")
    print("   tan s / tan s0 at the tip and sin 2s / sin 2s0 at the corner")
    print("   the two rays need two maps: one map serves both only when the readings agree")
    print("   at fixed fractions the lowest state has kernel b^2 / (1 + b^2 q q')^2, and the")
    print("   relabelled state has the kernel of the first reading at the second")


# ----------------------------------------------------------- energy pieces
def energy():
    n = 0
    for a0, a in ((Fr(1, 3), Fr(1, 2)), (Fr(2, 5), Fr(1, 4)), (Fr(3, 7), Fr(5, 8))):
        sin0, cos0, tan0 = 2 * a0 / (1 + a0 ** 2), (1 - a0 ** 2) / (1 + a0 ** 2), 2 * a0 / (1 - a0 ** 2)
        sin1, cos1, tan1 = 2 * a / (1 + a ** 2), (1 - a ** 2) / (1 + a ** 2), 2 * a / (1 - a ** 2)
        # the relabelling runs from the later reading back to the first: slopes 1/c and 1/t
        c, t = (2 * sin1 * cos1) / (2 * sin0 * cos0), tan1 / tan0
        g1, g2 = a0, 1 / a0
        d1, d2 = (1 + g1 ** 2) / (2 * c), (1 + g2 ** 2) / (2 * t)
        assert d1 * d2 / (g1 - g2) ** 2 == tan0 ** 2 / (4 * sin1 ** 2)           # matching
        corner = 2 * d1 * (1 / (g1 - g2) - 1 / (g1 - -g1))                        # corner_piece
        assert corner == -2 / (2 * sin1 * cos1)
        assert corner + cos1 / sin1 == -tan1                                      # corner_trig
        tip = 2 * d2 * (1 / (g2 - -g2) - 1 / (g2 - g1))                           # tip_piece
        assert tip == -2 / (t * 2 * sin0 * cos0)
        assert tip + cos1 / sin1 == -(cos1 / sin1) * tan0 ** 2                    # tip_trig
        n += 1
    # a map of constant Schwarzian, with p = tan(nu x) and r = tan(nu y)
    for p, r, nu in ((Fr(1, 2), Fr(-1, 3), Fr(2, 3)), (Fr(3), Fr(1, 4), Fr(5, 2)), (Fr(-2), Fr(7, 5), Fr(1, 2))):
        sin_sq = (p - r) ** 2 / ((1 + p ** 2) * (1 + r ** 2))
        cot = (1 + p * r) / (p - r)
        assert nu * (1 + p ** 2) * nu * (1 + r ** 2) / (p - r) ** 2 == nu ** 2 / sin_sq    # const_kernel
        assert 2 * nu * p - 2 * nu * (1 + p ** 2) / (p - r) == -2 * nu * cot               # const_connection
        # connection_lf: apply (al z + be) / (ga z + de) afterwards
        al, be, ga, de = Fr(2), Fr(-1), Fr(1, 3), Fr(5)
        g, h, gd, gdd = p, r, nu * (1 + p ** 2), 2 * nu ** 2 * p * (1 + p ** 2)
        det = al * de - be * ga
        m = lambda z: (al * z + be) / (ga * z + de)
        md = det * gd / (ga * g + de) ** 2
        mdd = det * gdd / (ga * g + de) ** 2 - 2 * ga * det * gd ** 2 / (ga * g + de) ** 3
        assert mdd / md - 2 * md / (m(g) - m(h)) == gdd / gd - 2 * gd / (g - h)
        n += 1
    # the second family, tan F = lam tan(theta): a primitive of lam F'^2, in T = tan(theta)
    for lam, big in ((Fr(1, 2), Fr(3, 4)), (Fr(2), Fr(-5, 3)), (Fr(5, 4), Fr(7))):
        slope = lam * (1 + big ** 2) / (1 + lam ** 2 * big ** 2)
        arctan_part = (lam ** 2 + 1) / 2 * lam / (1 + lam ** 2 * big ** 2)
        other = lam * (lam ** 2 - 1) / 2 * (1 - lam ** 2 * big ** 2) / (1 + lam ** 2 * big ** 2) ** 2
        assert (arctan_part + other) * (1 + big ** 2) == lam * slope ** 2        # dilation_primitive
        # over a full turn the arctangent grows by 2 pi: the energy is this multiple of pi
        assert ((lam ** 2 + 1) / lam - 2) / 8 == (lam + 1 / lam - 2) / 8
        n += 1
    print(f"4. {n} exact cases: the condition on nu, the four jumps, a map of constant Schwarzian")
    print("   under a linear fractional map, and the primitive for the second family")


def main():
    no_interaction()
    exchange()
    frames()
    energy()
    print("PASS")


if __name__ == "__main__":
    main()
