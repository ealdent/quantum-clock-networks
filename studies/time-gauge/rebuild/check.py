#!/usr/bin/env python3
"""Exact checks behind the attempt to rebuild the reading from pairs of regions.

Rational arithmetic throughout.

1. What every arrangement obeys. Random points of a line in order: the
   cross ratios of two regions and of the two gaps between them add to one,
   what a cross ratio leaves of one multiplies when a region is glued from
   two, and a linear fractional map changes nothing.
2. Rebuilding. Six points give thirty pairs of regions. Three of the
   thirty cross ratios place the points, with three points put at 0, 1 and
   infinity, and the other twenty-seven then come out as they were. A
   change to one of the twenty-seven is seen, and a change to one of the
   three spoils the nineteen others that use the point it moves.
3. Three readings of one diamond. The rays, the wedges, and four pairs of
   pieces with the cuts anywhere, give the same odds b².
4. Liouville's equation, by exact first derivatives in each variable. The
   kernel of a relabelled lowest state solves it on a line for polynomial
   and rational labels, and so does the kernel of the circle. With quanta
   in one mode it is missed: the amount at the opposite point, the amount
   to first order in the quanta at any separation, and a squeezed mode.
"""
from fractions import Fraction as Fr
from itertools import combinations
import random

random.seed(20261226)


# --------------------------------------------------------------- cross ratios
def cr(p, q, r, t):
    return (q - p) * (t - r) / ((r - p) * (t - q))


def det(u, v):
    return u[0] * v[1] - u[1] * v[0]


def cr_points(x, idx):
    """Cross ratio of points given as pairs, so that one of them can be at infinity."""
    a, b, c, d = (x[i] for i in idx)
    return det(a, b) * det(c, d) / (det(a, c) * det(b, d))


def ordered(n):
    pts = set()
    while len(pts) < n:
        pts.add(Fr(random.randint(-400, 400), random.randint(1, 40)))
    return sorted(pts)


def thirty():
    out = []
    for i, j, k, m in combinations(range(6), 4):
        out += [(i, j, k, m), (j, k, m, i)]
    return out


def rebuild(eta):
    x = [(Fr(0), Fr(1)), (Fr(1), Fr(1)), (Fr(1), Fr(0))]
    for j in (3, 4, 5):
        x.append((1 - 1 / eta[(0, 1, 2, j)], Fr(1)))
    return x


def arrangements():
    trials = 300
    for _ in range(trials):
        p, q, r, t, u = ordered(5)
        assert cr(p, q, r, t) + cr(q, r, t, p) == 1
        assert cr(p, q, r, t) == cr(r, t, p, q)
        assert 0 < cr(p, q, r, t) < 1
        assert 1 - cr(p, q, r, u) == (1 - cr(p, q, r, t)) * (1 - cr(p, q, t, u))
        a, b, c, d = (Fr(random.randint(-9, 9)) for _ in range(4))
        if a * d - b * c == 0 or any(c * z + d == 0 for z in (p, q, r, t)):
            continue
        img = [(a * z + b) / (c * z + d) for z in (p, q, r, t)]
        assert cr(*img) == cr(p, q, r, t)
    print(f"1. {trials} arrangements: complement, order of naming, gluing, linear fractional maps")

    pairs = thirty()
    assert len(pairs) == len(set(pairs)) == 30
    keys = [(0, 1, 2, 3), (0, 1, 2, 4), (0, 1, 2, 5)]
    rest = [idx for idx in pairs if idx not in keys]
    spoiled = []
    cases = 100
    for _ in range(cases):
        pts = [(z, Fr(1)) for z in ordered(6)]
        eta = {idx: cr_points(pts, idx) for idx in pairs}
        assert all(0 < v < 1 for v in eta.values())
        x = rebuild(eta)
        assert all(cr_points(x, idx) == eta[idx] for idx in pairs)
        # a change to one of the twenty-seven
        idx = random.choice(rest)
        bad = dict(eta)
        bad[idx] = eta[idx] * Fr(101, 100)
        y = rebuild(bad)
        assert [i for i in rest if cr_points(y, i) != bad[i]] == [idx]
        # a change to one of the three
        idx = random.choice(keys)
        bad = dict(eta)
        bad[idx] = eta[idx] * Fr(101, 100)
        y = rebuild(bad)
        spoiled.append(sum(cr_points(y, i) != bad[i] for i in rest))
    assert min(spoiled) == max(spoiled) == 19
    print(f"2. {cases} sets of six points: 3 cross ratios place them and the other 27 agree")
    print("   one of the 27 changed by a hundredth: that pair alone disagrees")
    print("   one of the 3 changed by a hundredth: the 19 other pairs that use the moved point "
          "disagree")


# ------------------------------------------------------------- the diamond
def far(u1, u2, v1, v2):
    return (1 + u1 * v2) * (1 + u2 * v1) / ((1 + u1 * v1) * (1 + u2 * v2))


def diamond():
    cases = 200
    for _ in range(cases):
        b = Fr(random.randint(1, 60), random.randint(1, 30))
        q = Fr(random.randint(1, 49), 50)
        p = Fr(random.randint(1, 49), 50)
        # the right ray is (0, b); the left ray is the points -1 / v for v in (0, b)
        right = [(Fr(0), Fr(1)), (b * q, Fr(1)), (b, Fr(1))]
        left = [(Fr(-1), Fr(0)), (Fr(-1), b * p), (Fr(-1), b)]         # v = 0, b p, b
        x = left + right
        rays = cr_points(x, (0, 2, 3, 5))
        wedges = cr_points(x, (2, 3, 5, 0))
        assert rays == b * b / (1 + b * b) and rays + wedges == 1
        assert rays / (1 - rays) == (1 - wedges) / wedges == b * b
        us, vs = [Fr(0), b * q, b], [Fr(0), b * p, b]
        left_over = Fr(1)
        for i in range(2):
            for j in range(2):
                piece = cr_points(x, (j, j + 1, 3 + i, 4 + i))
                assert 1 - piece == far(us[i], us[i + 1], vs[j], vs[j + 1])
                left_over *= 1 - piece
        assert left_over == 1 / (1 + b * b) and 1 / left_over - 1 == b * b
        t = Fr(random.randint(1, 40), random.randint(41, 90))          # tan of half the angle
        assert cr(-t, t, 1 / t, -1 / t) == (2 * t / (1 + t * t)) ** 2
        assert cr(t, 1 / t, -1 / t, -t) == ((1 - t * t) / (1 + t * t)) ** 2
    print(f"3. {cases} diamonds: rays, wedges and four pairs of pieces all give the odds b^2,")
    print("   wherever the two cuts are")


# ---------------------------------------------- first derivatives, exactly
class Jet:
    """A number with a first-order part in each of a few variables. Squares of the parts vanish."""

    def __init__(self, c):
        self.c = {m: Fr(v) for m, v in c.items() if v != 0}

    @staticmethod
    def lift(v):
        return v if isinstance(v, Jet) else Jet({0: v})

    def __add__(self, o):
        o = Jet.lift(o)
        out = dict(self.c)
        for m, v in o.c.items():
            out[m] = out.get(m, 0) + v
        return Jet(out)

    __radd__ = __add__

    def __neg__(self):
        return Jet({m: -v for m, v in self.c.items()})

    def __sub__(self, o):
        return self + (-Jet.lift(o))

    def __rsub__(self, o):
        return Jet.lift(o) - self

    def __mul__(self, o):
        o = Jet.lift(o)
        out = {}
        for m, v in self.c.items():
            for n, u in o.c.items():
                if m & n == 0:
                    out[m | n] = out.get(m | n, 0) + v * u
        return Jet(out)

    __rmul__ = __mul__

    def part(self, m):
        return self.c.get(m, Fr(0))

    def small(self):
        return Jet({m: v for m, v in self.c.items() if m})

    def inverse(self):
        k0 = self.part(0)
        step = self.small() * (-1 / k0)
        out, power = Jet({0: 1}), Jet({0: 1})
        for _ in range(3):
            power = power * step
            out = out + power
        return out * (1 / k0)

    def __truediv__(self, o):
        return self * Jet.lift(o).inverse()

    def __rtruediv__(self, o):
        return Jet.lift(o) * self.inverse()

    def log_parts(self):
        """The logarithm without its constant term."""
        step = self.small() * (1 / self.part(0))
        out, power = Jet({}), Jet({0: 1})
        for j in range(1, 4):
            power = power * step
            out = out + power * Fr((-1) ** (j + 1), j)
        return out


DX, DY, DN = 1, 2, 4


def line_left_over(f, f1, f2, x, y):
    """Mixed derivative of log k plus 2k for k = f'(x) f'(y) / (f(x) - f(y))^2."""
    fx, fy = Jet({0: f(x), DX: f1(x)}), Jet({0: f(y), DY: f1(y)})
    gx, gy = Jet({0: f1(x), DX: f2(x)}), Jet({0: f1(y), DY: f2(y)})
    k = gx * gy / ((fx - fy) * (fx - fy))
    return k.log_parts().part(DX | DY) + 2 * k.part(0)


def circle(big_x, big_y):
    """Cosines and sines of two angles from the tangents of their halves, with first-order parts."""
    xj, yj = Jet({0: big_x, DX: 1}), Jet({0: big_y, DY: 1})
    cx, sx = (1 - xj * xj) / (1 + xj * xj), 2 * xj / (1 + xj * xj)
    cy, sy = (1 - yj * yj) / (1 + yj * yj), 2 * yj / (1 + yj * yj)
    scale = (1 + big_x ** 2) * (1 + big_y ** 2) / 4          # d/dx = (1 + X^2) / 2 d/dX
    return cx * cy + sx * sy, cx * cy - sx * sy, scale


def circle_left_over(big_x, big_y, quanta, pairing=0, mode=1):
    """For the circle with quanta and pairing in one mode; also its first-order part in the quanta."""
    diff, total, scale = circle(big_x, big_y)
    k = 1 / (2 * (1 - diff))
    if mode == 2:
        diff, total = 2 * diff * diff - 1, 2 * total * total - 1
    k = k - 2 * mode * (Jet({0: quanta, DN: 1}) * diff - pairing * total)
    sign = 1 if k.part(0) > 0 else -1
    logs = k.log_parts()
    value = scale * logs.part(DX | DY) + 2 * sign * k.part(0)
    slope = scale * logs.part(DX | DY | DN) + 2 * sign * k.part(DN)
    return value, slope, diff.part(0)


def liouville():
    labels = [(lambda z: z + z ** 3, lambda z: 1 + 3 * z * z, lambda z: 6 * z),
              (lambda z: z + z ** 5 / 5 + 2 * z ** 3, lambda z: 1 + z ** 4 + 6 * z * z,
               lambda z: 4 * z ** 3 + 12 * z),
              (lambda z: z / (1 + z * z + z), lambda z: (1 - z * z) / (1 + z * z + z) ** 2,
               lambda z: (-2 * z * (1 + z * z + z) - 2 * (1 - z * z) * (2 * z + 1))
               / (1 + z * z + z) ** 3)]
    n = 0
    for f, f1, f2 in labels:
        for _ in range(40):
            x, y = Fr(random.randint(-30, 30), 37), Fr(random.randint(-30, 30), 41)
            if f(x) == f(y) or f1(x) == 0 or f1(y) == 0:
                continue
            assert line_left_over(f, f1, f2, x, y) == 0
            n += 1
    for _ in range(60):
        bx, by = Fr(random.randint(-50, 50), 17), Fr(random.randint(-50, 50), 19)
        if bx == by:
            continue
        value, slope, cos_t = circle_left_over(bx, by, Fr(0))
        assert value == 0
        assert slope == 8 * ((2 * cos_t * cos_t - 1) - cos_t)
        n += 1
    print(f"4. {n} exact cases: relabelled kernels of a line and the kernel of the circle "
          "leave nothing over")
    print("   to first order in the quanta N of mode 1 the circle leaves 8 N (cos 2t - cos t)")
    for quanta in (Fr(1, 100), Fr(1, 2), Fr(3)):
        value, _, cos_t = circle_left_over(Fr(-1), Fr(1), quanta)     # angles -pi/2 and pi/2
        assert cos_t == -1
        assert value == 16 * quanta * (1 + 2 * quanta) / (1 + 8 * quanta) != 0
    print("   at the opposite point, N quanta in mode 1 leave 16 N (1 + 2N) / (1 + 8N)")
    missed = 0
    for mode in (1, 2):
        for _ in range(40):
            bx, by = Fr(random.randint(-50, 50), 17), Fr(random.randint(-50, 50), 19)
            if bx == by:
                continue
            # a pure squeezed mode: M^2 = N (N + 1), here N = 1/3 and M = -2/3
            value, _, _ = circle_left_over(bx, by, Fr(1, 3), Fr(-2, 3), mode)
            missed += value != 0
            assert value != 0
    print(f"   a squeezed mode, 1/3 of a quantum with pairing -2/3: something left over at "
          f"all {missed} points tried")


def main():
    arrangements()
    diamond()
    liouville()
    print("PASS")


if __name__ == "__main__":
    main()
