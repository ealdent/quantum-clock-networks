#!/usr/bin/env python3
"""Independent check of the pair whose own energy curves the spacetime, with exact fractions.

Nothing here is taken from the Lean files. The matrices, the curvature and the expanding universe are written out again."""
import random
from fractions import Fraction as Q
from itertools import product

random.seed(7)
ETA = (1, -1, -1, -1)
R4 = range(4)


class C:
    """Complex numbers with exact parts."""
    __slots__ = ("re", "im")
    def __init__(self, re=0, im=0): self.re, self.im = Q(re), Q(im)
    def __add__(self, o): o = c(o); return C(self.re + o.re, self.im + o.im)
    __radd__ = __add__
    def __neg__(self): return C(-self.re, -self.im)
    def __sub__(self, o): return self + -c(o)
    def __rsub__(self, o): return c(o) - self
    def __mul__(self, o): o = c(o); return C(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
    __rmul__ = __mul__
    def __eq__(self, o): o = c(o); return self.re == o.re and self.im == o.im
    def conj(self): return C(self.re, -self.im)
    def __repr__(self): return f"({self.re}+{self.im}i)"


def c(x): return x if isinstance(x, C) else C(x)
def rnd(): return Q(random.randint(-9, 9), random.randint(1, 5))
def rc(): return C(rnd(), rnd())
I = C(0, 1)
ONE = [[C(1), C(0)], [C(0), C(1)]]
SIGMA = [ONE, [[C(0), C(1)], [C(1), C(0)]], [[C(0), -I], [I, C(0)]], [[C(1), C(0)], [C(0), C(-1)]]]
REV = [SIGMA[0]] + [[[-x for x in row] for row in SIGMA[i]] for i in (1, 2, 3)]


def mm(a, b): return [[sum((a[i][k] * b[k][j] for k in (0, 1)), C()) for j in (0, 1)] for i in (0, 1)]
def mv(a, v): return [a[i][0] * v[0] + a[i][1] * v[1] for i in (0, 1)]
def add(*vs): return [sum((v[i] for v in vs), C()) for i in (0, 1)]
def times(k, v): return [c(k) * x for x in v]
def dot(a, b): return a[0].conj() * b[0] + a[1].conj() * b[1]


def curvature():
    """Random numbers with all the symmetries of a curvature: products of symmetric matrices."""
    r = {}
    parts = []
    for _ in range(4):
        h, k = [[[0] * 4 for _ in R4] for _ in (0, 1)]
        for m in (h, k):
            for i in R4:
                for j in range(i + 1): m[i][j] = m[j][i] = rnd()
        parts.append((h, k))
    for i, j, a, b in product(R4, repeat=4):
        r[i, j, a, b] = sum(h[i][a] * k[j][b] + h[j][b] * k[i][a] - h[i][b] * k[j][a] - h[j][a] * k[i][b] for h, k in parts)
    return r


def check_curvature():
    """The curvature turns each part, and only Ricci's numbers and the total survive in the constraint."""
    for s, t in ((REV, SIGMA), (SIGMA, REV)):
        r = curvature()
        assert all(r[i, j, k, m] + r[j, k, i, m] + r[k, i, j, m] == 0 for i, j, k, m in product(R4, repeat=4))
        ricci = [[sum(ETA[i] * r[i, j, i, m] for i in R4) for m in R4] for j in R4]
        total = sum(ETA[j] * ricci[j][j] for j in R4)
        phi = [rc(), rc()]
        spin = {(k, m): times(Q(-1, 4), add(mv(mm(t[k], s[m]), phi), times(-1, mv(mm(t[m], s[k]), phi)))) for k, m in product(R4, repeat=2)}
        def com(i, j): return add(*(times(Q(ETA[k] * ETA[m], 2) * r[i, j, k, m], spin[k, m]) for k, m in product(R4, repeat=2)))
        for a in R4:
            left = add(*(times(ETA[b], mv(s[b], com(b, a))) for b in R4))
            right = times(Q(-1, 2), add(*(times(ETA[k] * ricci[a][k], mv(s[k], phi)) for k in R4)))
            assert left == right
        second = times(Q(1, 2), add(*(times(ETA[a] * ETA[b], mv(mm(t[a], s[b]), com(a, b))) for a, b in product(R4, repeat=2))))
        assert second == times(Q(1, 4) * total, phi)
    return 2 * 5


def pair(H, m, f, g, chi):
    """Values and changes of a pair at rest in a flat universe with the rate of expansion H.

    In the frame at rest the change along time is that of the amplitudes, and the change along an axis of space is the turn
    H/2 that the expansion gives to a state."""
    om, pi = times(f, chi), times(g, chi)
    df, dg = -Q(3, 2) * H * f + m * g, -Q(3, 2) * H * g - m * f
    dom = [times(df, chi)] + [times(Q(1, 2) * H, mv(SIGMA[i], om)) for i in (1, 2, 3)]
    dpi = [times(dg, chi)] + [times(-Q(1, 2) * H, mv(SIGMA[i], pi)) for i in (1, 2, 3)]
    return om, pi, dom, dpi


def load(om, pi, dom, dpi):
    def j(s, v, dv, b, a):
        x = dot(v, mv(s[b], dv[a]))
        return x - x.conj()
    return [[C(0, Q(1, 4)) * (j(REV, om, dom, b, a) + j(REV, om, dom, a, b) + j(SIGMA, pi, dpi, b, a) + j(SIGMA, pi, dpi, a, b)) for b in R4] for a in R4]


def check_universe():
    n = 0
    for _ in range(40):
        H, m, A, B = abs(rnd()) + 1, abs(rnd()) + 1, rnd(), rnd()
        co, si = Q(3, 5), Q(4, 5)
        f, g = H * (A * co + I * (B * si)), H * (A * si - I * (B * co))
        chi = [rc(), rc()]
        size = (dot(chi, chi)).re
        om, pi, dom, dpi = pair(H, m, f, g, chi)
        # the constraint holds: the sum over the four directions gives m and -m
        assert add(*(times(ETA[k], mv(REV[k], dom[k])) for k in R4)) == times(m, pi)
        assert add(*(times(ETA[k], mv(SIGMA[k], dpi[k])) for k in R4)) == times(-m, om)
        T = load(om, pi, dom, dpi)
        rho = 2 * m * A * B * size * H * H
        assert all(T[a][b] == (rho if a == b == 0 else 0) for a, b in product(R4, repeat=2))
        # energy against change
        weight = (dot(om, om) + dot(pi, pi)).re
        assert (m * weight) ** 2 == rho ** 2 + (m * (A * A - B * B) * size * H * H) ** 2
        # trace and exchange share the length of the flow
        over = dot(om, pi)
        trace = sum((ETA[a] * T[a][a] for a in R4), C()).re
        exchange = 2 * m * over.re
        assert trace ** 2 + exchange ** 2 == 4 * m * m * (over * over.conj()).re
        # Einstein's equation for a flat universe filled with dust: 3 H^2 = kappa rho
        if rho > 0:
            kappa = 3 * H * H / rho
            assert kappa * 2 * m * A * B * size == 3
            # adding a second allowed state with other numbers breaks it
            A2, B2 = 2 * A, B / 2
            assert kappa * 2 * m * A2 * B2 * size == 3 and kappa * 2 * m * (A + A2) * (B + B2) * size != 3
            n += 1
        # the ratio of the two amplitudes stands still exactly if A^2 = B^2
        df, dg = -Q(3, 2) * H * f + m * g, -Q(3, 2) * H * g - m * f
        assert (f * dg - g * df == 0) == (A * A == B * B)
    return n


def check_growth():
    """The wave for a definite energy, as a power series in the size, and the two rates."""
    for _ in range(20):
        E = rnd()
        # cosh(sqrt(-E) s) and its companion have fractions as coefficients
        a = [Q(0)] * 24
        a[0], a[1] = rnd(), rnd()
        for k in range(22): a[k + 2] = -E * a[k] / ((k + 1) * (k + 2))
        even, odd, fact = [Q(0)] * 24, [Q(0)] * 24, Q(1)
        for k in range(24):
            if k: fact *= k
            (even if k % 2 == 0 else odd)[k] = (-E) ** (k // 2) / fact
        assert all(a[k] == a[0] * even[k] + a[1] * odd[k] for k in range(24))
    n = 0
    for x in range(1, 30):
        for y in range(0, x):
            M, m = Q(x * x + y * y, 2), Q(x * x - y * y, 2)      # sqrt(M+m) = x, sqrt(M-m) = y
            ratio = (x - y) ** 2 * M / m ** 2                    # square of true rate over rate without own energy
            assert 1 < ratio <= 2 and (ratio == 2) == (M == m)
            n += 1
    return n


if __name__ == "__main__":
    print("curvature identities for both parts:", check_curvature())
    print("universes with the pair as the only matter:", check_universe())
    print("rates of swinging compared:", check_growth())
    print("all checks passed")
