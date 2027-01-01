#!/usr/bin/env python3
"""Exact checks behind the test that separates entanglement from the dilaton.

Rational arithmetic throughout. Polynomials are lists of fractions, lowest
power first, and a rational function is a pair of them.

1. A wave: adding a number to each observable leaves every covariance alone
   and adds its square to the mean square.
2. Point splitting: for a polynomial relabelling the difference of the two
   kernels at coincident points is one sixth of the Schwarzian.
3. The Schwarzian: none for a linear fractional map, the chain rule, one
   half for the tangent of half the angle.
4. The entropy of an interval moved at one end gives the energy.
5. The family with the same energy everywhere: its derivatives, the zero of
   its energy at the centre of each ray, that it is a relabelling, and that
   the wave filling the gap is real at every angle (Sturm sequences).
6. The family that offsets the reading: its energy and the offset.
7. Added energy raises the dilaton between fixed end values.
"""
from fractions import Fraction as Fr
import random

random.seed(20261225)


# ------------------------------------------------------------- polynomials
def trim(p):
    p = list(p)
    while p and p[-1] == 0:
        p.pop()
    return p


def padd(a, b):
    n = max(len(a), len(b))
    return trim([(a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0) for i in range(n)])


def pscale(a, c):
    return trim([c * x for x in a])


def pmul(a, b):
    if not a or not b:
        return []
    out = [Fr(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return trim(out)


def pder(a):
    return trim([k * a[k] for k in range(1, len(a))])


def pint(a):
    return [Fr(0)] + [Fr(x) / (k + 1) for k, x in enumerate(a)]


def pev(a, x):
    tot = Fr(0)
    for c in reversed(a):
        tot = tot * x + c
    return tot


def pdivmod(a, b):
    a, q = trim(a), []
    b = trim(b)
    q = [Fr(0)] * max(len(a) - len(b) + 1, 0)
    while len(a) >= len(b):
        c = a[-1] / b[-1]
        k = len(a) - len(b)
        q[k] = c
        a = trim([a[i] - (c * b[i - k] if i >= k else 0) for i in range(len(a) - 1)] + [Fr(0)])
    return trim(q), a


def pcompose(a, b):
    out = []
    for c in reversed(a):
        out = padd(pmul(out, b), [Fr(c)])
    return out


def real_roots(p):
    """Number of distinct real roots, by Sturm's theorem."""
    chain = [trim(p), pder(p)]
    while chain[-1]:
        chain.append(pscale(pdivmod(chain[-2], chain[-1])[1], -1))
    chain.pop()

    def changes(at_plus):
        signs = []
        for c in chain:
            lead = c[-1] if at_plus or (len(c) - 1) % 2 == 0 else -c[-1]
            signs.append(lead > 0)
        return sum(1 for x, y in zip(signs, signs[1:]) if x != y)
    return changes(False) - changes(True)


# ------------------------------------------------------ rational functions
class R:
    def __init__(self, num, den=(1,)):
        self.n, self.d = trim([Fr(x) for x in num]), trim([Fr(x) for x in den])
        assert self.d

    def __add__(self, o):
        o = o if isinstance(o, R) else R([o])
        return R(padd(pmul(self.n, o.d), pmul(o.n, self.d)), pmul(self.d, o.d))

    __radd__ = __add__

    def __neg__(self):
        return R(pscale(self.n, -1), self.d)

    def __sub__(self, o):
        return self + (-(o if isinstance(o, R) else R([o])))

    def __rsub__(self, o):
        return R([o]) - self

    def __mul__(self, o):
        o = o if isinstance(o, R) else R([o])
        return R(pmul(self.n, o.n), pmul(self.d, o.d))

    __rmul__ = __mul__

    def __truediv__(self, o):
        o = o if isinstance(o, R) else R([o])
        return R(pmul(self.n, o.d), pmul(self.d, o.n))

    def __eq__(self, o):
        o = o if isinstance(o, R) else R([o])
        return pmul(self.n, o.d) == pmul(o.n, self.d)

    def der(self):
        return R(padd(pmul(pder(self.n), self.d), pscale(pmul(self.n, pder(self.d)), -1)),
                 pmul(self.d, self.d))

    def at(self, x):
        return pev(self.n, x) / pev(self.d, x)


def sch(f1, f2, f3):
    return f3 / f1 - Fr(3, 2) * (f2 / f1) * (f2 / f1)


def excess(f1, f2, f3):
    return (Fr(1, 2) - Fr(1, 2) * f1 * f1 - sch(f1, f2, f3)) * Fr(1, 12)


def rnd(lo=-5, hi=5, nonzero=False):
    while True:
        v = Fr(random.randint(lo * 6, hi * 6), random.randint(1, 6))
        if v or not nonzero:
            return v


# ------------------------------------------------------------------ 1. wave
def matmul(a, b):
    n = len(a)
    return [[sum(a[i][k] * b[k][j] for k in range(n)) for j in range(n)] for i in range(n)]


def wave():
    n, count = 4, 0
    for _ in range(40):
        m = [[rnd() for _ in range(n)] for _ in range(n)]
        rho = matmul([list(r) for r in zip(*m)], m)
        tr = sum(rho[i][i] for i in range(n))
        if not tr:
            continue
        mean = lambda a: sum(rho[i][j] * a[j][i] for i in range(n) for j in range(n)) / tr
        sym = lambda: (lambda s: [[s[min(i, j)][max(i, j)] for j in range(n)] for i in range(n)])(
            [[rnd() for _ in range(n)] for _ in range(n)])
        x, y, c, d = sym(), sym(), rnd(), rnd()
        shift = lambda a, k: [[a[i][j] + (k if i == j else 0) for j in range(n)] for i in range(n)]
        cov = lambda a, b: mean(matmul(a, b)) - mean(a) * mean(b)
        assert cov(shift(x, c), shift(y, d)) == cov(x, y)
        assert mean(matmul(shift(x, c), shift(x, c))) == mean(matmul(x, x)) + 2 * c * mean(x) + c * c
        count += 1
    print(f"1. a shift leaves the covariance alone and adds its square: {count} states of two "
          "qubits with non-commuting observables")


# -------------------------------------------------------------- 2. splitting
def taylor(f, x):
    """Coefficients in h of f(x + h)."""
    out, g, fact = [], list(f), 1
    k = 0
    while g:
        out.append(pev(g, x) / fact)
        g = pder(g)
        k += 1
        fact *= k
    return out


def splitting():
    count = 0
    while count < 60:
        deg = random.randint(3, 7)
        f = [rnd() for _ in range(deg)] + [rnd(nonzero=True)]
        x = rnd()
        g = taylor(f, x)
        if g[1] == 0:
            continue
        slope = pder(g)                       # f'(x + h)
        quot = g[1:]                          # (f(x + h) - f(x)) / h
        num = padd(pscale(slope, g[1]), pscale(pmul(quot, quot), -1))
        num += [Fr(0)] * 3
        assert num[0] == 0 and num[1] == 0
        f1, f2, f3 = g[1], 2 * g[2], 6 * g[3]
        assert num[2] / (f1 * f1) == sch(f1, f2, f3) / 6
        count += 1
    print(f"2. point splitting gives one sixth of the Schwarzian: {count} polynomials of degree "
          "3 to 7, all orders kept")


# ------------------------------------------------------------- 3. Schwarzian
def jets(r):
    a = r.der()
    b = a.der()
    return a, b, b.der()


def schwarzian():
    count = 0
    while count < 40:
        al, be, ga, de = rnd(), rnd(), rnd(), rnd()
        if al * de - be * ga == 0:
            continue
        mob = R([be, al], [de, ga])
        assert sch(*jets(mob)) == 0
        f = [rnd() for _ in range(3)] + [rnd(nonzero=True)]
        g = [rnd() for _ in range(3)] + [rnd(nonzero=True)]
        # a linear fractional map after f changes nothing
        after = R(padd(pscale(f, al), [be]), padd(pscale(f, ga), [de]))
        assert sch(*jets(after)) == sch(*jets(R(f)))
        # the chain rule, with g after f
        x = rnd()
        fx = pev(f, x)
        gj = [pev(p, fx) for p in (pder(g), pder(pder(g)), pder(pder(pder(g))))]
        fj = [pev(p, x) for p in (pder(f), pder(pder(f)), pder(pder(pder(f))))]
        comp = pcompose(g, f)
        cj = [pev(p, x) for p in (pder(comp), pder(pder(comp)), pder(pder(pder(comp))))]
        if 0 in (gj[0], fj[0]):
            continue
        assert sch(*cj) == sch(*gj) * fj[0] ** 2 + sch(*fj)
        count += 1
    # the tangent of half the angle, with t that tangent and d/dx = (1 + t^2)/2 d/dt
    step = lambda r: r.der() * R([Fr(1, 2), 0, Fr(1, 2)])
    t = R([0, 1])
    f1 = step(t)
    f2 = step(f1)
    f3 = step(f2)
    assert f1 == R([Fr(1, 2), 0, Fr(1, 2)]) and f2 == R([0, Fr(1, 2), 0, Fr(1, 2)])
    assert f3 == R(pmul([1, 0, 1], [1, 0, 3])) * Fr(1, 4)
    assert sch(f1, f2, f3) == Fr(1, 2)
    print(f"3. the Schwarzian: zero on linear fractional maps, unchanged by one applied after, "
          f"the chain rule ({count} cases), one half for the tangent of half the angle")


# --------------------------------------------------------------- 4. entropy
def entropy():
    count = 0
    while count < 25:
        al, be, ga, de = rnd(), rnd(), rnd(), rnd()
        cubic = [rnd() for _ in range(3)] + [rnd(nonzero=True)]
        if al * de - be * ga == 0:
            continue
        f = R(padd(pscale(cubic, al), [be]), padd(pscale(cubic, ga), [de]))
        v = rnd()
        if pev(f.d, v) == 0:
            continue
        f1, f2, f3 = jets(f)
        first = 2 * f1 / (f - f.at(v)) - f2 / f1          # derivative of the logarithm
        second = first.der()
        assert second + first * first * Fr(1, 2) == -sch(f1, f2, f3)
        s1, s2 = first * Fr(1, 12), second * Fr(1, 12)
        assert (Fr(1, 2) - sch(f1, f2, f3)) * Fr(1, 12) == Fr(1, 24) + s2 + 6 * s1 * s1
        count += 1
    print(f"4. energy = 1/24 + S'' + 6 S'^2 for the entropy of an interval moved at one end: "
          f"{count} rational relabellings, as identities of rational functions")


# ------------------------------------------------------------ 5. same energy
ONE = R([1, 0, 1])                       # 1 + t^2, with t the tangent of the angle
turn = lambda r: r.der() * ONE           # derivative in the angle


def tuned(p):
    b = (p - 1) * (p * p + p - 8) / 96
    return (p - 1) / 2 - 2 * b, b


def same_energy():
    t = R([0, 1])
    c2, s2 = R([1, 0, -1]) / ONE, R([0, 2]) / ONE
    c4, s4 = 2 * c2 * c2 - 1, 2 * s2 * c2
    amp = Fr(1)
    rows = []
    for p in (Fr(4, 5), Fr(9, 10), Fr(11, 10), Fr(6, 5), Fr(13, 10)):
        a, b = tuned(p)
        f1 = 1 + 2 * a * c2 + 4 * b * c4
        f2, f3 = turn(f1), turn(turn(f1))
        assert f2 == -4 * a * s2 - 16 * b * s4 and f3 == -8 * a * c2 - 64 * b * c4
        assert f1.at(0) == p
        # a relabelling: the slope is positive at every angle
        assert real_roots(f1.n) == 0 and real_roots(f1.d) == 0 and f1.at(0) > 0
        assert 1 - 2 * a + 4 * b > 0                              # the slope at a right angle
        e = excess(f1, f2, f3)
        assert e.at(0) == 0 and all(e.at(x) == e.at(-x) for x in (Fr(1, 3), Fr(2), Fr(7, 5)))
        # e / sin^2 = e (1 + t^2) / t^2 is regular at the centre
        quot, rem = pdivmod(pmul(e.n, [1, 0, 1]), [0, 0, 1])
        assert rem == []
        assert real_roots(e.d) == 0 and pev(e.d, 0) > 0
        gap = padd(pscale(e.d, amp * amp), pscale(quot, -2))     # numerator of A^2 - 2 e / sin^2
        assert real_roots(gap) == 0 and pev(gap, 0) > 0
        assert len(gap) == len(e.d) and gap[-1] / e.d[-1] > 0     # and at a right angle
        wave_sq = (t * t / ONE) * R(gap, e.d)                      # the square of the wave
        assert e + wave_sq * Fr(1, 2) == amp * amp * (t * t / ONE) * Fr(1, 2)
        rows.append((p, a, b))
    print("5. the family with the same energy A^2 sin^2 / 2 at every angle, A = 1:")
    for p, a, b in rows:
        print(f"   p = {str(p):<6} a = {str(a):<12} b = {str(b)}")
    print("   slope positive, energy zero at the centre of each ray, wave real at every angle")


# ----------------------------------------------------------------- 6. offset
def offsets():
    count = 0
    for lam in (Fr(1, 2), Fr(4, 5), Fr(5, 4), Fr(2), Fr(7, 3)):
        f1 = lam * ONE / R([1, 0, lam * lam])
        f2, f3 = turn(f1), turn(turn(f1))
        den = R([1, 0, lam * lam])
        t = R([0, 1])
        assert f2 == 2 * lam * (1 - lam * lam) * t * ONE / (den * den)
        assert f3 == (2 * lam * (1 - lam * lam) * ONE
                      * (R([1, 0, 3]) * den - 4 * lam * lam * t * t * ONE) / (den * den * den))
        assert excess(f1, f2, f3) == (f1 * f1 - 1) * Fr(1, 8)
        assert f1.at(0) == lam and real_roots(f1.n) == 0
        for u in (Fr(1, 3), Fr(1), Fr(5, 2)):          # u = tan sigma = exp s
            eta, moved = u * u / (1 + u * u), (lam * u) ** 2 / (1 + (lam * u) ** 2)
            assert moved / (1 - moved) == lam * lam * eta / (1 - eta)
            count += 1
    print(f"6. multiplying the tangent of the angle by lam: energy (slope^2 - 1)/8, odds of the "
          f"cross ratio times lam^2 ({count} cases)")


# ---------------------------------------------------------------- 7. dilaton
def dilaton():
    count = 0
    sources = [[1], [0, 1], [0, 0, 1, -2, 1], [Fr(1, 2), -1, 1], [2, -3, 0, 4]]
    for src in sources:
        src = [Fr(x) for x in src]
        assert all(pev(src, Fr(k, 50)) >= 0 for k in range(51))
        low = pint(pmul([0, 1], src))                 # integral of x T from 0
        high = pint(pmul([1, -1], src))               # integral of (1 - x) T from 0
        resp = padd(pmul([1, -1], low), pmul([0, 1], padd([pev(high, 1)], pscale(high, -1))))
        assert pev(resp, 0) == 0 and pev(resp, 1) == 0
        assert pder(pder(resp)) == pscale(src, -1)
        assert all(pev(resp, Fr(k, 50)) > 0 for k in range(1, 50))
        assert pev(pder(resp), 1) == -pev(low, 1) and pev(pder(resp), 0) == pev(high, 1)
        count += 1
    print(f"7. energy that is nowhere negative raises the dilaton between fixed end values and "
          f"lowers the corner slope by the integral of q T: {count} polynomial sources")


if __name__ == "__main__":
    wave()
    splitting()
    schwarzian()
    entropy()
    same_energy()
    offsets()
    dilaton()
    print("PASS")
