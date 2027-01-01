"""A closed universe with a big bang and gravitational waves, in exact arithmetic.

1. The geometry  exp(g - f) (-dT^2 + dX^2) + T^2 exp(-f) dY^2 + exp(f) dZ^2  with a wave f of the free
   equation f_TT + f_T / T = f_XX and g_T = T (f_T^2 + f_X^2) / 2, g_X = T f_T f_X is a solution of
   Einstein's equations without matter. The wave has a part b log T, the same everywhere, and other parts.
   All components of the Ricci tensor are computed from the metric. A geometry with another g is not a
   solution, so the test can fail.
2. On moments that bend in T and X, the rate of g along the moment is the flow that belongs to the clock X,
   and the energy that belongs to the clock T is not negative on moments that are less steep than light.
3. If the wave closes around the space, the change of g after one turn is the total momentum of the wave. It
   does not change in time. So g closes, too, if and only if this number is zero.
4. Another shape of space, a sphere times a circle, has the area sin T sin X with X between two poles. Its
   even waves are b log tan(T/2). For each b there is a solution that is smooth at both poles. But if b is
   not 2 or -2, its geometry has no finite value on the light that leaves the poles at the big bang. So in
   this shape another condition is left for the wave. It is the matching condition of Gowdy (1974).
"""
from fractions import Fraction as F
from itertools import product
import random

random.seed(7)


# polynomials in (T, X): {(i, j): coefficient}
def add(p, q, c=1):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, F(0)) + c * v
    return {k: v for k, v in r.items() if v}


def mul(p, q, top=None):
    r = {}
    for (a, b), v in p.items():
        for (c, d), w in q.items():
            if top is None or a + b + c + d <= top:
                r[a + c, b + d] = r.get((a + c, b + d), F(0)) + v * w
    return {k: v for k, v in r.items() if v}


def diff(p, i):
    r = {}
    for k, v in p.items():
        if k[i]:
            l = list(k)
            l[i] -= 1
            r[tuple(l)] = v * k[i]
    return r


def val(p, T, X):
    return sum((v * T**a * X**b for (a, b), v in p.items()), F(0))


TT = {(1, 0): F(1)}


def wave(n):
    """The polynomial wave that is X^n at the big bang."""
    p, a = {}, F(1)
    for j in range(n // 2 + 1):
        p[2 * j, n - 2 * j] = a
        a = a * (n - 2 * j) * (n - 2 * j - 1) / F((2 * j + 2) ** 2)
    return {k: v for k, v in p.items() if v}


def weight(f):
    """g from a wave without the part b log T, zero at the big bang."""
    e = add(mul(diff(f, 0), diff(f, 0)), mul(diff(f, 1), diff(f, 1)))
    gT = {k: v / 2 for k, v in mul(TT, e).items()}
    return {(a + 1, b): v / (a + 1) for (a, b), v in gT.items()}


# Taylor series up to second order around an event, for the Ricci tensor
def around(p, T, X):
    """The series of p, without its constant, which can be removed by a change of units."""
    s = {}
    for (i, j) in product(range(3), range(3)):
        if 0 < i + j <= 2:
            q = p
            for _ in range(i):
                q = diff(q, 0)
            for _ in range(j):
                q = diff(q, 1)
            s[i, j] = val(q, T, X) / (2 if 2 in (i, j) else 1)
    return {k: v for k, v in s.items() if v}


def exp(s):
    return add(add({(0, 0): F(1)}, s), mul(s, s, 2), F(1, 2))


def ricci(metric):
    """The Ricci tensor at the event of a metric diag(metric) that depends on T and X only."""
    n = 4
    inv = []
    for g in metric:
        c = g[0, 0]
        x = {k: -v / c for k, v in g.items() if k != (0, 0)}
        inv.append({k: v / c for k, v in add(add({(0, 0): F(1)}, x), mul(x, x, 2)).items()})
    D = lambda p, i: diff(p, i) if i < 2 else {}
    G = {}
    for a, b, c in product(range(n), repeat=3):
        t = {}
        if a == b:
            t = add(t, D(metric[a], c))
        if a == c:
            t = add(t, D(metric[a], b))
        if b == c:
            t = add(t, D(metric[b], a), -1)
        G[a, b, c] = mul({k: v / 2 for k, v in inv[a].items()}, t, 1)
    at = lambda p: p.get((0, 0), F(0))
    out = {}
    for b, c in product(range(n), repeat=2):
        r = F(0)
        for a in range(n):
            r += at(D(G[a, b, c], a)) - at(D(G[a, b, a], c))
            for d in range(n):
                r += at(G[a, a, d]) * at(G[d, b, c]) - at(G[a, c, d]) * at(G[d, b, a])
        out[b, c] = r
    return out


def log(T):
    """The series of log T, without its constant."""
    return {(1, 0): 1 / T, (2, 0): -1 / (2 * T * T)}


def space(f, g, b, T, X):
    """The metric at (T, X) for the wave b log T + f. Its g is b^2 / 2 log T + b f + g."""
    fs = add(around(f, T, X), log(T), b)
    gs = add(add(around(g, T, X), log(T), b * b / 2), around(f, T, X), b)
    first = exp(add(gs, fs, -1))
    t2 = {(0, 0): T * T, (1, 0): 2 * T, (2, 0): F(1)}
    return [{k: -v for k, v in first.items()}, first, mul(t2, exp({k: -v for k, v in fs.items()}), 2), exp(fs)]


solutions = wrong = moments = 0
for trial in range(12):
    f = {}
    for n in range(1, 6):
        f = add(f, wave(n), F(random.randint(-4, 4), random.randint(1, 5)))
    b = F(random.randint(-6, 6), random.randint(1, 3))
    if trial == 0:
        f = {}
    lhs = mul(TT, add(diff(diff(f, 0), 0), diff(diff(f, 1), 1), -1))
    assert not add(lhs, diff(f, 0)), "the wave equation"
    g = weight(f)
    assert not add(diff(g, 1), mul(TT, mul(diff(f, 0), diff(f, 1))), -1), "the flow of the energy"
    T, X = F(random.randint(1, 9), 5), F(random.randint(-5, 5), 7)
    assert all(v == 0 for v in ricci(space(f, g, b, T, X)).values()), "Einstein's equations"
    solutions += 1
    bad = add(g, {(2, 0): F(1)})
    assert any(v != 0 for v in ricci(space(f, bad, b, T, X)).values())
    wrong += 1
    # bending moments through the event
    fT, fX = val(diff(f, 0), T, X) + b / T, val(diff(f, 1), T, X)
    gT = val(diff(g, 0), T, X) + b * b / (2 * T) + b * val(diff(f, 0), T, X)
    gX = val(diff(g, 1), T, X) + b * val(diff(f, 1), T, X)
    for _ in range(10):
        dX = F(random.randint(1, 9), 4)
        dT = dX * F(random.randint(-9, 9), 10)
        slope = dT * fT + dX * fX
        momentum = T * (dX * fT + dT * fX)
        energy = (momentum**2 / T + T * slope**2) / 2
        flow = slope * momentum
        D = dX**2 - dT**2
        assert (dX * flow - dT * energy) / D == dX * gX + dT * gT, "the constraint of the clock X"
        clock = (dX * energy - dT * flow) / D
        assert clock == dX * gT + dT * gX, "the constraint of the clock T"
        assert clock >= 0
        moments += 1


# Waves that close: the sum over n of A_n(T) cos(n X) + B_n(T) sin(n X). A_n and B_n are made of the two
# solutions J and J log T + S of the equation for the number n, as series in T. L stands for log T.
def series(n, top):
    """J and S up to the power top."""
    J, H = {0: F(1)}, {}
    a, h = F(1), F(0)
    for k in range(1, top // 2 + 1):
        a = -a * n * n / (4 * k * k)
        h += F(1, k)
        J[2 * k], H[2 * k] = a, -a * h
    return J, H


def times(p, q, top):
    r = {}
    for (a, c), v in p.items():
        for (d, e), w in q.items():
            if a + d <= top:
                r[a + d, c + e] = r.get((a + d, c + e), F(0)) + v * w
    return {k: v for k, v in r.items() if v}


def rate(p):
    """T d/dT of a series {(power of T, power of L): coefficient}."""
    r = {}
    for (a, c), v in p.items():
        r[a, c] = r.get((a, c), F(0)) + a * v
        if c:
            r[a, c - 1] = r.get((a, c - 1), F(0)) + c * v
    return {k: v for k, v in r.items() if v}


top, closing, open_ = 16, 0, 0
for trial in range(20):
    total, expected = {}, F(0)
    modes = [1, 2, 3]
    c = {n: [F(random.randint(-5, 5), random.randint(1, 4)) for _ in range(4)] for n in modes}
    if trial % 2:  # choose the last number so that the total momentum is zero
        c[3][0] = c[3][0] or F(1)
        rest = sum(n * (c[n][1] * c[n][2] - c[n][0] * c[n][3]) for n in (1, 2))
        c[3][3] = (rest / 3 + c[3][1] * c[3][2]) / c[3][0]
    for n in modes:
        J, H = series(n, top)
        one = {(k, 0): v for k, v in J.items()}
        two = add({(k, 1): v for k, v in J.items()}, {(k, 0): v for k, v in H.items()})
        for w in (one, two):  # (T d/dT)^2 w = -n^2 T^2 w
            left = add(rate(rate(w)), {(a + 2, e): -n * n * v for (a, e), v in w.items()}, -1)
            assert all(a > top for (a, _) in left), "the equation of the waves"
        A = add(add({}, one, c[n][0]), two, c[n][1])
        B = add(add({}, one, c[n][2]), two, c[n][3])
        # T f_T f_X once around the space, divided by pi
        total = add(total, add(times(rate(A), B, top), times(rate(B), A, top), -1), n)
        expected += n * (c[n][1] * c[n][2] - c[n][0] * c[n][3])
    assert total == ({(0, 0): expected} if expected else {}), "the total momentum does not change in time"
    if expected:
        open_ += 1
    else:
        closing += 1

def sine(s, c, i):
    """The series of the sine at a point with the sine s and the cosine c, in the variable i."""
    x = [(1, 0), (2, 0)] if i == 0 else [(0, 1), (0, 2)]
    return {(0, 0): s, x[0]: c, x[1]: -s / 2}


def ln(p):
    """The series of the logarithm, without its constant."""
    u = {k: v / p[0, 0] for k, v in p.items() if k != (0, 0)}
    return add(u, mul(u, u, 2), F(-1, 2))


handle = smooth = 0
sines = [(F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (F(8, 17), F(-15, 17)), (F(4, 5), F(-3, 5))]
for b in [F(-2), F(2), F(0), F(1), F(3), F(-5, 2)]:
    p = b * b / 4 - 1
    for (sT, cT), (sX, cX) in product(sines, sines):
        if sT == sX:
            continue
        sinT, sinX = sine(sT, cT, 0), sine(sX, cX, 1)
        gap = add(mul(sinT, sinT, 2), mul(sinX, sinX, 2), -1)
        f = {(1, 0): b / sT, (2, 0): -b * cT / (2 * sT * sT)}
        g = add({k: v * (2 + 2 * p) for k, v in ln(sinT).items()}, ln(gap), -p)
        first = exp(add(g, f, -1))
        area = mul(sinT, sinX, 2)
        metric = [{k: -v for k, v in first.items()}, first, mul(mul(area, area, 2), exp({k: -v for k, v in f.items()}), 2), exp(f)]
        assert all(v == 0 for v in ricci(metric).values()), "Einstein's equations in the other shape"
        handle += 1
    # g = (2 + 2 p) log sin T - p log |sin^2 T - sin^2 X| is finite where the two sines agree only if p = 0
    smooth += p == 0
assert smooth == 2

print(f"solutions of Einstein's equations without matter: {solutions}")
print(f"geometries with a wrong weight that are no solutions: {wrong}")
print(f"bending moments on which both constraints hold and the energy is not negative: {moments}")
print(f"waves around the space with the total momentum zero, whose geometry closes: {closing}")
print(f"waves with another total momentum, whose geometry does not close: {open_}")
print(f"events of the other shape at which its even solutions were checked: {handle}")
print(f"of the six numbers b that were tried, those with a smooth geometry: {smooth}")
print("PASS")
