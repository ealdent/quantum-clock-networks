"""Empty space with gravitational waves around an axis, in exact arithmetic.

1. The geometry  exp(g - f) (-dT^2 + dR^2) + R^2 exp(-f) dPhi^2 + exp(f) dZ^2  with a wave f of the free
   equation f_TT = f_RR + f_R / R and g_R = R (f_T^2 + f_R^2) / 2, g_T = R f_T f_R is a solution of
   Einstein's equations without matter. All components of the Ricci tensor are computed from the metric.
   A geometry with another g is not a solution, so the test can fail.
2. On moments that bend in T and R, the rate of g along the moment is the energy that belongs to the
   clock T. So the constraints of the theory say what the clocks do, and the wave alone is free.
3. This energy is positive on moments that are less steep than light.
"""
from fractions import Fraction as F
from itertools import product
import random

random.seed(5)


# polynomials in (T, R): {(i, j): coefficient}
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


def val(p, T, R):
    return sum((v * T**a * R**b for (a, b), v in p.items()), F(0))


RR = {(0, 1): F(1)}


def wave(n):
    """The polynomial wave that is T^n on the axis."""
    p, a = {}, F(1)
    for j in range(n // 2 + 1):
        p[n - 2 * j, 2 * j] = a
        a = a * (n - 2 * j) * (n - 2 * j - 1) / F((2 * j + 2) ** 2)
    return {k: v for k, v in p.items() if v}


def weight(f):
    """g from the wave, zero on the axis."""
    e = add(mul(diff(f, 0), diff(f, 0)), mul(diff(f, 1), diff(f, 1)))
    gR = {k: v / 2 for k, v in mul(RR, e).items()}
    return {(a, b + 1): v / (b + 1) for (a, b), v in gR.items()}


# Taylor series up to second order around an event, for the Ricci tensor
def around(p, T, R):
    """The series of p, without its constant, which can be removed by a change of units."""
    s = {}
    for (i, j) in product(range(3), range(3)):
        if 0 < i + j <= 2:
            q = p
            for _ in range(i):
                q = diff(q, 0)
            for _ in range(j):
                q = diff(q, 1)
            s[i, j] = val(q, T, R) / (2 if 2 in (i, j) else 1)
    return {k: v for k, v in s.items() if v}


def exp(s):
    return add(add({(0, 0): F(1)}, s), mul(s, s, 2), F(1, 2))


def ricci(metric):
    """The Ricci tensor at the event of a metric diag(metric) that depends on T and R only."""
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


def space(f, g, T, R):
    fs, gs = around(f, T, R), around(g, T, R)
    first = exp(add(gs, fs, -1))
    r2 = {(0, 0): R * R, (0, 1): 2 * R, (0, 2): F(1)}
    return [{k: -v for k, v in first.items()}, first, mul(r2, exp({k: -v for k, v in fs.items()}), 2), exp(fs)]


solutions = wrong = moments = 0
for trial in range(12):
    f = {}
    for n in range(1, 6):
        f = add(f, wave(n), F(random.randint(-4, 4), random.randint(1, 5)))
    if not diff(f, 0) or not diff(f, 1):
        continue
    lhs = mul(RR, add(diff(diff(f, 0), 0), diff(diff(f, 1), 1), -1))
    assert not add(lhs, diff(f, 1), -1), "the wave equation"
    g = weight(f)
    assert not add(diff(g, 0), mul(RR, mul(diff(f, 0), diff(f, 1))), -1), "the flow of the energy"
    T, R = F(random.randint(-5, 5), 7), F(random.randint(1, 9), 5)
    assert all(v == 0 for v in ricci(space(f, g, T, R)).values()), "Einstein's equations"
    solutions += 1
    bad = add(g, {(0, 2): F(1)})
    assert any(v != 0 for v in ricci(space(f, bad, T, R)).values())
    wrong += 1
    # bending moments through the event
    for _ in range(10):
        dR = F(random.randint(1, 9), 4)
        dT = dR * F(random.randint(-9, 9), 10)
        fT, fR = val(diff(f, 0), T, R), val(diff(f, 1), T, R)
        slope = dT * fT + dR * fR
        momentum = R * (dR * fT + dT * fR)
        energy = (momentum**2 / R + R * slope**2) / 2
        flow = slope * momentum
        clock = (dR * energy - dT * flow) / (dR**2 - dT**2)
        assert clock == dR * val(diff(g, 1), T, R) + dT * val(diff(g, 0), T, R), "the constraint of the clock"
        assert clock >= 0
        moments += 1

print(f"solutions of Einstein's equations without matter: {solutions}")
print(f"geometries with a wrong weight that are no solutions: {wrong}")
print(f"bending moments on which the constraint of the clock gives the energy of the wave: {moments}")
print("PASS")
