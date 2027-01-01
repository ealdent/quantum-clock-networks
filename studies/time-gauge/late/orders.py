#!/usr/bin/env python3
"""Every order of the late-time expansion, checked without Lean, in exact arithmetic.

Part 1 is about series (Orders.lean). The shape of space has two coordinates x and y. The kinetic term, the energy of curved space and
the last wave function are polynomials that are chosen at random. The program goes down in powers of the size and allows powers
of log a at each step. Then it puts the whole series into the constraint itself. In three and five dimensions no
logarithm appears. In four dimensions one does.
Part 2 is about real solutions (Ladder.lean). It takes one small wave with further terms of the kind that general relativity has.
It derives the equation of each order in the strength of gravity, with z, one over the size, as the variable, and checks that it is regular
at z = 0. Then it follows two solutions to z = 0. Standard library only.
"""
import random
from fractions import Fraction as F

random.seed(7)

# A function is a dictionary. The key (l, x, y, q) stands for (log a)^l x^x y^y q^q, where q is the strength of
# gravity (kappa). The value is a pair of fractions, the real and the imaginary part. q stays a letter.
ORDER = 3          # powers of q that are kept


def add(*fs):
    out = {}
    for f in fs:
        for k, (a, b) in f.items():
            u, v = out.get(k, (0, 0)); out[k] = (u + a, v + b)
    return {k: v for k, v in out.items() if v != (0, 0)}


def mul(f, g):
    out = {}
    for (l, x, y, q), (a, b) in f.items():
        for (m, u, v, r), (c, d) in g.items():
            if q + r > ORDER: continue
            k = (l + m, x + u, y + v, q + r); s, t = out.get(k, (0, 0))
            out[k] = (s + a * c - b * d, t + a * d + b * c)
    return {k: v for k, v in out.items() if v != (0, 0)}


def num(a, b=0, q=0): return {(0, 0, 0, q): (F(a), F(b))} if (a, b) != (0, 0) else {}


def diff(f, i):
    """The derivative by log a (i = 0), x (1) or y (2)."""
    out = {}
    for k, (a, b) in f.items():
        if k[i]:
            m = list(k); m[i] -= 1; out[tuple(m)] = (a * k[i], b * k[i])
    return out


def poly(deg, real=False, q=0):
    r = lambda: F(random.randint(-4, 4), random.randint(1, 3))
    return add(*({(0, i, j, q): (r(), F(0) if real else r())} for i in range(deg + 1) for j in range(deg + 1 - i)))


def solve(m, g):
    """t with m t + dt/dlog a = g. For m = 0 it is the integral, without a constant."""
    if m == 0: return {(l + 1, x, y, q): (a / (l + 1), b / (l + 1)) for (l, x, y, q), (a, b) in g.items()}
    t, rest, k = {}, g, 0
    while rest:
        t = add(t, mul(num(F((-1) ** k, 1) / F(m) ** (k + 1)), rest)); rest = diff(rest, 0); k += 1
    return t


def run(n, low, sigma, half):
    """The series from the power n - 1 down to low. The background is sigma b a^n. half is for the order of the factors."""
    b, p, eps = F(random.randint(1, 5), 2), F(half, 2), F(random.randint(1, 5), 3)
    g = [[poly(1, True) for _ in range(2)] for _ in range(2)]; g[1][0] = g[0][1]
    lin = [poly(1, True) for _ in range(2)]
    hat = lambda f: add(*(mul(g[i][j], diff(diff(f, i + 1), j + 1)) for i in range(2) for j in range(2)), *(mul(lin[i], diff(f, i + 1)) for i in range(2)))
    form = lambda f, h: add(*(mul(g[i][j], mul(diff(f, i + 1), diff(h, j + 1))) for i in range(2) for j in range(2)))
    energy, other = poly(2, True), poly(0, True)       # curved space, power 2n - 2, and radiation, power 2n - 4
    # The one logarithm: q c = (i q (n + p) + sigma eps)/2, with eps for the matter.
    qc = add(num(0, (n + p) / 2, 1), num(sigma * eps / 2))
    beta = 2 * sigma * b * n
    # S = sigma b a^n + q c log a + T.  The matter has the energy term sigma n b (sigma eps) a^n.
    S = {n: num(sigma * b), 0: mul(qc, {(1, 0, 0, 0): (F(1), F(0))})}
    T0 = add(poly(2), poly(1, q=1))
    zero = {}

    def D(s, m): f = s.get(m, zero); return add(mul(num(m), f), diff(f, 0))
    iq, minus = num(0, 1, 1), num(-1)

    def left(s, e, top):
        """The constraint at the power e: i q (D D S + p D S - Lap S) - (D S)^2 + form(S, S) + V."""
        f = s.get(e, zero); d = D(s, e); dd = add(mul(num(e), d), diff(d, 0))
        out = mul(iq, add(dd, mul(num(p), d), mul(minus, hat(f))))
        for i in range(e - top, top + 1):
            out = add(out, mul(minus, mul(D(s, i), D(s, e - i))), form(s.get(i, zero), s.get(e - i, zero)))
        V = {2 * n: num(n * n * b * b), 2 * n - 2: energy, 2 * n - 4: other, n: num(n * b * eps)}
        return add(out, V[e]) if e in V else out

    logs = {}
    for m in range(n - 1, low - 1, -1):
        r = left(S, m + n, n)                            # what is wrong so far at the power m + n
        t = solve(m, mul(num(F(1) / beta), r))           # beta (m t + dt) takes it away
        if m == 0: t = add(t, T0)
        logs[m] = any(k[0] for k in t)
        S[m] = add(S.get(m, zero), t)
    assert all(left(S, e, n) == {} for e in range(low + n, 2 * n + 1)), "the constraint fails"
    return S, logs, energy, beta


print("1. Series in powers of the size, with random further terms, in exact arithmetic")
for n, low in ((3, -5), (5, -4)):
    for sigma in (1, -1):
        S, logs, energy, beta = run(n, low, sigma, -3)
        assert not any(logs.values())
        assert all(not S.get(m) for m in range(2, n, 2)), "an even positive power"
        if n == 3: assert S[1] == mul(num(F(1) / beta), energy)
    print(f"   {n} dimensions: powers {n - 1} to {low}, and gravity to the order {ORDER}. No logarithm but the one of matter. Terms: {sum(len(f) for f in S.values())}")
for sigma in (1, -1):
    S, logs, energy, beta = run(4, -2, sigma, 1)
    assert not logs[3] and not logs[2] and not logs[1] and logs[0]
print("   4 dimensions: a logarithm in the term that does not depend on the size")

print("\n2. The orders one after the other, for real solutions")
# The amplitude is h = g x with g^2 = kappa, the logarithm of the state is i tau, and tau = U/(beta z) + R. An expression is a
# dictionary: the key (z, x, g, v) has three powers and a sorted tuple v of unknowns. The unknown (w, j) is the coefficient of
# g^w x^j in R.
TOP = 4            # powers of g, so kappa to the second order


def times(f, h):
    out = {}
    for (z, x, g, v), a in f.items():
        for (y, u, e, w), b in h.items():
            if g + e > TOP: continue
            k = (z + y, x + u, g + e, tuple(sorted(v + w))); s = out.get(k, (0, 0))
            out[k] = (s[0] + a[0] * b[0] - a[1] * b[1], s[1] + a[0] * b[1] + a[1] * b[0])
    return {k: v for k, v in out.items() if v != (0, 0)}


def one(re, im=0, z=0, x=0, g=0): return {(z, x, g, ()): (F(re), F(im))}
def by_x(f): return {(z, x - 1, g, v): (a * x, b * x) for (z, x, g, v), (a, b) in f.items() if x}


def by_z(f, rate):
    """The whole derivative by z. The rate of each unknown is known from the orders below."""
    out = [{(z - 1, x, g, v): (a * z, b * z)} for (z, x, g, v), (a, b) in f.items() if z]
    for (z, x, g, v), c in f.items():
        for i, u in enumerate(v): out.append(times({(z, x, g, v[:i] + v[i + 1:]): c}, rate[u]))
    return add(*out)


beta, p, cc = F(3, 2), F(-3, 2), (F(1, 5), F(3, 4))           # p is for the order of the factors, cc is the number c
U = add(one(1, x=2), one(F(1, 3), x=3, g=1), one(F(-1, 2), x=4, g=2), one(F(1, 4), x=5, g=3), one(F(1, 7), x=6, g=4))
kin = add(one(1), one(F(1, 2), x=1, g=1), one(F(2, 3), x=2, g=2), one(F(1, 5), x=3, g=3), one(F(1, 9), x=4, g=4))
lin = add(one(F(1, 2), g=1), one(F(1, 3), x=1, g=2), one(F(-1, 4), x=2, g=3), one(F(1, 6), x=3, g=4))
R = {(0, j, w, ((w, j),)): (F(1), F(0)) for w in range(TOP + 1) for j in range(w + 3)}
U_z = times(U, one(1 / beta, z=-1))
rate, grows = {}, {}
for w in range(TOP + 1):
    # the rates of the orders below w, and their derivatives
    dR = add(*({(z, x + j, g + v, m): c} for (v, j), f in rate.items() for (z, x, g, m), c in f.items()))
    ddR = add(*({(z, x + j, g + v, m): c} for (v, j), f in rate.items() if v <= w - 2 for (z, x, g, m), c in by_z(f, rate).items()))
    tau = add(U_z, R)
    th = add(U_z, times(one(-1, z=1), dR))
    thth = add(U_z, times(one(1, z=1), dR), times(one(1, z=2), ddR))
    slope = by_x(tau)
    c = one(*cc)
    right = add(times(one(0, -1), add(times(kin, by_x(slope)), times(lin, slope))), times(kin, times(slope, slope)),
                times(one(1, g=2), add(times(one(0, 1), add(thth, times(one(p), th), times(one(p), c))), times(one(-1), times(c, c)), times(times(one(-2), c), th), times(one(-1), times(th, th)))))
    # beta a^3 theta(tau) = right + a^4 U, and theta = -z d/dz. The part with a^4 U is the rate of U/(beta z).
    f = {k: v for k, v in times(one(-1 / beta, z=2), right).items() if k[2] == w}
    assert all(k[0] >= 0 for k in f), "not regular at z = 0"
    assert all(k[1] <= w + 2 for k in f), "a power of x that is too high"
    assert all(u[0] <= w for k in f for u in k[3]), "a higher order"
    assert w == 0 or all(sum(u[0] == w for u in k[3]) <= 1 for k in f), "not linear in its own order"
    for j in range(w + 3): rate[w, j] = {(z, 0, 0, v): c for (z, x, _, v), c in f.items() if x == j}
print(f"   orders 0 to {TOP} in g: regular at z = 0, and from order 1 on linear in its own order. Terms: {sum(len(f) for f in rate.values())}")

NAMES = [(w, j) for w in range(TOP + 1) for j in range(w + 3)]
code = ["def rates(z, r):", "    " + ", ".join(f"r{w}_{j}" for w, j in NAMES) + " = r", "    return ["]
for u in NAMES:
    terms = [f"{complex(float(a), float(b))}*{'*'.join(['z'] * k[0] + [f'r{w}_{j}' for w, j in k[3]] or ['1'])}" for k, (a, b) in rate[u].items()]
    code.append("        " + (" + ".join(terms) or "0j") + ",")
space = {}; exec("\n".join(code + ["    ]"]), space); rates = space["rates"]


def follow(r, a, b, n):
    h = (b - a) / n
    for i in range(n):
        z = a + i * h
        k1 = rates(z, r)
        k2 = rates(z + h / 2, [u + h / 2 * v for u, v in zip(r, k1)])
        k3 = rates(z + h / 2, [u + h / 2 * v for u, v in zip(r, k2)])
        k4 = rates(z + h, [u + h * v for u, v in zip(r, k3)])
        r = [u + h / 6 * (p1 + 2 * p2 + 2 * p3 + p4) for u, p1, p2, p3, p4 in zip(r, k1, k2, k3, k4)]
    return r


def square(r):
    """The mean of x^2 for each order in g, relative to the lowest one. The density is exp(-2 Im R)."""
    v = dict(zip(NAMES, r)); s = 1 / (4 * v[0, 2].imag)                # the density of order 0 has the mean -b s and the variance s
    m = [1.0, -2 * v[0, 1].imag * s]
    for k in range(2, 60): m.append(m[1] * m[k - 1] + (k - 1) * s * m[k - 2])
    e = {(0, 0): 1.0}; term = {(0, 0): 1.0}
    for k in range(1, TOP + 1):                                         # exp of the orders above 0
        new = {}
        for (g, x), a in term.items():
            for (w, j), b in v.items():
                if w and g + w <= TOP: new[g + w, x + j] = new.get((g + w, x + j), 0) + a * -2 * b.imag / k
        term = new
        for q, a in term.items(): e[q] = e.get(q, 0) + a
    up, down = ([sum(a * m[x + d] for (g, x), a in e.items() if g == w) for w in range(TOP + 1)] for d in (2, 0))
    out = []
    for w in range(TOP + 1): out.append((up[w] - sum(down[w - i] * out[i] for i in range(w))) / down[0])
    return [q / out[0] for q in out]


print("   corrections of the mean square of the amplitude, relative to order 0")
print("   size since start      first order in gravity, two starts      second order, two starts")
starts = []
for q in (0, 1):
    r = [complex(random.uniform(-.4, .4), random.uniform(-.4, .4)) if q else 0j for _ in NAMES]
    r[NAMES.index((0, 2))] = 0.2 * q + (0.8 + 0.3 * q) * 1j
    starts.append(r)
rows, z = [], 1.0
for a in (10, 100, 1000, 10000, None):
    y = 1 / a if a else 0.0
    starts = [follow(r, z, y, 400) for r in starts]; z = y
    rows.append([square(r)[w] for w in (2, 4) for r in starts])
    print(f"   {a or 'no end':>10}           " + "".join(f"{v:+12.5f}" for v in rows[-1][:2]) + "              " + "".join(f"{v:+12.5f}" for v in rows[-1][2:]))
for i in range(4):
    d = [abs(rows[k][i] - rows[4][i]) * 10 ** (k + 1) for k in range(4)]
    assert max(d) < 2, d
print("   the distance to the end is less than 2 divided by the size: ok")
print("ok")
