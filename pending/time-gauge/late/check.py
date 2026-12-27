#!/usr/bin/env python3
"""The late-time logarithm in the first correction to the waves of inflation, checked without Lean.

Part 1 derives the equations of Usual and Direct (Logarithm.lean, Calm.lean) in exact arithmetic. It lets the
energy act twice on a bell-shaped state and compares powers of the amplitude. It also checks that the two energies
differ by terms of the kind that the usual calculation drops.
Part 2 solves both sets of equations step by step and compares the usual one with the closed formula in
print, arXiv:2011.06426, equation 158.
Part 3 evaluates the explicit solution of Calm.lean. Units: wave number 1 and Hubble length 1. Standard library only.
"""
import cmath
import math
import random
from fractions import Fraction as F

random.seed(3)


class C:
    """Exact complex numbers."""
    def __init__(s, a, b=0): s.a, s.b = F(a), F(b)
    def __add__(s, o): o = c(o); return C(s.a + o.a, s.b + o.b)
    __radd__ = __add__
    def __neg__(s): return C(-s.a, -s.b)
    def __sub__(s, o): return s + (-c(o))
    def __rsub__(s, o): return c(o) - s
    def __mul__(s, o): o = c(o); return C(s.a * o.a - s.b * o.b, s.a * o.b + s.b * o.a)
    __rmul__ = __mul__
    def __truediv__(s, o): o = c(o); n = o.a ** 2 + o.b ** 2; return s * C(o.a / n, -o.b / n)
    def __rtruediv__(s, o): return c(o) / s
    def __eq__(s, o): o = c(o); return s.a == o.a and s.b == o.b


def c(x): return x if isinstance(x, C) else C(x)


I = C(0, 1)


def rnd(): return F(random.randint(-9, 9), random.randint(1, 7))


def act(P, Q, R, w, p):
    """(P k^2 + Q x^2 + R (x k + k x))/2 with k = -i d/dx acts on p(x) exp(-w x^2/2). Polynomials are lists."""
    def d(p):  # derivative of p exp(-w x^2/2), divided by the exponential
        out = [C(0)] * (len(p) + 1)
        for n, a in enumerate(p):
            if n: out[n - 1] = out[n - 1] + n * a
            out[n + 1] = out[n + 1] - w * a
        return out
    dp, x2 = d(p), [C(0), C(0)] + list(p)
    ddp, xdp = d(dp), [C(0)] + dp
    n = len(p) + 2
    get = lambda q, i: q[i] if i < len(q) else C(0)
    return [F(1, 2) * (-c(P) * get(ddp, i) + c(Q) * get(x2, i) - I * c(R) * (2 * get(xdp, i) + get(p, i))) for i in range(n)]


print("1. The equations, in exact arithmetic")
for _ in range(20):
    # any energy (P k^2 + Q x^2)/2, width w, corrections W and G, and the strength g of the squared energy
    P, Q, g = rnd(), rnd(), rnd()
    w, W, G = C(rnd(), rnd()), C(rnd(), rnd()), C(rnd(), rnd())
    one = act(P, Q, 0, w, [C(1)])
    two = act(P, Q, 0, w, one)
    corr = [C(0), C(0), F(-1, 2) * W, C(0), F(-1, 4) * G]
    lin = act(P, Q, 0, w, corr)
    # subtract what the energy does to the uncorrected state, times the correction
    prod = [C(0)] * 7
    for i, a in enumerate(one):
        for j, b in enumerate(corr): prod[i + j] = prod[i + j] + a * b
    rate = [lin[i] - prod[i] - g / 2 * (two[i] if i < len(two) else 0) for i in range(7)]
    E = Q - P * w * w
    # i W' and i G' from the powers 2 and 4 of the amplitude
    assert -2 * rate[2] == 2 * P * w * W - 3 * P * G + F(3, 2) * g * P * w * E
    assert -4 * rate[4] == 4 * P * w * G + F(1, 2) * g * E * E
    assert rate[6] == 0 and rate[5] == 0 and rate[3] == 0 and rate[1] == 0
print("   the energy (P k^2 + Q x^2)/2 and its square give the equations for the two coefficients: ok")
for _ in range(20):
    # x = v is the amplitude h divided by |eta|. In v the energy of the wave itself is ((k + v/eta)^2 + v^2)/2.
    eta, w = -F(random.randint(1, 9), random.randint(1, 7)), C(rnd(), rnd())
    r = 1 / eta
    true = act(1, 1 + r * r, r, w + I * r, [C(1)])
    direct = act(eta * eta, r * r, 0, w / (eta * eta), [C(1)])
    assert [true[0], true[2]] == [direct[0], direct[2] * eta * eta]
    # what the usual calculation squares instead
    usual = act(1, 1 - 2 * r * r, 0, w + I * r, [C(1)])
    assert not (usual[0] == true[0] and usual[2] == true[2])
print("   the energy of the wave itself is the same in both variables, and the usual one is another: ok")


def width(e): return (e * e + 1j / e) / (1 + e * e)


def usual(e, y):
    o, d = width(e), width(e) ** 2 - 1 + 2 / e ** 2
    return -1j * (4 * o * y[0] + e ** 4 / 2 * d * d), -1j * (2 * o * y[1] - 3 * y[0] - 1.5 * e ** 4 * o * d)


def direct(e, y):
    s = -1j / (e * (1 - 1j * e))
    d = 1 / e ** 2 - e * e * s * s
    return (-1j * (4 * e * e * s * y[0] + e ** 4 / 2 * d * d),
            -1j * (2 * e * e * s * y[1] - 3 * e * e * y[0] + 1.5 * e ** 6 * s * d))


def run(f, y, a, b, n):
    """From eta = a to eta = b < 0, in steps of the logarithm."""
    la, lb = math.log(-a), math.log(-b)
    h = (lb - la) / n
    g = lambda l, y: [-math.exp(l) * v for v in f(-math.exp(l), y)]
    for i in range(n):
        l = la + i * h
        p = g(l, y)
        q = g(l + h / 2, [u + h / 2 * v for u, v in zip(y, p)])
        r = g(l + h / 2, [u + h / 2 * v for u, v in zip(y, q)])
        s = g(l + h, [u + h * v for u, v in zip(y, r)])
        y = [u + h / 6 * (k1 + 2 * k2 + 2 * k3 + k4) for u, k1, k2, k3, k4 in zip(y, p, q, r, s)]
    return y


def correction(w, y): return -y[1].real / w - 1.5 * y[0].real / w ** 2


def gamma0(z):
    """The upper incomplete gamma function of order 0, by its series."""
    s, t = -0.5772156649015329 - cmath.log(z), 1
    for n in range(1, 120):
        t *= -z / n
        s -= t / n
    return s


def printed(e):
    """The two coefficients in print, equations 150 and 155 of arXiv:2011.06426, for wave number 1 and Hubble length 1."""
    at = cmath.exp(2j * math.atan(e))
    a, b = gamma0(-4j * e) * cmath.exp(-4j * e), gamma0(-2j * e) * cmath.exp(-2j * e)
    return [e * (4j * e * e + 4 * e + 1j) * at ** 2 / (6 * (e * e + 1) ** 2) - 8 * e ** 4 / (3 * (e * e + 1) ** 2) * a * at ** 2,
            at * e * e / (e + 1j) * ((10j + 6 * e - 3j * e * e) / (2 * (e * e + 1)) - 4 * a / (e + 1j) - 2 * b / (e - 1j))]


print("\n2. The correction to the mean square of the wave, step by step")
later = run(usual, printed(-1.0), -1.0, -0.1, 4000)
assert all(abs(u - v) < 1e-9 for u, v in zip(later, printed(-0.1))), (later, printed(-0.1))
e = -1e-3
assert abs(correction(width(e).real, printed(e)) - (4 - 2 * 0.5772156649015329 - 2 * math.log(-2 * e))) < 1e-3
print("   the solution in print (equations 150, 155 and 158) solves the usual equations: ok")
print("   size since start    usual variable, three starts        the amplitude itself, three starts")
starts = [[0j, 0j], [0.3 - 0.2j, 0.1 + 0.4j], [-0.5 + 0.1j, 0.2 - 0.3j]]
rows, ends = [], (-1.0, -0.1, -0.01, -1e-3, -1e-4)
U = D = starts
for a, b in zip(ends, ends[1:]):
    U = [run(usual, y, a, b, 4000) for y in U]
    D = [run(direct, y, a, b, 4000) for y in D]
    row = [correction(width(b).real, y) for y in U], [correction(1 / (1 + b * b), y) for y in D]
    rows.append(row)
    print(f"   {-1 / b:10.0f}        " + "  ".join(f"{v:+9.4f}" for v in row[0]) + "        " + "  ".join(f"{v:+9.5f}" for v in row[1]))
for k in range(3):
    step = rows[-1][0][k] - rows[-2][0][k]
    assert abs(step - 2 * math.log(10)) < 2e-3, step
    assert abs(rows[-1][1][k] - rows[-2][1][k]) < 2e-5
print(f"   the usual one grows by 2 log 10 = {2 * math.log(10):.4f} for every factor of ten, as in equation 158; the other one stops: ok")

print("\n3. The start that does not swing in the far past, in exact arithmetic")
exact = []
for e in [F(-1, 1000), F(-1, 7), F(-1), F(-5, 3), F(-20), F(-1000)]:
    z = I * e
    q = 1 - z
    G = (F(-5, 16) + F(3, 4) * z - F(1, 2) * z * z) / (q * q * q * q)
    W = (F(39, 32) - F(117, 32) * z + F(39, 8) * z * z - F(15, 4) * z * z * z + F(3, 2) * z * z * z * z) / (q * q * q)
    exact.append(-W.a * (1 + e * e) - F(3, 2) * G.a * (1 + e * e) ** 2)
assert exact == [F(-3, 4)] * 6
print(f"   the correction is {exact[0]} at six times from {-1000} to {-F(1, 1000)}, in units of kappa H^2/k^3: ok")
G, W = [(-5 / 16 + 0.75j * e + 0.5 * e * e) / (1 - 1j * e) ** 4 for e in (-10.0,)][0], 0
z = -10j
W = (39 / 32 - 117 / 32 * z + 39 / 8 * z ** 2 - 15 / 4 * z ** 3 + 3 / 2 * z ** 4) / (1 - z) ** 3
G2, W2 = run(direct, [G, W], -10.0, -0.01, 8000)
assert abs(correction(1 / (1 + 1e-4), [G2, W2]) + 0.75) < 1e-6
print("   the same solution followed step by step from -10 to -0.01: ok")
print("ok")
