#!/usr/bin/env python3
"""Exact checks for the frame freedom of a dial. Integers and fractions only."""
from fractions import Fraction as F
from itertools import permutations, product

# ---------------------------------------------------------------- one-tick laws
# Group: all permutations of three points. A law gives one group element per
# tick of a closed dial with three readings.
G = list(permutations(range(3)))
E = (0, 1, 2)


def mul(a, b):
    """a after b."""
    return tuple(a[b[i]] for i in range(3))


def inv(a):
    r = [0, 0, 0]
    for i, x in enumerate(a):
        r[x] = i
    return tuple(r)


def loop(u):
    r = E
    for step in u:
        r = mul(step, r)
    return r


def conjugate(a, b):
    return any(mul(mul(h, a), inv(h)) == b for h in G)


laws = list(product(G, repeat=3))
pairs = 0
related = 0
for u in laws:
    for v in laws:
        # A frame g with g(3) = g(0) and v_k = g(k+1) u_k g(k)^-1 is fixed by g(0).
        found = False
        for g0 in G:
            g = g0
            for k in range(3):
                g = mul(mul(v[k], g), inv(u[k]))
            if g == g0:
                found = True
                break
        assert found == conjugate(loop(u), loop(v)), (u, v)
        pairs += 1
        related += found
assert pairs == 216 * 216

# A law whose loop product is the identity is carried to the law that does nothing.
frozen = 0
for u in laws:
    if loop(u) != E:
        continue
    g = [E]
    for k in range(3):
        g.append(mul(g[-1], inv(u[k])))
    assert g[3] == g[0]
    assert all(mul(mul(g[k + 1], u[k]), inv(g[k])) == E for k in range(3))
    frozen += 1
assert frozen == 36

# ------------------------------------------------------- exact complex matrices
# A number is a pair (real part, imaginary part) of fractions.
ZERO = (F(0), F(0))
ONE = (F(1), F(0))


def c(re, im=0):
    return (F(re), F(im))


def cadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def cmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def conj(a):
    return (a[0], -a[1])


def sq(a):
    return a[0] * a[0] + a[1] * a[1]


def mm(a, b):
    n = len(a)
    out = [[ZERO] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            s = ZERO
            for k in range(n):
                s = cadd(s, cmul(a[i][k], b[k][j]))
            out[i][j] = s
    return out


def dagger(a):
    n = len(a)
    return [[conj(a[j][i]) for j in range(n)] for i in range(n)]


def eye(n):
    return [[ONE if i == j else ZERO for j in range(n)] for i in range(n)]


def diag(d):
    n = len(d)
    return [[d[i] if i == j else ZERO for j in range(n)] for i in range(n)]


def unitary(a):
    return mm(dagger(a), a) == eye(len(a))


def run(u, n):
    r = eye(len(u[0]))
    for k in range(n):
        r = mm(u[k], r)
    return r


# Three exact unitary ticks on a three-level system.
T0 = [[c(F(3, 5)), c(F(4, 5)), ZERO], [c(F(-4, 5)), c(F(3, 5)), ZERO], [ZERO, ZERO, ONE]]
T1 = [[c(F(1, 3)), c(F(-2, 3)), c(F(-2, 3))],
      [c(F(-2, 3)), c(F(1, 3)), c(F(-2, 3))],
      [c(F(-2, 3)), c(F(-2, 3)), c(F(1, 3))]]  # 1 - 2 v v^T / 3 with v = (1, 1, 1)
T2 = [[ONE, ZERO, ZERO], [ZERO, c(F(5, 13)), c(0, F(12, 13))], [ZERO, c(0, F(12, 13)), c(F(5, 13))]]
ticks = [T0, T1, T2, T0, T2]
assert all(unitary(t) for t in ticks)

# Frames that only change the phase of each pointer value at each reading.
P = [c(1), c(-1), c(0, 1), c(F(3, 5), F(4, 5)), c(F(5, 13), F(-12, 13)), c(F(-4, 5), F(3, 5))]
assert all(sq(p) == 1 for p in P)
phases = [[P[(k + 2 * j) % 6] for j in range(3)] for k in range(6)]
framed = [mm(mm(diag(phases[k + 1]), ticks[k]), dagger(diag(phases[k]))) for k in range(5)]
assert all(unitary(t) for t in framed)

compared = 0
for n in range(6):
    a = run(ticks, n)
    b = run(framed, n)
    for i in range(3):
        for j in range(3):
            assert sq(a[j][i]) == sq(b[j][i])
            compared += 1
    # Interference between two paths, as a relation among four amplitudes.
    for i, i2, j, j2 in product(range(3), repeat=4):
        left = cmul(cmul(b[i][j], b[i2][j2]), cmul(a[i][j2], a[i2][j]))
        right = cmul(cmul(a[i][j], a[i2][j2]), cmul(b[i][j2], b[i2][j]))
        assert left == right

# A frame that mixes pointer values changes the transition probabilities.
mix = [eye(3), T0, eye(3), eye(3), eye(3), eye(3)]
mixed = [mm(mm(mix[k + 1], ticks[k]), dagger(mix[k])) for k in range(5)]
assert all(unitary(t) for t in mixed)
a1, b1 = run(ticks, 1), run(mixed, 1)
changed = [(sq(a1[j][0]), sq(b1[j][0])) for j in range(3)]
assert changed[0] == (F(9, 25), F(49, 625)) and changed[1] == (F(16, 25), F(576, 625))

# ------------------------------------------------------------- frozen histories
# With no law given, any history of unit vectors is carried to a constant one.
R = [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]


def rmul(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(2)) for j in range(2)] for i in range(2)]


def rt(a):
    return [[a[j][i] for j in range(2)] for i in range(2)]


power = [[F(1), F(0)], [F(0), F(1)]]
for k in range(8):
    x = [power[0][0], power[1][0]]  # the history R^k e0
    g = rt(power)  # frame at reading k
    assert rmul(g, power) == [[1, 0], [0, 1]]
    assert [g[0][0] * x[0] + g[0][1] * x[1], g[1][0] * x[0] + g[1][1] * x[1]] == [1, 0]
    assert x[0] ** 2 + x[1] ** 2 == 1  # reading weights are untouched
    power = rmul(R, power)

print(f"one-tick laws on three readings: {pairs} pairs, {related} related by a frame, "
      "always exactly the pairs with conjugate loop products")
print(f"laws with trivial loop product carried to the law that does nothing: {frozen}")
print(f"pointer frames: {compared} transition probabilities unchanged, interference relation exact")
print("mixing frame: probabilities 9/25, 16/25 become 49/625, 576/625")
print("unconstrained history carried to a constant one at 8 readings")
