#!/usr/bin/env python3
"""Gravitational waves in general relativity itself, with every direct action on each other. Floating point.

Space is a torus. All waves travel along x, with one polarisation:
  h = dx^2 + exp(2 b) dy^2 + exp(-2 b) dz^2,   scalar curvature  -2 b'^2.
The momentum has no trace and no divergence:  s^x_x = q,  s^y_y = p - q/2,  s^z_z = -p - q/2,  q' = 2 b' p.
In slices of constant expansion rate the last constraint is
  -8 f'' - 2 b'^2 f = s^2 f^-7 - t f^5,   s^2 = 2 p^2 + 3/2 q^2,   volume = mean of f^6.
t is the square of the expansion rate without the part of empty space, up to a factor."""
import cmath
import math
import random

N = 12                                          # points along x
X = [2 * math.pi * i / N for i in range(N)]
H = N // 2
# second derivative of waves up to cos(H x) on N points
D2 = [[-sum((2 if 0 < k < H else 1) * k * k * math.cos(k * (X[i] - X[j])) for k in range(H + 1)) / N for j in range(N)] for i in range(N)]


def data(b, p):
    """2 b'^2 and s^2, for b = sum b_n cos(n x) and p = sum p_n cos(n x)."""
    c, s = [], []
    for u in X:
        db = -sum(n * bn * math.sin(n * u) for n, bn in enumerate(b, 1))
        P = sum(pn * math.cos(n * u) for n, pn in enumerate(p, 1))
        # q' = 2 b' p, with sin(n x) cos(m x) = (sin((n+m) x) + sin((n-m) x)) / 2
        q = 0
        for n, bn in enumerate(b, 1):
            for m, pm in enumerate(p, 1):
                q += n * bn * pm * (math.cos((n + m) * u) / (n + m) + (math.cos((n - m) * u) / (n - m) if n != m else 0))
        c.append(2 * db * db)
        s.append(2 * P * P + 1.5 * q * q)
    return c, s


def linsolve(A):
    n = len(A)
    for i in range(n):
        r = max(range(i, n), key=lambda j: abs(A[j][i]))
        A[i], A[r] = A[r], A[i]
        R, d = A[i], A[i][i]
        for j in range(i + 1, n):
            w = A[j][i] / d
            if w:
                Q = A[j]
                for l in range(i, n + 1):
                    Q[l] -= w * R[l]
    y = [0.0] * n
    for i in reversed(range(n)):
        y[i] = (A[i][n] - sum(A[i][l] * y[l] for l in range(i + 1, n))) / A[i][i]
    return y


def solve(c, s, V, f=None):
    """Newton's method for f and t."""
    f = f or [V ** (1 / 6)] * N
    t = sum(s[i] * f[i] ** -6 + c[i] * f[i] ** 2 for i in range(N)) / N / V
    for _ in range(60):
        A = []
        for i in range(N):
            row = [8 * d for d in D2[i]]
            r = sum(a * g for a, g in zip(row, f)) + c[i] * f[i] + s[i] * f[i] ** -7 - t * f[i] ** 5
            row[i] += c[i] - 7 * s[i] * f[i] ** -8 - 5 * t * f[i] ** 4
            A.append(row + [-f[i] ** 5, r])
        A.append([6 * g ** 5 / N for g in f] + [0.0, sum(g ** 6 for g in f) / N - V])
        d = linsolve(A)
        size = max(abs(a / g) for a, g in zip(d, f))
        lam = min(1, 0.5 / size) if size else 1
        f = [g - lam * a for a, g in zip(d, f)]
        t -= lam * d[N]
        if size < 1e-11:
            assert min(f) > 0
            return f, t
    raise SystemExit("Newton's method did not converge")


# 1. The energy is never negative and thins out, for strong waves too.
rng = random.Random(1)
worst, low, spread, cases = -9, 9, 0, 40
for _ in range(cases):
    amp = math.exp(rng.uniform(math.log(0.05), math.log(3)))
    c, s = data([amp * rng.gauss(0, 1) / n for n in (1, 2)], [amp * rng.gauss(0, 1) for _ in (1, 2)])
    for V in (0.3, 10.0):
        f, t = solve(c, s, V)
        e = 1e-4
        rate = (solve(c, s, V * math.exp(e), f)[1] - solve(c, s, V * math.exp(-e), f)[1]) / (2 * e) / t
        motion = sum(s[i] * f[i] ** -6 for i in range(N)) / N / V
        assert t > 0 and -2 / 3 - 4 / 3 * motion / t - 1e-6 <= rate <= -2 / 3 + 1e-6
        worst, low, spread = max(worst, rate), min(low, t), max(spread, max(f) / min(f))
print(f"1. {cases} universes at two volumes: smallest t = {low:.1e} > 0, largest d log t / d log V = {worst:.5f} <= -2/3 (local scale up to {spread:.1f} times larger in one place than in another)")

# 2. Cut off after the first direct terms, the energy of one wave has no lower limit. The whole energy has one.
small = (0.03, 0.06, 0.09)
ts = [solve(*data([0], [e]), 1.0)[1] for e in small]
c2, c4, _ = linsolve([[e ** 2, e ** 4, e ** 6, t] for e, t in zip(small, ts)])
print(f"2. a wave of strength e: t = {c2:.3f} e^2 {c4:+.3f} e^4 + ...")
for e in (1, 2, 4):
    whole, cut = solve(*data([0], [e]), 1.0)[1], c2 * e ** 2 + c4 * e ** 4
    print(f"   e = {e}: whole {whole:7.3f}, cut off {cut:7.3f}")
    assert whole > 0
assert cut < 0

# 3. The quantum equation. Two waves with three levels each. The rule for operators adds up coherent states at 48 points
#    of the classical states, with weights. Every such rule turns energies >= 0 into operators >= 0.
L = 3
pts = [[rng.gauss(0, 1) for _ in range(4)] for _ in range(48)]
kets = []
for z in pts:
    one = [[cmath.exp(-abs(a) ** 2 / 2) * a ** n / math.sqrt(math.factorial(n)) for n in range(L)] for a in (complex(z[0], z[1]), complex(z[2], z[3]))]
    kets.append([u * v for u in one[0] for v in one[1]])
dim = L * L
weight = [math.exp(0.5 * sum(v * v for v in z)) for z in pts]
norm = sum(w * sum(abs(u) ** 2 for u in ket) for w, ket in zip(weight, kets)) / dim
weight = [w / norm for w in weight]             # the operator for 1 has mean value 1

a, end = 20.0, 6000.0
nodes = 40
grid = [a * (end / a) ** (i / (nodes - 1)) for i in range(nodes)]
table = []
for z in pts:
    c, s = data([0.5 * z[0], 0.25 * z[2]], [2 * z[1], 4 * z[3]])      # the longer wave and one half as long
    f, row = None, []
    for V in grid:
        f = [u * (V / V0) ** (1 / 6) for u in f] if f else None
        f, t = solve(c, s, V, f)
        row.append(t)
        V0 = V
    table.append(row)
K = [[[sum(w * row[i] * ket[m].conjugate() * ket[n] for w, row, ket in zip(weight, table, kets)).conjugate() for n in range(dim)] for m in range(dim)] for i in range(nodes)]


def times(A, v):
    return [sum(p * q for p, q in zip(r, v)) for r in A]


def size(v):
    return math.sqrt(sum(abs(u) ** 2 for u in v))


def largest(A):
    v = [1 + 0.1j * i for i in range(dim)]
    for _ in range(200):
        v = times(A, v)
        l = size(v)
        v = [u / l for u in v]
    return l


top = [largest(A) for A in K]
print("3. energy of the waves as a share of empty space: " + ", ".join(f"{top[i]:.4f} at volume {grid[i]:.0f}" for i in (0, nodes // 2, nodes - 1)))
both = max(abs(K[0][m][n]) for m in range(dim) for n in range(dim) if m // L != n // L and m % L != n % L)
print(f"   largest entry that changes both waves at once: {both:.4f}")
assert all(top[i + 1] <= top[i] * (grid[i] / grid[i + 1]) ** (2 / 3) + 1e-9 for i in range(nodes - 1))
scaled = [[[u * V ** (2 / 3) for u in r] for r in A] for A, V in zip(K, grid)]
h = 0.1


def energy(v):
    """Half the energy at the volume v, between the nodes with a straight line in log v."""
    y = math.log(v / a) / math.log(end / a) * (nodes - 1)
    i = min(int(y), nodes - 2)
    r = v ** (-2 / 3) / 2
    p, q = (1 - y + i) * r, (y - i) * r
    return [[p * u + q * w for u, w in zip(A, B)] for A, B in zip(scaled[i], scaled[i + 1])]


def slope(v, G, F, P):
    """The growing part G, the shrinking part F and solutions P of Schroedinger's equation, without the fast phase exp(-i v)."""
    A, w = energy(v), cmath.exp(2j * v)
    return ([-1j * u for u in times(A, [x + w * y for x, y in zip(G, F)])], [1j * u for u in times(A, [y + x / w for x, y in zip(G, F)])],
            [[-1j * u for u in times(A, p)] for p in P])


def add(z, d, r):
    f = lambda x, y: [u + r * w for u, w in zip(x, y)]
    return f(z[0], d[0]), f(z[1], d[1]), [f(x, y) for x, y in zip(z[2], d[2])]


G = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(dim)]
F = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(dim)]
n0 = math.sqrt(size(G) ** 2 + size(F) ** 2)
z = ([u / n0 for u in G], [u / n0 for u in F], [])
starts, far, v = [20, 80, 320, 1280], [], a
kept = size(z[0]) ** 2 - size(z[1]) ** 2
for step in range(int(round((end - a) / h))):
    v = a + step * h
    if len(z[2]) < len(starts) and v >= starts[len(z[2])] - 1e-9:
        z = (z[0], z[1], z[2] + [z[0]])         # a history in one time that agrees with the whole solution here
        far.append(0)
    k1 = slope(v, *z)
    k2 = slope(v + h / 2, *add(z, k1, h / 2))
    k3 = slope(v + h / 2, *add(z, k2, h / 2))
    k4 = slope(v + h, *add(z, k3, h))
    for d, r in ((k1, h / 6), (k2, h / 3), (k3, h / 3), (k4, h / 6)):
        z = add(z, d, r)
    far = [max(m, size([x - y for x, y in zip(z[0], p)])) for m, p in zip(far, z[2])]
assert abs(size(z[0]) ** 2 - size(z[1]) ** 2 - kept) < 1e-6
print("   a history in one time agrees with the whole solution at S, and is this far from it at any later volume, at most:")
for S, m in zip(starts, far):
    M, q = top[0], 2 / 3
    gap = 0.25 * M * a ** q * S ** -q + (1 + M) * (M * a ** q) ** 2 / (2 * q - 1) * S ** (1 - 2 * q)
    print(f"   S = {S:5d}: {m:.5f}   (S^(2/3) times this {m * S ** (2 / 3):.3f}; bound from the proof {math.sqrt(gap):.2f})")
    assert m <= math.sqrt(gap)
assert far[-1] < far[0] / 8
