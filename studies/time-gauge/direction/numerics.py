"""Floating-point checks, independent of the Lean files.

1. Two parts that do not act on each other, in an unchanging state: what clock and rest show together comes back, so it cannot grow for ever.
2. A beginning that is its own reverse: every real quantity is the same at t and -t.
3. A long row of moments: K times are found, one after the other, so that any two moments have at most (K - 1) * sum P^2 in common.
4. No measurement tells more moments apart than (sum sqrt P)^2 / s: the best measurement for equally spaced energies.
"""
import cmath
import math
import random

random.seed(5)

E = [0.0, 1.0, math.sqrt(2), math.sqrt(5), math.pi, 4.4]
w = [random.random() for _ in E]
P = [x / sum(w) for x in w]


def common(P, E, t):
    return sum(p * cmath.exp(1j * e * t) for p, e in zip(P, E))


best = max((abs(common(P, E, 0.05 * n)), 0.05 * n) for n in range(200, 200000))
assert best[0] > 0.97
print(f"1: after the time {best[1]:.0f} the whole is {best[0]:.3f} of what it was")

# A real energy matrix, a real beginning and a real quantity: the law and the beginning are their own reverse.
d = 7
H = [[random.gauss(0, 1) for _ in range(d)] for _ in range(d)]
H = [[(H[i][j] + H[j][i]) / 2 for j in range(d)] for i in range(d)]
X = [[random.gauss(0, 1) for _ in range(d)] for _ in range(d)]
X = [[(X[i][j] + X[j][i]) / 2 for j in range(d)] for i in range(d)]
start = [random.gauss(0, 1) for _ in range(d)]


def apply(A, v):
    return [sum(a * x for a, x in zip(r, v)) for r in A]


def move(v, t):
    """exp(-i t H) v in small steps."""
    n = max(1, int(abs(t) * 8))
    for _ in range(n):
        term, out = v[:], v[:]
        for k in range(1, 14):
            term = [-1j * t / n / k * x for x in apply(H, term)]
            out = [x + y for x, y in zip(out, term)]
        v = out
    return v


def shows(v):
    return sum((x.conjugate() * y).real for x, y in zip(v, apply(X, v)))


row = {t: shows(move(start, t)) for t in (-3.0, -1.1, -0.4, 0.0, 0.4, 1.1, 3.0)}
assert all(abs(row[t] - row[-t]) < 1e-9 for t in row) and abs(row[3.0] - row[0.0]) > 0.1
print("2: before the beginning is like after it")

n = 400
levels = sorted(random.uniform(0, 40) for _ in range(n))
Z = sum(math.exp(-0.1 * e) for e in levels)
Q = [math.exp(-0.1 * e) / Z for e in levels]
G = sum(q * q for q in Q)
K, times = 12, [0.0]
while len(times) < K:
    t = times[-1]
    while True:
        t += 0.37
        if sum(abs(common(Q, levels, t - s)) ** 2 for s in times) <= len(times) * G:
            break
    times.append(t)
worst = max(abs(common(Q, levels, s - t)) ** 2 for s in times for t in times if s != t)
assert worst <= (K - 1) * G
print(f"3: {K} moments up to the time {times[-1]:.1f}, largest overlap {worst:.4f}, bound {(K - 1) * G:.4f}, most that can be told apart {sum(map(math.sqrt, Q)) ** 2:.0f}")

for beta in (0.0, 0.3, 1.0):
    m = 8
    q = [math.exp(-beta * k) for k in range(m)]
    q = [x / sum(q) for x in q]
    bound = sum(map(math.sqrt, q)) ** 2
    # moments at the times 2 pi j / m, measured in the list of states with equal weights and the same phases
    moment = [[math.sqrt(q[k]) * cmath.exp(2j * math.pi * k * j / m) for k in range(m)] for j in range(m)]
    ask = [[cmath.exp(2j * math.pi * k * j / m) / math.sqrt(m) for k in range(m)] for j in range(m)]
    right = sum(abs(sum(x.conjugate() * y for x, y in zip(ask[j], moment[j]))) ** 2 for j in range(m))
    assert abs(right - bound) < 1e-9
print("4: the bound on what can be told apart is reached")
