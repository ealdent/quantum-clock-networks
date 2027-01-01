"""Floating-point checks, independent of the Lean files. The clocks have two levels, and a basic state is a set of clocks.

1. The state with equal amplitudes is a sum of K moments that can be told apart, each with the hands at its own mark, and the counting energy moves them on.
2. Asking half of the clocks: the answers are a measurement, and the other half points at the answer.
3. Random states with the same energy have almost no agreement.
4. Gravity between clocks at random places: the agreement goes to zero as the total energy becomes exact, and it obeys the bound 2 kappa / Delta.
5. Exchange against gravity: the state with the lowest energy regains the agreement when the exchange grows, and it obeys the lower bound.
"""
import cmath
import math
import random
from itertools import combinations

random.seed(7)
N, n = 10, 5
FULL = {m: [frozenset(c) for c in combinations(range(N), m)] for m in range(N + 1)}


def norm2(x):
    return sum(abs(v) ** 2 for v in x.values())


def inner(x, y):
    return sum(v.conjugate() * y[s] for s, v in x.items() if s in y)


def scale(c, x):
    return {s: c * v for s, v in x.items()}


def add(*xs):
    out = {}
    for x in xs:
        for s, v in x.items():
            out[s] = out.get(s, 0) + v
    return out


def hand(x, clocks=range(N)):
    """Average hand of some clocks."""
    clocks = set(clocks)
    out = {}
    for s, v in x.items():
        for i in s & clocks:
            t = s - {i}
            out[t] = out.get(t, 0) + v / len(clocks)
    return out


def agreement(x):
    return norm2(hand(x)) / norm2(x)


even = {s: 1 / math.sqrt(len(FULL[n])) for s in FULL[n]}
c = agreement(even)
assert abs(c - n * (N - n + 1) / N ** 2) < 1e-12

# 1
K = 3
rungs, x = [], even
for _ in range(K):
    rungs.append(scale(1 / math.sqrt(norm2(x)), x))
    x = hand(x)


def moment(theta):
    return scale(1 / math.sqrt(K), add(*(scale(cmath.exp(-1j * l * theta), e) for l, e in enumerate(rungs))))


ms = [moment(2 * math.pi * k / K) for k in range(K)]
for i in range(K):
    for j in range(K):
        assert abs(inner(ms[i], ms[j]) - (i == j)) < 1e-12
back = scale(1 / math.sqrt(K), add(*ms))
assert norm2(add(back, scale(-1, even))) < 1e-24
least = (1 - 1 / K) * math.sqrt(c - (K - 1) / N)
lengths = []
for th in (0.0, 0.7, 2.1, 4.4):
    h = inner(moment(th), hand(moment(th))) * cmath.exp(-1j * th)
    assert abs(h.imag) < 1e-12 and h.real >= least
    lengths.append(h.real)
    t = 0.9
    moved = {s: cmath.exp(1j * t * len(s)) * v for s, v in moment(th).items()}
    assert norm2(add(moved, scale(-cmath.exp(1j * t * n), moment(th + t)))) < 1e-24
print(f"1: {K} moments of {N} clocks, hand {lengths[0]:.4f}, at least {least:.4f}")

# 2
A, B = range(0, N // 2), range(N // 2, N)
K2 = 6
powers, x = [], even
for _ in range(K2):
    powers.append(x)
    x = hand(x, A)
Q = sum(norm2(p) for p in powers)
chance = 0
for k in range(K2):
    th = 2 * math.pi * k / K2
    y = add(*(scale(cmath.exp(-1j * l * th), p) for l, p in enumerate(powers)))
    assert abs(norm2(y) - Q) < 1e-12
    chance += norm2(y) / K2 ** 2
    other = inner(y, hand(y, B)) / Q * cmath.exp(-1j * th)
    delta = math.sqrt(norm2(add(hand(even, A), scale(-1, hand(even, B)))))
    assert abs(other - (1 - 1 / Q)) <= K2 * delta and abs(other.imag) < 1e-12 and other.real > 0.1
assert chance <= 1
print(f"2: after each answer of one half, the other half points at it with the length {other.real:.4f}")

# 3
got = []
for _ in range(200):
    r = {s: complex(random.gauss(0, 1), random.gauss(0, 1)) for s in FULL[n]}
    got.append(agreement(r))
mean = sum(got) / len(got)
assert abs(mean - n / N ** 2) < 0.004 and mean < 1 / N and max(got) < c / 2
print(f"3: agreement {c:.3f} in the even state, {mean:.3f} on average over random states, bound {1 / N:.3f}")

# 4
place = [[random.random() for _ in range(3)] for _ in range(N)]
g = [[0 if k == l else 1 / math.dist(place[k], place[l]) for l in range(N)] for k in range(N)]
energy = {s: -sum(g[k][l] for k, l in combinations(sorted(s), 2)) for s in FULL[n]}
gap = min(abs(energy[u | {i}] - energy[u | {j}]) for u in FULL[n - 1] for i, j in combinations([i for i in range(N) if i not in u], 2))
assert gap > 0
E = sorted(energy.values())[len(energy) // 2]
row = []
for width in (100.0, 10.0, 3.0, 1.0, 0.3, 0.1, 0.01):
    y = {s: math.exp(-((energy[s] - E) / width) ** 2) for s in FULL[n]}
    y = scale(1 / math.sqrt(norm2(y)), y)
    kappa = math.sqrt(sum(((energy[s] - E) * v) ** 2 for s, v in y.items()))
    for i, j in ((0, 1), (2, 7)):
        a = sum(y[u | {i}] * y[u | {j}] for u in FULL[n - 1] if i not in u and j not in u)
        d = min(abs(energy[u | {i}] - energy[u | {j}]) for u in FULL[n - 1] if i not in u and j not in u)
        assert a <= 2 * kappa / d + 1e-12
    row.append((kappa, agreement(y) - n / N ** 2))
assert row[0][1] > 0.2 and row[-1][1] < 0.02
print("4: uncertainty of the energy and agreement of different clocks: " + ", ".join(f"{k:.3f} {a:.3f}" for k, a in row))

# 5
low, high = min(energy.values()), max(energy.values())
sigma = high - low
links = {s: [(s - {i}) | {j} for i in s for j in range(N) if j not in s] for s in FULL[n]}


def apply(J, x):
    return {s: (energy[s] - J * n / N) * v - J / N * sum(x[t] for t in links[s]) for s, v in x.items()}


def lowest(J, steps=250):
    """Lowest state by steps in the span of the state, its gradient and the last step."""
    x = dict(even)
    last = None
    for _ in range(steps):
        hx = apply(J, x)
        e = sum(x[s] * hx[s] for s in x)
        basis = [x]
        for y in ({s: hx[s] - e * x[s] for s in x}, last):
            if y is None:
                continue
            for b in basis:
                p = sum(b[s] * y[s] for s in b)
                y = {s: y[s] - p * b[s] for s in y}
            m = math.sqrt(sum(v * v for v in y.values()))
            if m > 1e-9:
                basis.append({s: v / m for s, v in y.items()})
        images = [apply(J, b) for b in basis]
        M = [[sum(b[s] * h[s] for s in b) for h in images] for b in basis]
        shift = max(sum(abs(v) for v in r) for r in M)
        w = [1.0] + [0.0] * (len(basis) - 1)
        for _ in range(400):
            w = [shift * w[i] - sum(M[i][j] * w[j] for j in range(len(w))) for i in range(len(w))]
            m = math.sqrt(sum(v * v for v in w))
            w = [v / m for v in w]
        new = {s: sum(w[i] * basis[i][s] for i in range(len(basis))) for s in x}
        last = {s: new[s] - w[0] * x[s] for s in x}
        m = math.sqrt(sum(v * v for v in new.values()))
        x = {s: v / m for s, v in new.items()}
    hx = apply(J, x)
    return x, sum(x[s] * hx[s] for s in x)


rows = []
for ratio in (0, 0.25, 0.5, 1, 2, 4, 8, 16, 32):
    J = ratio * sigma / N
    x, e = lowest(J)
    he = apply(J, even)
    assert e <= sum(even[s] * he[s] for s in even) + 1e-9
    a = agreement(x)
    if J:
        assert a >= c - sigma / (J * N) - 1e-9
    rows.append((ratio, a))
assert rows[0][1] < 0.06 and rows[-1][1] > 0.9 * c
print("5: strength of the exchange over the spread by gravity, and agreement in the lowest state: " + ", ".join(f"{r:g} {a:.3f}" for r, a in rows))
print("PASS")
