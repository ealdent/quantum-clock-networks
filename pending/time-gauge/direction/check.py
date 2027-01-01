"""Exact checks with fractions, independent of the Lean files.

1. One step of a movement with rational entries: over a complete list of states every quantity gains as much as it loses.
2. K moments with rational phases: the sum of |common|^2 is at least K^2 times the sum of the squares of the weights.
3. N clocks with two positions: the share of the places where the average hand is at least s is below exp(-N s^2 / 2). N clocks with four positions: the share of the places where the pairs agree with at least c, in any direction, is below 4 exp(-N c / 4).
4. The chances to get from d different states into e different states add up to at most e, forwards and backwards.
5. The small universe with clocks and registers: it does not change, its moments follow each other, and "record i comes with record j" holds exactly if i <= j. Reversed records give the reversed order.
6. A state with an outside time and the mixture of its parts with fixed energies give the same answers to questions inside.
"""
import random
from fractions import Fraction as Q
from itertools import product
from math import comb

random.seed(11)


class C:
    """Complex numbers with rational parts."""

    def __init__(self, a, b=0):
        self.a, self.b = Q(a), Q(b)

    def __add__(self, o):
        return C(self.a + o.a, self.b + o.b)

    def __mul__(self, o):
        return C(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    def conj(self):
        return C(self.a, -self.b)

    def sq(self):
        return self.a ** 2 + self.b ** 2


def total(xs):
    s = C(0)
    for x in xs:
        s = s + x
    return s


def phase():
    m, n = random.randint(-9, 9), random.randint(1, 9)
    return C(Q(m * m - n * n, m * m + n * n), Q(2 * m * n, m * m + n * n))


def turning(d):
    """A rational orthogonal matrix: a product of rational rotations."""
    U = [[Q(int(i == j)) for j in range(d)] for i in range(d)]
    for _ in range(3 * d):
        i, j = random.sample(range(d), 2)
        p = phase()
        U = [[p.a * r[k] - p.b * r[j] if k == i else p.b * r[i] + p.a * r[k] if k == j else r[k] for k in range(d)] for r in U]
    return U


d = 5
for _ in range(5):
    U = turning(d)
    M = [[Q(random.randint(-5, 5)) for _ in range(d)] for _ in range(d)]
    M = [[M[i][j] + M[j][i] for j in range(d)] for i in range(d)]
    gain = [sum(U[i][k] * M[i][j] * U[j][k] for i in range(d) for j in range(d)) - M[k][k] for k in range(d)]
    assert sum(gain) == 0 and any(g > 0 for g in gain) and any(g < 0 for g in gain)
print("1: gains and losses cancel")

for n, K in ((3, 2), (4, 5), (6, 4)):
    w = [Q(random.randint(1, 9)) for _ in range(n)]
    P = [x / sum(w) for x in w]
    z = [[phase() for _ in range(K)] for _ in range(n)]
    both = sum(total(C(P[e]) * z[e][j].conj() * z[e][k] for e in range(n)).sq() for j in range(K) for k in range(K))
    assert both >= K ** 2 * sum(p * p for p in P)
print("2: the moments share at least this much")


def exp_below(x, terms=40):
    """A rational number below exp(-x) for x >= 0: one over an upper bound of exp(x)."""
    s, t = Q(0), Q(1)
    for k in range(terms):
        s += t
        t = t * x / (k + 1)
    return 1 / (s + 2 * t)


for N in (2, 5, 10, 20, 40):
    for up in range(N // 2, N + 1):
        s = Q(2 * up - N, N)
        if s >= 0:
            share = Q(sum(comb(N, m) for m in range(up, N + 1)), 2 ** N)
            assert N * s ** 2 / 2 <= 20 and share <= exp_below(N * s ** 2 / 2)
for N in (2, 4, 8, 16, 24):
    share = {}
    for p in range(N + 1):
        for q in range(N + 1 - p):
            for r in range(N + 1 - p - q):
                c = Q((p - q) ** 2 + (r - (N - p - q - r)) ** 2, N ** 2)
                share[c] = share.get(c, 0) + comb(N, p) * comb(N - p, q) * comb(N - p - q, r)
    assert sum(share.values()) == 4 ** N
    for c in share:
        assert Q(sum(m for d, m in share.items() if d >= c), 4 ** N) <= 4 * exp_below(N * c / 4)
print("3: few places where the clocks agree")

for start, end in ((4, 1), (3, 2), (5, 3)):
    U = turning(d)
    assert sum(U[w][v] ** 2 for v in range(start) for w in range(end)) <= end
    assert sum(U[v][w] ** 2 for v in range(start) for w in range(end)) <= end
print("4: many states do not fit into few")

N, n = 2, 3
label = [((k,) * N, tuple(i <= k for i in range(n + 1))) for k in range(n + 1)]
stairs = {label[k][1]: label[(k + 1) % (n + 1)][1] for k in range(n + 1)}
places = list(product(product(range(n + 1), repeat=N), product((False, True), repeat=n + 1)))


def step(q):
    return tuple((h + 1) % (n + 1) for h in q[0]), stairs.get(q[1], q[1])


assert len({step(q) for q in places}) == len(places)
state = {q: Q(1) for q in label}
assert {step(q): x for q, x in state.items()} == state
assert all(step(label[k]) == label[(k + 1) % (n + 1)] for k in range(n + 1))


def keep(i, x):
    return {q: y for q, y in x.items() if q[1][i]}


for i in range(n + 1):
    for j in range(n + 1):
        assert (keep(i, keep(j, state)) == keep(j, state)) == (i <= j)
mirror = {(q[0], tuple(not r for r in q[1])): x for q, x in state.items()}
for i in range(n + 1):
    for j in range(1, n + 1):
        if i:
            assert (keep(i, keep(j, mirror)) == keep(j, mirror)) == (j <= i)
print("5: a small universe with everything")

E = [0, 1, 1, 2, 2, 2]
X = [[C(random.randint(-4, 4), random.randint(-4, 4)) if E[i] == E[j] else C(0) for j in range(6)] for i in range(6)]
f = [C(random.randint(-3, 3), random.randint(-3, 3)) for _ in range(6)]


def answer(v):
    return total(v[i].conj() * X[i][j] * v[j] for i in range(6) for j in range(6))


u = phase()
power = [C(1), u, u * u]
moved = [power[E[i]] * f[i] for i in range(6)]
parts = total(answer([f[i] if E[i] == e else C(0) for i in range(6)]) for e in (0, 1, 2))
for v in (f, moved):
    assert answer(v).a == parts.a and answer(v).b == parts.b
print("6: an outside time changes no answer inside")
