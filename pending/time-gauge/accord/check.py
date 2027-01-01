"""Exact checks with fractions, independent of the Lean files. All clocks have two levels, and a basic state is a set of clocks.

1. The agreement of the pairs in the state with equal amplitudes is n (N - n + 1) / N^2.
2. Over an orthogonal list of all states with n quanta the agreement adds up to C(N, n) n / N^2, which is at most C(N, n) / N.
3. If a quantum moves from clock j to clock i, the energy of gravity changes by the difference of the attractions of the other quanta.
4. At places without a coincidence every such move changes the energy, and a state with one exact energy is then a single set, in which no two clocks agree.
5. Clocks that are set alike, each by itself, agree with 1/N of the chance to be in the upper level plus (1 - 1/N) |alpha|^2. This is the average of the agreements in the parts with a fixed number of quanta.
"""
from fractions import Fraction as Q
from itertools import combinations
from math import comb


def agreement(N, state):
    """Sum over i, j of <a_i x, a_j x> over N^2, from squares only: the sum of all hands applied to the state. `state` maps sets to rational amplitudes."""
    out = {}
    for s, x in state.items():
        for i in s:
            t = s - {i}
            out[t] = out.get(t, Q(0)) + x
    return sum((y * y for y in out.values()), Q(0)) / N ** 2 / sum(x * x for x in state.values())


for N in range(1, 10):
    for n in range(N + 1):
        sets = [frozenset(c) for c in combinations(range(N), n)]
        assert agreement(N, {s: Q(1) for s in sets}) == Q(n * (N - n + 1), N ** 2)
        total = sum(agreement(N, {s: Q(1)}) for s in sets)
        assert total == Q(comb(N, n) * n, N ** 2) <= Q(comb(N, n), N)
print("1, 2: agreement of the pairs, up to 9 clocks")

N = 8
place = [Q(p) for p in (0, 1, 3, 7, 12, 20, 30, 44)]
g = [[Q(0) if k == l else 1 / abs(place[k] - place[l]) for l in range(N)] for k in range(N)]


def energy(s, w=Q(5)):
    return w * len(s) - sum(g[k][l] for k, l in combinations(sorted(s), 2))


for n in range(2, N):
    levels = {}
    for c in combinations(range(N), n):
        levels.setdefault(energy(frozenset(c)), []).append(frozenset(c))
    for m in combinations(range(N), n - 1):
        u = frozenset(m)
        free = [i for i in range(N) if i not in u]
        for i, j in combinations(free, 2):
            d = energy(u | {i}) - energy(u | {j})
            assert d == sum(g[j][k] for k in u) - sum(g[i][k] for k in u)
            assert d != 0
    for sets in levels.values():
        for a, b in combinations(sets, 2):
            assert len(a & b) < n - 1
print("3, 4: a move of one quantum always changes the energy of gravity")

for N in range(1, 8):
    for x0, x1 in ((Q(1), Q(1)), (Q(3), Q(4)), (Q(2), Q(-1))):
        sets = [frozenset(c) for n in range(N + 1) for c in combinations(range(N), n)]
        state = {s: x1 ** len(s) * x0 ** (N - len(s)) for s in sets}
        whole = sum(x * x for x in state.values())
        up, alpha = x1 ** 2 / (x0 ** 2 + x1 ** 2), x0 * x1 / (x0 ** 2 + x1 ** 2)
        c = agreement(N, state)
        assert c == up / N + (1 - Q(1, N)) * alpha ** 2
        parts = [{s: x for s, x in state.items() if len(s) == n} for n in range(N + 1)]
        assert c == sum(sum(x * x for x in p.values()) / whole * agreement(N, p) for p in parts)
print("5: clocks that are set alike, and the parts with a fixed energy")
print("PASS")
