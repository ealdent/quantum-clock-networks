"""An evaporating black hole as a clock: numbers for Remaining.lean and Hawking.lean.

1. The hole of `Remaining.hole`: N quanta, each makes the hole smaller and hotter. The chances are computed
   by solving the equation in `Remaining.Chances`, and the scatter and the error of the hand are compared
   with the bounds `Life.scatter` and `hole`.
2. A hole whose quanta have random energies, simulated and compared with `Hawking.Hole.scatter`.
3. A black hole with the mass of the sun.
Plain Python, a few seconds.
"""
import cmath
import math
import random

random.seed(20261230)
TAU = 2 * math.pi


def solve(N, marks):
    """The chances p[n] at the times in `marks`, for a hole with the average life 1."""
    left = [(1 - n / N) ** 1.5 for n in range(N + 1)]
    rate = [1 / (left[n] - left[n + 1]) for n in range(N)] + [0.0]

    def flow(p):
        return [-rate[0] * p[0]] + [rate[n - 1] * p[n - 1] - rate[n] * p[n] for n in range(1, N + 1)]

    p, t, out = [1.0] + [0.0] * N, 0.0, []
    for m in marks:
        steps = max(1, math.ceil((m - t) * max(rate) / 1.5))
        h = (m - t) / steps
        for _ in range(steps):
            a = flow(p)
            b = flow([x + h / 2 * y for x, y in zip(p, a)])
            c = flow([x + h / 2 * y for x, y in zip(p, b)])
            d = flow([x + h * y for x, y in zip(p, c)])
            p = [x + h / 6 * (y + 2 * z + 2 * u + v) for x, y, z, u, v in zip(p, a, b, c, d)]
        t = m
        out.append((m, p))
    return left, out


print("1. Every quantum changes the hole (average life = 1)")
print("      N   time   scatter   bound     error of the hand   8/sqrt(N)")
for N in (100, 300):
    left, out = solve(N, (0.1, 0.5, 0.9, 0.99, 0.999))
    for t, p in out:
        assert abs(sum(p) - 1) < 1e-9 and min(p) > -1e-9
        scatter = sum(x * (1 - h - t) ** 2 for x, h in zip(p, left))
        hand = math.sqrt(sum(x * abs(cmath.exp(1j * TAU * (1 - h)) - cmath.exp(1j * TAU * t)) ** 2 for x, h in zip(p, left)))
        bound = 1.5 / N * t
        assert scatter <= bound + 1e-12
        assert hand <= 8 / math.sqrt(N)
        print(f"   {N:4d}  {t:5.3f}  {scatter:.2e}  {bound:.2e}      {hand:.3f}            {8 / math.sqrt(N):.3f}")

Y = 4.0  # mean square of the energy of a quantum divided by the mean, in units of the temperature
print("2. Random energies: a quantum has the temperature times a random number of mean 3 (simulation)")
for S, holes in ((300, 300), (3000, 100)):
    E0 = math.sqrt(S / (4 * math.pi))
    life = E0 ** 3 / 3
    marks = (0.1, 0.5, 0.9, 0.99)
    seen = [[] for _ in marks]
    for _ in range(holes):
        E, t, k = E0, 0.0, 0
        while k < len(marks):
            heat = 1 / (8 * math.pi * E)
            gone = 4 * math.pi * E * E < 3
            wait = math.inf if gone else random.expovariate(1 / (3 * heat * E * E))
            while k < len(marks) and t + wait > marks[k] * life:
                seen[k].append((0.0 if gone else E) ** 3 / 3 / life)
                k += 1
            t += wait
            E -= heat * random.gammavariate(3, 1)
    for m, xs in zip(marks, seen):
        miss = math.sqrt(sum((1 - x - m) ** 2 for x in xs) / len(xs))
        end = math.sqrt(3 / S) ** 3  # the reading stops at the entropy 3
        bound = math.sqrt(9 * Y / (2 * S) + 2 * end)
        assert miss <= bound
        print(f"   entropy {S:5d}, time {m:4.2f}: typical error {miss:.4f} of the life, that is {miss * math.sqrt(S):.1f}/sqrt(S), bound {bound:.4f}")

print("3. A black hole with the mass of the sun")
G, c, hbar, kB, M, year = 6.674e-11, 2.998e8, 1.0546e-34, 1.381e-23, 1.989e30, 3.156e7
S = 4 * math.pi * G * M * M / (hbar * c)
life = 5120 * math.pi * G ** 2 * M ** 3 / (hbar * c ** 4) / year
N = S / 4
print(f"   entropy {S:.1e}, life about {life:.0e} years, about {N:.0e} quanta if each takes 4 units of entropy")
print(f"   error of the hand at most {8 / math.sqrt(N):.0e}, moments up to {math.sqrt(N) / 8:.0e}")
print(f"   with random energies like the light of a black body: at most {TAU * math.sqrt(9 * 3.83 / (2 * S)):.0e}")
print(f"   the first bound as a time: about {8 / math.sqrt(N) / TAU * life:.0e} years")
