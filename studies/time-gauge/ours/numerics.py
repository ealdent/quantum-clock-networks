"""Numbers for the page "Does this hold for our universe?".

1. A small universe with noisy clocks: the errors in Realclocks.time, computed and compared with the bounds.
2. A universe with one fixed clock that is not sharp and something else that turns: the errors in Within.time.
3. What the bounds give for the time scales of national laboratories.
4. Two clocks with a lowest energy in a state that never changes, and the history that comes out: the errors in Unfolds.Crowd.history.
5. What Loosely.Loose.history gives for the time scales of national laboratories.
Plain Python, a few seconds.
"""
import cmath
import math
import random

TAU = 2 * math.pi
random.seed(20261230)


def turn(x):
    return cmath.exp(1j * x)


def norm(v):
    return math.sqrt(sum(abs(x) ** 2 for x in v))


def act(m, v):
    return [sum(m[i][j] * v[j] for j in range(len(v))) for i in range(len(v))]


def times(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b))] for i in range(len(a))]


def inner(u, v):
    return sum(x.conjugate() * y for x, y in zip(u, v))


D, LABELS, CLOCKS = 3, 720, 4
PHI = [0.6 + 0j, 0.48j, 0.64 + 0j]


def near_one(size):
    """A matrix of length at most one that is close to 1: a product of small turns of two coordinates and phases."""
    m = [[turn(random.gauss(0, size)) if i == j else 0j for j in range(D)] for i in range(D)]
    for i in range(D):
        j = (i + 1) % D
        c, s = math.cos(x := random.gauss(0, size)), math.sin(x)
        r = [[1 + 0j if a == b else 0j for b in range(D)] for a in range(D)]
        r[i][i], r[j][j], r[i][j], r[j][i] = c, c, -s, s
        m = times(r, m)
    return m


def universe(size):
    """The hand of each clock at each label: the angle of the label times something close to 1."""
    return [[[[turn(TAU * t / LABELS) * x for x in row] for row in near_one(size)] for t in range(LABELS)] for _ in range(CLOCKS)]


def quality(clocks):
    return max(norm([x - turn(TAU * t / LABELS) * y for x, y in zip(act(c[t], PHI), PHI)]) for c in clocks for t in range(LABELS))


def steps(clocks, K):
    """The even part of the common hand is the hand of the label times one matrix. These are its powers on PHI, with length one."""
    m = [[sum(turn(-TAU * t / LABELS) * c[t][i][j] for c in clocks for t in range(LABELS)) / (CLOCKS * LABELS) for j in range(D)] for i in range(D)]
    v, out = PHI, []
    for _ in range(K):
        out.append([x / norm(v) for x in v])
        v = act(m, v)
    return out


def moment(rungs, theta):
    """The moment as a list of vectors, one for each label. Averages over the labels are its inner products."""
    K = len(rungs)
    return [[sum(turn(l * (TAU * t / LABELS - theta)) * rungs[l][i] for l in range(K)) / math.sqrt(K) for i in range(D)] for t in range(LABELS)]


print("1. Four noisy clocks, 720 labels")
print("   noise   delta    K   largest overlap   clock error (bound)   everything else (bound)")
worst = 0.0
for size, K in ((0.0005, 8), (0.0005, 24), (0.002, 24), (0.005, 12)):
    clocks = universe(size)
    d = quality(clocks)
    assert (K - 1) * d < 1
    rungs = steps(clocks, K)
    ms = {k: moment(rungs, TAU * k / K) for k in (0, 1, K // 2)}

    def average(u, v):
        return sum(inner(a, b) for a, b in zip(u, v)) / LABELS

    overlap = max(abs(average(ms[a], ms[b]) - (a == b)) for a in ms for b in ms)
    err = 0.0
    for k, m in ms.items():
        for c in clocks:
            diff = [[x - turn(TAU * k / K) * y for x, y in zip(act(c[t], m[t]), m[t])] for t in range(LABELS)]
            err = max(err, math.sqrt(sum(norm(v) ** 2 for v in diff) / LABELS))
    bound = (4 * (K - 1) + 1) * d + 2 / math.sqrt(K)
    # Something else: the chance of a yes to a question that changes slowly with the label.
    ask = []
    for t in range(LABELS):
        a = 0.3 * math.sin(TAU * t / LABELS)
        w = [math.cos(a), 1j * math.sin(a), 0j]
        ask.append([[w[i] * w[j].conjugate() for j in range(D)] for i in range(D)])
    chance = [inner(PHI, act(ask[t], PHI)) for t in range(LABELS)]
    other, other_bound = 0.0, 0.0
    for k, m in ms.items():
        s = round(k * LABELS / K) % LABELS
        shown = sum(inner(m[t], act(ask[t], m[t])) for t in range(LABELS)) / LABELS
        here = abs(shown - chance[s])
        best = min(max(abs(chance[t] - chance[s]) for t in range(LABELS) if abs(turn(TAU * t / LABELS) - turn(TAU * s / LABELS)) <= r) + 4 * (K - 1) * d + 16 / (K * r) for r in (0.1, 0.2, 0.5, 1, 1.5, 2))
        assert here <= best
        other, other_bound = max(other, here), max(other_bound, best)
    print(f"   {size:<7} {d:.4f}  {K:3d}   {overlap:.1e}           {err:.3f} ({bound:.3f})         {other:.3f} ({other_bound:.3f})")
    assert overlap < 1e-9 and err <= bound
    worst = max(worst, err / bound)
print(f"   The clock error reaches at most {100 * worst:.0f} % of its bound.")

print("2. One fixed clock with a hand that is not sharp, and a needle that turns three times (Within.time)")
print("   spread   delta    K   weight of a moment   clock (bound)      needle (bound)")
MARKS, STEPS = 360, 360
for spread, K in ((0.3, 40), (1.0, 20), (2.0, 10)):
    # The clock at the time t is a wave around the mark t. The needle has two levels and turns, also a little at random with the clock.
    reach = range(-12, 13)
    wave = [math.exp(-(x / spread) ** 2 / 4) for x in reach]
    size = math.sqrt(sum(a * a for a in wave))
    wave = [a / size for a in wave]
    d = math.sqrt(sum(a * a * abs(turn(TAU * x / MARKS) - 1) ** 2 for a, x in zip(wave, reach)))
    yes = [math.cos(1.5 * TAU * t / STEPS) ** 2 for t in range(STEPS)]

    def kernel(k):
        return [abs(sum(turn(TAU * l * (y / MARKS - k / K)) for l in range(K))) ** 2 / K for y in range(MARKS)]

    worst_weight = worst_clock = worst_needle = needle_bound = 0.0
    for k in range(0, K, max(1, K // 8)):
        w = kernel(k)
        z = turn(TAU * k / K)
        weight = clock = needle = 0.0
        for t in range(STEPS):
            for a, x in zip(wave, reach):
                y = (t + x) % MARKS
                part = a * a * w[y] / STEPS
                weight += part
                clock += part * abs(turn(TAU * y / MARKS) - z) ** 2
                needle += part * yes[t]
        s = k * STEPS / K
        here = math.cos(1.5 * TAU * s / STEPS) ** 2
        best = min(max(abs(yes[t] - here) for t in range(STEPS) if abs(turn(TAU * t / STEPS) - turn(TAU * s / STEPS)) <= r) + 16 / (K * r) + 3 * (K - 1) * d for r in (0.05, 0.1, 0.2, 0.5, 1, 1.5, 2))
        assert abs(weight - 1) <= 3 * (K - 1) * d + 1e-9
        assert abs(needle - here) <= best
        worst_weight, worst_clock = max(worst_weight, abs(weight - 1)), max(worst_clock, math.sqrt(clock))
        worst_needle, needle_bound = max(worst_needle, abs(needle - here)), max(needle_bound, best)
    bound = (2 * K - 1) * d + 2 / math.sqrt(K)
    assert worst_clock <= bound and (K - 1) * d <= 1
    print(f"   {spread:4.1f}   {d:.4f}  {K:3d}   1 +- {worst_weight:.1e}          {worst_clock:.3f} ({bound:.3f})      {worst_needle:.3f} ({needle_bound:.3f})")

print("3. Time scales of laboratories, taken to show the time up to 10 ns for 30 days (Within.time)")
T, tau = 30 * 86400.0, 1e-8
d = TAU * tau / T
print(f"   delta = {d:.2e}, so (K - 1) delta <= 1 allows up to {1 / d:.1e} moments, {TAU * tau * 1e9:.0f} ns apart")
for K, reach in ((1e6, 3600.0), (1e8, 60.0), (1e10, 1.0), (1e11, 0.1)):
    r = 2 * math.sin(math.pi * reach / T)
    print(f"   K = {K:.0e}: moments {T / K:.2g} s apart, clocks {(2 * K - 1) * d + 2 / math.sqrt(K):.1e} rad, chances up to {3 * (K - 1) * d + 16 / (K * r):.1e} plus their change within {reach:g} s")
print(f"   If the universe moves on by one second, no chance changes by more than {2 / T:.0e}.")

print("4. No history given: two clocks with a lowest energy in a state that never changes (Unfolds.Crowd.history)")
print("   levels   K   delta    eps      (K-1) delta + eps   clock (bound)     mixture (bound)     chance of the whole state")
# A state of total energy E is a list a with a[m] in front of |m> |E - m>. Each hand lowers the energy of its clock by one step.
for levels, K, width in ((400, 4, 50), (2000, 16, 250), (6000, 48, 700)):
    top = levels - 1
    a = [math.exp(-(((m - top / 2) / width) ** 2) / 4) for m in range(levels)]
    size = math.sqrt(sum(x * x for x in a))
    start = [x / size for x in a]

    def first(a):
        return a[1:] + [0.0]

    def second(a, total):
        return [x if total - m >= 1 else 0.0 for m, x in enumerate(a)]

    d = math.sqrt(sum((x - y) ** 2 for x, y in zip(first(start), second(start, top))))
    eps = 0.0
    for hand in (0, 1):
        a = start
        for l in range(K - 1):
            a = first(a) if hand == 0 else second(a, top - l)
        eps = max(eps, math.sqrt(max(0.0, 1 - sum(x * x for x in a))))
    rungs = [start]
    for l in range(K - 1):
        rungs.append([(x + y) / 2 for x, y in zip(first(rungs[-1]), second(rungs[-1], top - l))])
    # Steps with different total energy are at right angles, so every length is a sum over the steps.
    weight = sum(x * x for a in rungs for x in a) / K
    fits = (K - 1) * d + eps
    assert fits <= 0.5 and abs(weight - 1) <= fits
    # The clock in the moment z = 1. All other moments are the same up to the law.
    off = 0.0
    for hand in (0, 1):
        moved = [first(a) if hand == 0 else second(a, top - l) for l, a in enumerate(rungs)]
        gap = sum(x * x for x in rungs[0]) + sum(x * x for x in moved[-1])
        gap += sum((x - y) ** 2 for l in range(K - 1) for x, y in zip(moved[l], rungs[l + 1]))
        off = max(off, math.sqrt(gap / K / weight))
    clock_bound = 2 * (math.sqrt(K) * d + 2 / math.sqrt(K))
    # A question about the second clock alone: is its energy below the middle?
    ask = lambda a, l: sum(x * x for m, x in enumerate(a) if top - l - m < top / 2)
    mixed = abs(sum(ask(a, l) for l, a in enumerate(rungs)) / K / weight - ask(start, 0))
    assert off <= clock_bound and mixed <= 4 * fits
    # Whoever reaches both clocks: the chance of the whole state in the mixture of its moments is one over K.
    print(f"   {levels:5d}   {K:3d}   {d:.4f}   {eps:.1e}   {fits:.3f}               {off:.3f} ({clock_bound:.3f})     {mixed:.1e} ({4 * fits:.2f})      {1 / K:.3f}")

print("5. The same time scales in a state that never changes, with 10 ns in 30 days for delta and gamma (Loosely.Loose.history)")
gamma = d = TAU * 10e-9 / (30 * 86400)
for K in (1e5, 1e6, 1e7):
    slip = math.sqrt(K) * (K + 1) * gamma
    fits = (K - 1) * d + slip
    assert fits <= 0.5
    print(f"   K = {K:.0e}: moments {30 * 86400 / K:.2g} s apart, law {2 * slip:.1e}, clocks {2 * (math.sqrt(K) * d + 2 / math.sqrt(K)):.1e} rad, chances {4 * fits:.1e}")

print("6. Two clocks that know nothing of each other, before and after they are compared (Matched)")
print("   marks L   K   disagreement before   mean square after (bound)   needle at 0, 1/4, 1/2 of the first clock: before   after")
# The state |5> |B> |0> + |5> |B - 1> |1>: a clock at a fixed energy, a clock and a needle with two levels. The total energy is fixed.
for L, K in ((64, 8), (1024, 32), (8192, 64)):
    high = L + K + 5
    state = {(5, high, 0): math.sqrt(0.5), (5, high - 1, 1): math.sqrt(0.5)}
    lower = lambda v, i: {tuple(x - (j == i) for j, x in enumerate(k)): c for k, c in v.items() if k[i] >= 1}
    raise_ = lambda v, i: {tuple(x + (j == i) for j, x in enumerate(k)): c for k, c in v.items()}
    dot = lambda u, v: sum(c.conjugate() * v[k] for k, c in u.items() if k in v)
    gap = lambda u, v, w: math.sqrt(sum(abs(u.get(k, 0) - w * v.get(k, 0)) ** 2 for k in {**u, **v}))
    before = gap(lower(state, 1), lower(state, 0), 1)
    assert abs(dot(lower(state, 0), lower(state, 1))) == 0
    rungs = [state]
    for l in range(L - 1):
        rungs.append(raise_(lower(rungs[-1], 1), 0))

    def left(w):
        out = {}
        for l, v in enumerate(rungs):
            c = w.conjugate() ** l / L
            for k, x in v.items():
                out[k] = out.get(k, 0) + c * x
        return out

    # The rungs are at right angles here, so all outcomes have the same chance and the same disagreement. Three of them are computed.
    worst = 0.0
    for k in (0, 1, L // 3):
        w = turn(TAU * k / L)
        chi = left(w)
        assert abs(norm(chi.values()) ** 2 - 1 / L) < 1e-9
        assert gap(lower(chi, 1), lower(chi, 0), w) <= 2 / L + 1e-12
        worst = max(worst, L * gap(lower(chi, 1), lower(chi, 0), w) ** 2)
    assert worst <= 4 / L + 1e-12
    found = {k: c * math.sqrt(L) for k, c in left(1 + 0j).items()}

    def told(v, theta):
        # The chance of the needle if the first clock alone is asked for the time theta.
        psi = {}
        for l in range(K):
            c = turn(-theta * l) / math.sqrt(K)
            for k, x in v.items():
                psi[k] = psi.get(k, 0) + c * x
            v = lower(v, 0)
        size = norm(psi.values()) ** 2
        return sum(abs(psi.get((m, n, 0), 0) + psi.get((m, n, 1), 0)) ** 2 / 2 for m, n in {k[:2] for k in psi}) / size

    quarters = (0, TAU / 4, TAU / 2)
    earlier, later = [told(state, t) for t in quarters], [told(found, t) for t in quarters]
    assert all(abs(x - 0.5) < 1e-12 for x in earlier) and later[0] > 0.9 and later[2] < 0.1
    show = lambda xs: ", ".join(f"{x:.3f}" for x in xs)
    print(f"   {L:7d}  {K:2d}   {before:.3f}                 {worst:.1e} ({4 / L:.1e})         {show(earlier)}     {show(later)}")

print("7. Two clocks that gain and lose, compared with the best number of marks: 10 ns in 30 days for rho and gamma (Meddled.Shaken.time)")
print("   K    marks L    total error (bound)")


def total(K, L, d, e, g):
    # The bound of Shaken.time for eps = 0 and the smallest c.
    return 4 / (L * d * d) + K / (L * e * e) + 4 * ((K - 1) * d + e) + 8 * math.sqrt(K * L) * (g + (L + K / 2) * g)


g = TAU * 1e-8 / (30 * 86400)
for K in (10, 100, 1000):
    best = (math.inf, 0)
    for step in range(400, 1100):
        # For given L the best delta and eps' are known, because each stands in two terms only.
        L = 10 ** (step / 100)
        d, e = (2 / (L * (K - 1))) ** (1 / 3), (K / (2 * L)) ** (1 / 3)
        best = min(best, (total(K, L, d, e, g), L, (K - 1) * d + e))
    assert abs(best[0] - {10: 0.21, 100: 0.85, 1000: 3.5}[K]) < 0.05
    note = "" if best[2] <= 0.25 and best[0] < 1 else "   says nothing"
    print(f"   {K:4d}   {best[1]:.1e}    {best[0]:.2f}{note}")

print("8. Any clocks with any rates, 10 ns in 30 days for rho and gamma (Anyclocks.Runs.histories)")
print("   clocks n   error x of the readings   steps L   total error (bound)")
for n in (2, 10, 100, 1000):
    # The bound is 2 x + 2 (rho + n L gamma) with L = 4 n / x^3. It is smallest at x^4 = 12 n^2 gamma.
    x = (12 * n * n * g) ** 0.25
    L = math.ceil(4 * n / x ** 3)
    print(f"   {n:4d}       {x:.4f}                    {L:.1e}   {2 * x + 2 * (g + n * L * g):.4f}")
    assert 2 * x + 2 * (g + n * L * g) < 0.07
