"""Numbers for the page "Where do the clocks come from?". The patterns are counted exactly with whole numbers. Needs only the standard library."""
import cmath
import math
import random

print("1. Light between two mirrors: how many of the patterns with one energy have fewer than J quanta in one of the lowest waves (Overtones.few, light)")
print("   There are two polarisations, and the frequencies are 1, 2, ..., M times the lowest one. The energy is given in quanta of the lowest wave.")
print("    M   energy      J    share, counted   bound proven   J hf / kT")


def count(top, energy):
    """The number of patterns for every energy up to `energy`: two waves for each of the frequencies 1 to `top`."""
    ways = [1] + [0] * energy
    for f in range(1, top + 1):
        for _ in range(2):
            for e in range(f, energy + 1):
                ways[e] += ways[e - f]
    return ways


for top in (5, 20, 100):
    energy = 20000
    ways = count(top, energy)
    for J in (10, 100, 1000):
        share = 1 - ways[energy - J] / ways[energy]
        C = top * (2 * top - 1)
        bound = J * C / (energy - J + C)
        assert 0 <= share <= bound
        # The temperature of the field: the energy hf over kT is the growth of the entropy for one more quantum.
        cold = math.log(ways[energy]) - math.log(ways[energy - 1])
        print(f"  {top:3d}   {energy}   {J:4d}   {share:.4f}           {min(bound, 1):.4f}         {J * cold:.4f}")
        assert abs(share - (1 - math.exp(-J * cold))) < 0.02 * max(share, 0.01)

print("2. At most energies few patterns are lost (Frequent.most): the losses of all steps together and the entropy at the end")
for top in (20, 100):
    ways = count(top, 20000)
    losses = sum(1 - ways[e] / ways[e + 1] for e in range(20000))
    entropy = math.log(ways[20000])
    assert losses <= entropy
    print(f"   M = {top:3d}: losses {losses:.1f}, entropy {entropy:.1f}, steps 20000")

print("3. Three waves with the frequencies 1, 2 and 3 in a random state with one energy, before and after the comparison (Allwaves.Choir.all, Travels.moves)")
rng = random.Random(5)
E, L, K = 120, 20, 16
rates = {1: 2, 2: 3}


def norm(v):
    return math.sqrt(sum(abs(c) ** 2 for c in v.values()))


def scaled(v, s):
    return {n: s * c for n, c in v.items()}


def lower(v, k):
    """Takes one quantum out of the wave k."""
    return {n[:k] + (n[k] - 1,) + n[k + 1:]: c for n, c in v.items() if n[k] > 0}


def lead(v, k):
    """Takes one quantum out of the wave k and puts its energy into the lowest wave."""
    return {(n[0] + rates[k],) + n[1:k] + (n[k] - 1,) + n[k + 1:]: c for n, c in v.items() if n[k] > 0}


def summed(steps, v, turnback, count, step):
    out = {}
    for l in range(count):
        for n, c in v.items():
            out[n] = out.get(n, 0) + turnback ** l * c / steps
        v = step(v)
    return out


def overlap(u, v):
    return sum(u[n].conjugate() * c for n, c in v.items() if n in u)


def told(v, theta):
    """The state at the time theta, made with the lowest wave alone."""
    w = summed(math.sqrt(K), v, cmath.exp(-1j * theta), K, lambda x: lower(x, 0))
    return scaled(w, 1 / norm(w))


def field(v):
    """The mean field at every place: the hands of the two upper waves, each with half the strength."""
    means = {k: overlap(v, lower(v, k)) for k in (1, 2)}
    return lambda place: sum(cmath.exp(1j * rates[k] * place) * means[k] for k in (1, 2)) / 2


patterns = [(E - 2 * i - 3 * j, i, j) for i in range(E // 2 + 1) for j in range((E - 2 * i) // 3 + 1)]
state = {n: complex(rng.gauss(0, 1), rng.gauss(0, 1)) for n in patterns}
state = scaled(state, 1 / norm(state))
places = [2 * math.pi * k / 8 for k in range(8)]
before = max(abs(mean(y)) for mean in (field(told(state, t)) for t in (0, 1, 2)) for y in places)
found, answers = state, {}
for k in (1, 2):
    # One answer is drawn with its chance.
    options = [summed(L, found, cmath.exp(-2j * math.pi * a / L), L, lambda x: lead(x, k)) for a in range(L)]
    pick = rng.choices(range(L), [norm(o) ** 2 for o in options])[0]
    answers[k], found = cmath.exp(2j * math.pi * pick / L), scaled(options[pick], 1 / norm(options[pick]))


def shape(y):
    return sum(answers[k] * cmath.exp(1j * rates[k] * y) for k in (1, 2)) / 2


print(f"   {len(patterns)} patterns. Largest mean field before the comparison: {before:.3f}")
print("   time   place of the crest (shape)   mean field there   largest distance from the moving shape")
turn = [2 * math.pi * k / 720 for k in range(720)]
crest = max(turn, key=lambda y: abs(shape(y)))
offs = []
for t in (0, 1.5, 3, 4.5):
    # The law turns the hands backwards, so the lowest wave points at -t at the time t.
    mean = field(told(found, -t))
    offs.append(max(abs(mean(y) - shape(y - t)) for y in places))
    top = max(turn, key=lambda y: abs(mean(y)))
    print(f"   {t:.1f}    {top:.2f} ({(crest + t) % (2 * math.pi):.2f})          {abs(mean(top)):.3f}              {offs[-1]:.3f}")
assert before < 0.15 and max(offs) < 0.3

print("4. Two counters in a square room, in a state that never changes (Anyroom.counters)")
print("   No two of the frequencies need to fit together. Every standing wave has the same number of quanta. The counters see frequencies around a middle one.")
top, middle = 40, 14.0
odd = range(1, top + 1)
waves = [(p, q, math.hypot(p, q)) for p in odd for q in odd]
seen = [math.exp(-(f / middle) ** 2 / 2) for _, _, f in waves]


def amplitude(x, y):
    """The strength of each standing wave at the place x, y. The side of the room has the length pi, and light goes 1 in the time 1."""
    a, b = [math.sin(p * x) for p in range(top + 1)], [math.sin(q * y) for q in range(top + 1)]
    return [s * a[p] * b[q] for s, (p, q, _) in zip(seen, waves)]


def together(first, second, t):
    """The chance of both counts, divided by the product of the two chances. Exact for this state."""
    link = sum(u * v * cmath.exp(-1j * f * t) for u, v, (_, _, f) in zip(first, second, waves))
    alike = sum((u * v) ** 2 for u, v in zip(first, second))
    return 1 + (abs(link) ** 2 - alike) / (sum(u * u for u in first) * sum(v * v for v in second))


start = (math.pi / 2, math.pi / 2)
first = amplitude(*start)
distances = [0.02 * k for k in range(1, 75)]
targets = [amplitude(start[0] + d, start[1]) for d in distances]
print("   time after the first count   distance at which a second count is most likely   chance there, against chance far from it")
for t in (0.3, 0.6, 0.9, 1.2):
    values = [together(first, v, t) for v in targets]
    best = max(range(len(values)), key=values.__getitem__)
    print(f"   {t:.1f}                          {distances[best]:.2f}                                             {values[best]:.3f}   {values[max(best - 25, 0) if best >= 25 else best + 25]:.3f}")
    assert abs(distances[best] - t) < 0.1

# The average over classical waves with random angles gives the same (Anyroom.counters).
some = rng.sample(range(len(waves)), 12)
u, v = [first[i] for i in some], [targets[30][i] for i in some]
link = sum(a * b * cmath.exp(-0.9j * waves[i][2]) for a, b, i in zip(u, v, some))
exact = sum(a * a for a in u) * sum(b * b for b in v) + abs(link) ** 2 - sum((a * b) ** 2 for a, b in zip(u, v))
drawn, tries = 0.0, 40000
for _ in range(tries):
    w = [cmath.exp(2j * math.pi * rng.random()) for _ in some]
    one = sum(a * c for a, c in zip(u, w))
    two = sum(b * c * cmath.exp(-0.9j * waves[i][2]) for b, c, i in zip(v, w, some))
    drawn += abs(one * two) ** 2 / tries
print(f"   Check with 12 of the waves: the chance of both counts is {exact:.4f} in the state and {drawn:.4f} on average over {tries} classical waves")
assert abs(drawn / exact - 1) < 0.05
