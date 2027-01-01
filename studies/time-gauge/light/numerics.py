"""Numbers for the page "Where do the clocks come from?". The patterns are counted exactly with whole numbers. Needs only the standard library."""
import cmath
import math
import random
from fractions import Fraction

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

print("4. Two counters in a square room, in a state that never changes (Counters.counters)")
print("   No two of the frequencies need to fit together. Every standing wave has the same number of quanta. The counters see slow waves best: a wave with the frequency f counts with the weight exp(-(f / 14)^2 / 2).")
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

# The average over classical waves with random angles gives the same (Counters.counters).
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

print("5. A room with finitely many waves: the share of the patterns with an energy up to E that have fewer than N quanta in one of the waves (Roomcount.lacking)")
print("   The waves are those of part 1. All of them are used, or only the two lowest ones.")
print("    waves     E       N   used     share, counted   bound proven")
for top in (5, 20):
    everything = top * (top + 1)
    for energy in (20000, 200000):
        # Numbers with 16 digits are enough here. All terms are positive.
        ways = [1.0] + [0.0] * energy
        for f in range(1, top + 1):
            for _ in range(2):
                for e in range(f, energy + 1):
                    ways[e] += ways[e - f]
        total = math.fsum(ways)
        for N, name, used in ((2, "all", everything), (2, "two", 2), (10, "all", everything)):
            share = 1 - math.fsum(ways[:energy - N * used + 1]) / total
            bound = 2 * top * (N * used + everything) / (energy + everything)
            assert -1e-9 <= share <= bound
            print(f"    {2 * top:3d}   {energy:6d}   {N:4d}   {name}      {share:.4f}           {min(bound, 1):.4f}")

print("6. An atom with two levels, a wave that drives it, and a second wave, in a state that never changes (Swings.swings)")
strength, light, slow = 1.0, 7.0, 2.0  # the frequency of the second wave is twice the strength


def add(out, key, c):
    out[key] = out.get(key, 0) + c


def exact(v, t):
    """The law of atom and waves. A pattern is (1 if the atom is up, quanta of the driving wave, quanta of the second wave)."""
    out = {}
    for (up, n, m), c in v.items():
        free = cmath.exp(-1j * t * (light * (up + n) + slow * m)) * c
        if not up and n == 0:
            add(out, (up, n, m), free)
            continue
        add(out, (up, n, m), math.cos(strength * t) * free)
        add(out, (1 - up, n + 1 if up else n - 1, m), -1j * math.sin(strength * t) * free)
    return out


def driven_by(v, w, t):
    """The law of the atom alone, with the force of a classical wave that has the position w. The waves only go on."""
    out = {}
    for (up, n, m), c in v.items():
        waves_ = cmath.exp(-1j * t * (light * n + slow * m)) * c
        add(out, (up, n, m), cmath.exp(-1j * light * up * t) * math.cos(strength * t) * waves_)
        add(out, (1 - up, n, m), -1j * math.sin(strength * t) * (w.conjugate() if up else w) * cmath.exp(-1j * light * (1 - up) * t) * waves_)
    return out


def chance_up(v):
    return sum(abs(c) ** 2 for (up, _, _), c in v.items() if up)


still = {}
for sign, extra in ((1, 0), (-1, 1)):
    add(still, (1, 1, 1 + extra), 0.5)
    add(still, (0, 2, 1 + extra), sign * 0.5)
SIZE = 200


def history(w, w_slow):
    """One part of the comparison: quanta are put in, with angles that belong to the positions of the two waves."""
    out = {}
    for i in range(SIZE):
        for j in range(SIZE):
            turned = (w ** i * w_slow ** j).conjugate() / SIZE
            for (up, n, m), c in still.items():
                add(out, (up, n + i, m + j), turned * c)
    return scaled(out, 1 / norm(out))


one = history(1 + 0j, 1 + 0j)
print("   time   chance for up in the whole state   in the history   (1 + cos 2t) / 2   distance from Schroedinger's equation with a classical wave")
for t in (0, 0.4, 0.8, 1.2, math.pi / 2):
    whole, part, wave = exact(still, t), exact(one, t), driven_by(one, 1 + 0j, t)
    off = norm({k: part.get(k, 0) - wave.get(k, 0) for k in set(part) | set(wave)})
    print(f"   {t:.2f}   {chance_up(whole):.3f}                              {chance_up(part):.3f}            {(1 + math.cos(2 * t)) / 2:.3f}              {off:.3f}")
    assert abs(abs(overlap(still, whole)) - 1) < 1e-9 and abs(chance_up(whole) - 0.5) < 1e-9
    assert abs(chance_up(part) - (1 + math.cos(2 * t)) / 2) < 0.01 and off < 0.15

print("7. The same atom with only the driving wave: how far its dipole moves in the histories, and the bound from the interaction energy (Eventful.moves)")
calm = {(1, 1, 0): math.sqrt(0.5), (0, 2, 0): math.sqrt(0.5)}


def dipole(v):
    """The answer of the atom to the wave, with the strength of the coupling."""
    return strength * sum(c.conjugate() * v.get((1, n, m), 0) for (up, n, m), c in v.items() if not up)


def interaction(v):
    """The mean interaction energy."""
    pushed = {}
    for (up, n, m), c in v.items():
        if up or n:
            add(pushed, (1 - up, n + 1 if up else n - 1, m), strength * c)
    return overlap(v, pushed).real


energy_ = interaction(calm)
parts = []
for turned in range(12):
    w = cmath.exp(2j * math.pi * turned / 12)
    out = {}
    for i in range(SIZE):
        for (up, n, m), c in calm.items():
            add(out, (up, n + i, m), (w ** i).conjugate() * c)
    parts.append(scaled(out, 1 / norm(out)))
print(f"   Mean interaction energy of the whole state: {energy_:.3f}. Its dipole: {abs(dipole(calm)):.3f}")
print("   time   change in the histories   bound: sin(f t / 2) times the interaction energy")
for t in (0, 0.1, 0.2, 0.3, 0.4):
    change = sum(abs(dipole(exact(v, t)) - dipole(v)) for v in parts) / len(parts)
    bound = abs(math.sin(light * t / 2)) * abs(energy_)
    print(f"   {t:.2f}   {change:.3f}                     {bound:.3f}")
    assert abs(change - bound) < 0.02 and abs(overlap(calm, exact(calm, t))) > 1 - 1e-9

print("8. A closed universe filled with light, in a state that never changes (Friedmann.big_bang)")


def level(m, x):
    """The state of the size with the energy 2 m + 3/2. It is zero at the size zero. These are the odd functions of the harmonic oscillator, for positive x."""
    before, now = 0.0, math.pi ** -0.25 * math.exp(-x * x / 2)
    for n in range(2 * m + 1):
        before, now = now, math.sqrt(2 / (n + 1)) * x * now - math.sqrt(n / (n + 1)) * before
    return math.sqrt(2) * now


def link(m):
    return math.sqrt((2 * m + 2) * (2 * m + 3)) / 2


step_ = 0.01
points = [step_ * i for i in range(1, 1500)]
worst = 0
for m in (0, 1, 5):
    for other in (m, m + 1, m + 2):
        found = step_ * math.fsum(level(m, x) * level(other, x) * x * x for x in points)
        worst = max(worst, abs(found - {m: 2 * m + 1.5, m + 1: link(m)}.get(other, 0)))
print(f"   The matrix of the squared size, by integration over the sizes and by formula: largest difference {worst:.1e}")
assert worst < 1e-9
print("   K terms in the state, M = K. The squared size in units of its mean E, which it has at all times in the state as a whole.")
print("       K    at the big bang   at the largest size   largest distance from 1 + cos   proven bound 2 / sqrt(K)")
for K in (10, 100, 1000):
    mean_ = math.fsum(2 * (K + i) + 1.5 for i in range(K)) / K
    tie = math.fsum(link(K + i) for i in range(K - 1)) / K
    assert abs(mean_ - (3 * K + 0.5)) < 1e-6
    squares = [(mean_ + 2 * tie * math.cos(a)) / mean_ for a in (2 * math.pi * i / 100 for i in range(101))]
    far = max(abs(s - 1 - math.cos(2 * math.pi * i / 100)) for i, s in enumerate(squares))
    print(f"    {K:4d}    {min(squares):.4f}            {max(squares):.4f}                {far:.4f}                          {2 / math.sqrt(K):.4f}")
    assert min(squares) > 0 and far <= 2 / math.sqrt(K)
print("   A weak gravitational wave in this universe: in new variables its energy is the one of a wave with the frequency n (Friedmann.gravity_waves)")


def constraint(a, p, h, q, n):
    """Minus the energy of the size and the energy of a gravitational wave h with the momentum q, in conformal time."""
    return -p * p / 2 - a * a / 2 + q * q / (2 * a * a) + a * a * (n * n - 1) * h * h / 2


for n in (3, 4, 7):
    size, push_, v_, pi_ = (Fraction(2 * rng.randint(3, 30) + 1, 7) for _ in range(4))
    rests = []
    for weak in (Fraction(1, 100), Fraction(1, 1000)):
        v, momentum = weak * v_, weak * pi_
        a = size - v * v / (2 * size)
        between = momentum + push_ / size * v
        p = push_ - push_ * v * v / (2 * size * size) + v * between / a
        plain = -push_ * push_ / 2 - size * size / 2 + (momentum * momentum + n * n * v * v) / 2
        rests.append((constraint(a, p, v / a, a * between, n) - plain) / weak ** 4)
    print(f"   n = {n}: what is left, divided by the fourth power of the strength: {float(rests[0]):.4f} and {float(rests[1]):.4f}")
    assert abs(float(rests[0] / rests[1]) - 1) < 0.02


# One state with everything in it (Alltogether.all_together). Each entry is (quanta in the wave k, quanta in the wave l, level of the size, atom up).
print("9. A universe in one state: the size, two waves of light, and an atom that acts on one of them")
FREQ, PULL, UNIT = 3, 0.5, 400
FIRST, SECOND, LOW, TERMS, SHIFTS = 5, 3, 2, 40, (20, 10)
own = 2 * LOW - 2 * FIRST - FREQ * SECOND - FREQ - PULL * math.sqrt((SECOND + 1) / UNIT)


def pushes(v):
    """The energy of light, size and atom, with what atom and light do to each other."""
    out = {}
    for (n, r, m, up), c in v.items():
        add(out, (n, r, m, up), (2 * n + FREQ * r - 2 * m + own + (FREQ if up else 0)) * c)
        if up:
            add(out, (n, r + 1, m, False), PULL * math.sqrt((r + 1) / UNIT) * c)
        elif r > 0:
            add(out, (n, r - 1, m, True), PULL * math.sqrt(r / UNIT) * c)
    return out


def later(v, t):
    """The state after the time t, by the series of the exponential in short steps."""
    steps = max(1, math.ceil(10 * t))
    for _ in range(steps):
        term, total = v, dict(v)
        for order in range(1, 60):
            term = scaled(pushes(term), -1j * t / steps / order)
            for key, c in term.items():
                add(total, key, c)
            if norm(term) < 1e-13:
                break
        v = total
    return v


def squared(v):
    """The mean of the squared size."""
    still = math.fsum((2 * m + 1.5) * abs(c) ** 2 for (n, r, m, up), c in v.items())
    return still + 2 * math.fsum((v[n, r, m + 1, up].conjugate() * link(m) * c).real for (n, r, m, up), c in v.items() if (n, r, m + 1, up) in v)


def turning(v):
    """Twice the mean of the dipole."""
    return 2 * sum(v[n, r, m, False].conjugate() * c for (n, r, m, up), c in v.items() if up and (n, r, m, False) in v)


whole = {}
for i in range(TERMS):
    whole[FIRST + i, SECOND, LOW + i, True] = whole[FIRST + i, SECOND + 1, LOW + i, False] = complex(1 / math.sqrt(2 * TERMS))
middle = 2 * LOW + TERMS + 0.5
assert norm(pushes(whole)) < 1e-12 and abs(squared(whole) - middle) < 1e-9 and abs(turning(whole)) < 1e-12
print(f"   The constraint holds for the state as a whole. Its squared size is {squared(whole):.1f} = E, and its dipole is {abs(turning(whole)):.1f}, at all times.")
part_ = {}
for (n, r, m, up), c in whole.items():
    for a in range(SHIFTS[0]):
        for b in range(SHIFTS[1]):
            part_[n + a, r + b, m, up] = c * (-1) ** a / math.sqrt(SHIFTS[0] * SHIFTS[1])
assert abs(norm(part_) - 1) < 1e-12
print("   One of its histories. Time is counted from the smallest size.")
print("       time    squared size / E    1 - cos 2t    dipole: length and angle    angle of the wave l")
then, before = part_, 0
for t in (0, 0.4, 0.8, math.pi / 2, 2.4, math.pi):
    then, before = later(then, t - before), t
    s, d, w = squared(then) / middle, turning(then), overlap(then, {(n, r - 1, m, up): c for (n, r, m, up), c in then.items() if r > 0})
    away = cmath.phase(d * cmath.exp(1j * FREQ * t))
    print(f"      {t:5.2f}        {s:6.3f}            {1 - math.cos(2 * t):6.3f}        {abs(d):.3f}, {cmath.phase(d) % (2 * math.pi):5.3f}                {cmath.phase(w) % (2 * math.pi):5.3f}")
    assert abs(s - 1 + math.cos(2 * t)) < 0.12 and abs(abs(d) - 1) < 0.11 and abs(away) < 0.05


# The light moves the atom (Movedatom.light_moves). Each entry is (quanta in the wave k, in the wave l, in the wave c, level of the size, atom up).
print("10. The same universe with a third wave, in a state in which the light moves the atom")
FREQ, THIRD, PULL, MANY = 3, 4, 1.6, 400
LOW, TERMS, SHIFTS = 2, 40, (20, 8, 8)
reach = PULL * math.sqrt((MANY + 1) / MANY)
angle = math.asin(2 * reach / THIRD) / 2
OWN = FREQ + THIRD * math.cos(2 * angle)
rest_ = 2 * LOW - FREQ * MANY - FREQ - THIRD * math.cos(angle) ** 2


def waits(v, t, pull):
    """The state after the time t. Only two entries at a time act on each other, so this is exact."""
    out = {}
    for n, r, q, m in {(n, r if up else r - 1, q, m) for (n, r, q, m, up) in v}:
        a, b = v.get((n, r, q, m, True), 0), v.get((n, r + 1, q, m, False), 0)
        high = 2 * n + FREQ * r + THIRD * q - 2 * m + rest_ + OWN
        low = 2 * n + FREQ * (r + 1) + THIRD * q - 2 * m + rest_
        g = pull * math.sqrt((r + 1) / MANY)
        mean, half = (high + low) / 2, (high - low) / 2
        rate = math.hypot(half, g)
        co, si = math.cos(rate * t), -1j * (math.sin(rate * t) / rate if rate else t)
        turn_ = cmath.exp(-1j * mean * t)
        out[n, r, q, m, True] = turn_ * ((co + si * half) * a + si * g * b)
        out[n, r + 1, q, m, False] = turn_ * ((co - si * half) * b + si * g * a)
    return out


def is_up(v):
    """The chance to find the atom up."""
    return math.fsum(abs(c) ** 2 for (n, r, q, m, up), c in v.items() if up)


def square_(v):
    """The mean of the squared size."""
    still = math.fsum((2 * m + 1.5) * abs(c) ** 2 for (n, r, q, m, up), c in v.items())
    return still + 2 * math.fsum((v[n, r, q, m + 1, up].conjugate() * link(m) * c).real for (n, r, q, m, up), c in v.items() if (n, r, q, m + 1, up) in v)


whole = {}
for i in range(TERMS):
    for q, x, y in ((0, math.cos(angle), math.sin(angle)), (1, -math.sin(angle), math.cos(angle))):
        whole[i, MANY, q, LOW + i, True] = x / math.sqrt(2 * TERMS)
        whole[i, MANY + 1, q, LOW + i, False] = y / math.sqrt(2 * TERMS)
middle = 2 * LOW + TERMS + 0.5
for t in (0.7, 3):
    assert max(abs(c - whole[key]) for key, c in waits(whole, t, PULL).items()) < 1e-9
assert abs(is_up(whole) - 0.5) < 1e-12 and abs(square_(whole) - middle) < 1e-9
print(f"   The state as a whole does not change. Its squared size is {square_(whole):.1f} = E, and the chance to find the atom up is {is_up(whole):.3f}, at all times.")
part_ = {}
for (n, r, q, m, up), c in whole.items():
    for a in range(SHIFTS[0]):
        for b in range(SHIFTS[1]):
            for d in range(SHIFTS[2]):
                key = n + a, r + b, q + d, m, up
                part_[key] = part_.get(key, 0) + c * (-1) ** a / math.sqrt(math.prod(SHIFTS))
size_ = math.fsum(abs(c) ** 2 for c in part_.values())
part_ = {key: c / math.sqrt(size_) for key, c in part_.items()}
print(f"   One of its histories, with sin(2 theta) = {math.sin(2 * angle):.2f}. Time is counted from the smallest size.")
print("       time    squared size / E    1 - cos 2t    chance for up    1/2 - sin(2 theta) cos(4t) / 2    without the interaction")
for t in (0, 0.4, 0.8, 1.2, math.pi / 2, 2.4, math.pi):
    then = waits(part_, t, PULL)
    s, c, plain, alone = square_(then) / middle, is_up(then), 0.5 - math.sin(2 * angle) * math.cos(THIRD * t) / 2, is_up(waits(part_, t, 0))
    print(f"      {t:5.2f}        {s:6.3f}            {1 - math.cos(2 * t):6.3f}         {c:.3f}                  {plain:.3f}                         {alone:.3f}")
    assert abs(s - 1 + math.cos(2 * t)) < 0.12 and abs(c - plain) < 0.08 and abs(alone - is_up(part_)) < 1e-9


# With the full interaction the atom has to go up and down in every such state (Backforth.must). Nothing is chosen to fit here.
print("11. An atom and one wave with the full interaction, in a state with one exact energy")
WAVE, ATOM, FULL, UNIT = 1.0, 0.7, 0.3, 10 ** 6
WIDE, STEPS = 110, 60


def chain(parity, whole=True):
    """The numbers of quanta are counted from the unit. The interaction joins only neighbours in the chain "up, n", "down, n + 1", "up, n + 2", ..., and there are two such chains. If `whole` is false, the usual approximation is used: only "down, n + 1" and "up, n" are joined."""
    high = [(n + parity) % 2 == 0 for n in range(-WIDE, WIDE + 1)]
    own = [WAVE * n + (ATOM if x else 0) for n, x in zip(range(-WIDE, WIDE + 1), high)]
    joins = [FULL * math.sqrt((UNIT + n + 1) / UNIT) if whole or high[n + WIDE] else 0.0 for n in range(-WIDE, WIDE)]
    return high, own, joins


def exact_state(own, joins):
    """The state with the lowest exact energy above the one of the unit: the energy by counting signs, the state by repeated solving."""
    def under(e):
        k, q = 0, 1.0
        for i, d in enumerate(own):
            q = d - e - (joins[i - 1] ** 2 / q if i else 0) or 1e-300
            k += q < 0
        return k
    low, top, k = 0.0, 10.0, under(0.0)
    while top - low > 1e-13:
        middle_ = (low + top) / 2
        low, top = (low, middle_) if under(middle_) > k else (middle_, top)
    v = [1.0 + 0.01 * i for i in range(len(own))]
    for _ in range(4):
        b, r = [d - top - 1e-11 for d in own], v[:]
        for i in range(1, len(v)):
            m = joins[i - 1] / b[i - 1]
            b[i] -= m * joins[i - 1]
            r[i] -= m * r[i - 1]
        r[-1] /= b[-1]
        for i in range(len(v) - 2, -1, -1):
            r[i] = (r[i] - joins[i] * r[i + 1]) / b[i]
        norm = math.sqrt(math.fsum(x * x for x in r))
        v = [x / norm for x in r]
    return v


def goes(own, joins, v, t, h=0.002):
    """The chain after the time t, in small steps of the law."""
    steps = max(1, round(t / h))
    h = t / steps
    for _ in range(steps):
        y = v
        for j in range(1, 5):
            z = [d * x for d, x in zip(own, y)]
            for i, c in enumerate(joins):
                z[i] += c * y[i + 1]
                z[i + 1] += c * y[i]
            y = [-1j * h / j * x for x in z]
            v = [p + q for p, q in zip(v, y)]
    return v


def history(whole):
    """The history in which the wave starts at the position 1. Prints the chance for "up" and the position of the wave."""
    parts = [chain(p, whole) for p in (0, 1)]
    calm = exact_state(*parts[0][1:])
    steady_ = math.fsum(x * x for x, up in zip(calm, parts[0][0]) if up)
    now = [[0j] * len(calm), [0j] * len(calm)]
    for s in range(STEPS):
        for i, x in enumerate(calm):
            if 0 <= i + s - STEPS // 2 < len(calm):
                now[s % 2][i + s - STEPS // 2] += x / math.sqrt(STEPS)
    before, found = 0, []
    for t in (0, math.pi / 4, math.pi / 2, 3 * math.pi / 4, math.pi):
        if t > before:
            now = [goes(*parts[p][1:], now[p], t - before) for p in (0, 1)]
        before = t
        total = math.fsum(abs(x) ** 2 for v in now for x in v)
        high = math.fsum(abs(x) ** 2 for p in (0, 1) for x, up in zip(now[p], parts[p][0]) if up) / total
        place = sum(now[1 - p][i].conjugate() * now[p][i + 1] for p in (0, 1) for i in range(len(calm) - 1)) / total
        assert abs(total - 1) < 0.02 and abs(place - abs(place) * cmath.exp(-1j * WAVE * t)) < 1e-3 and abs(place) > 0.98
        found.append(high)
    return steady_, found


print("    chance for \"up\" in the state, and in the history after 0, 1/8, 1/4, 3/8, 1/2 round of the wave")
steady_, found = history(True)
print("    full interaction:    ", f"{steady_:.3f}     ", "  ".join(f"{x:.3f}" for x in found))
assert max(found) - min(found) > 0.3 and abs(found[0] - found[-1]) < 1e-3
steady_, found = history(False)
print("    usual approximation: ", f"{steady_:.3f}     ", "  ".join(f"{x:.3f}" for x in found))
assert max(found) - min(found) < 1e-3

# How much the level is tied to the wave (Backforth.must says that it is, and not how much). The strength is the one of the wave with UNIT quanta.
print("    How much the level is tied to the wave, for other atoms and strengths. A rule for weak waves: a^2 / |f^2 - w^2| out of tune, a / 4 f in tune")
print("       w      a      largest tie    rule")
for ATOM, FULL in ((0.7, 0.3), (0.7, 0.1), (0.7, 0.03), (0.7, 0.01), (1.0, 0.3), (1.0, 0.1), (1.0, 0.03), (1.0, 0.01)):
    high, own, joins = chain(0)
    v = [x if h else 0.0 for x, h in zip(exact_state(own, joins), high)]
    tie = max(abs(math.fsum(v[i] * v[i + m] for i in range(len(v) - m))) for m in range(1, 9))
    rule = FULL / 4 / WAVE if ATOM == WAVE else FULL ** 2 / abs(WAVE ** 2 - ATOM ** 2)
    print(f"      {ATOM:.1f}   {FULL:.2f}      {tie:.2e}     {rule:.2e}")
    assert abs(tie / rule - 1) < (0.6 if FULL > 0.2 else 0.2 if FULL > 0.05 else 0.05)


# Matter in complete equilibrium beside two waves. Each entry is (quanta in the first wave, quanta in the second wave, atom up). Everything is exact: only fractions occur.
print("12. An atom in complete equilibrium, in an unchanging state with two waves (the exception in Onlyeven.only_even)")
from fractions import Fraction
FAST, SLOW, JOIN = Fraction(3, 2), Fraction(1), Fraction(1)
print("    The first wave and the atom have the frequency 1, the second wave 3/2, and the strength is 1, counted up to N quanta.")
print("       N        quanta that go from wave to wave   rest of the law   largest tie of the atom to fewer steps   tie to all of them")
for i in (5, 50, 500):
    cap, most = 400 * i * i, 2 * i + 2
    here = cap + 3 * i + 1
    half = Fraction(1, 2)
    both = {(here - 1, 0, 1): half, (here, 0, 0): half, (cap - 1, most, 1): -half, (cap, most, 0): half}
    energy_ = SLOW * here + JOIN
    rest_ = {}
    for (n, m, up), c in both.items():
        rest_[n, m, up] = rest_.get((n, m, up), 0) + c * (SLOW * (n + up) + FAST * m - energy_)
        assert n + up >= cap    # at least N quanta take part, so the strength is the largest one
        to = (n + 1, m, 0) if up else (n - 1, m, 1)
        rest_[to] = rest_.get(to, 0) + c * JOIN
    def tied_(r, q, b, c):
        return sum(x * both.get((n - r, m - q, b), 0) for (n, m, up), x in both.items() if up == c)
    few_ = min(most - 1, 12)
    largest = max(abs(tied_(r, q, b, c) - (half if r == q == 0 and b == c else 0)) for r in range(-12, 13) for q in range(-few_, few_ + 1) for b in (0, 1) for c in (0, 1))
    whole_ = max(abs(tied_(r, q, b, c)) for r in range(-3 * i - 3, 3 * i + 4) for q in (most, -most) for b in (0, 1) for c in (0, 1))
    print(f"    {cap:9d}        {most:5d}                              {max(abs(x) for x in rest_.values())}                 {largest}                                         {whole_}")
    assert all(x == 0 for x in rest_.values()) and largest == 0 and whole_ == Fraction(1, 4)

# The same state, divided further (Nothingacts.own_pushed, Everystate.division_moves). In each part the atom has a state of its own.
print("13. The same state, divided until the atom has a state of its own in each history")
def rung(v, t):    # the law, solved exactly: only the two states of a pair exchange a quantum, with the strength one
    out = {}
    for (n, m, up), c in v.items():
        turning_ = cmath.exp(-1j * (n + up + 1.5 * m) * t)
        add(out, (n, m, up), c * turning_ * math.cos(t))
        add(out, (n + 1, m, 0) if up else (n - 1, m, 1), -1j * c * turning_ * math.sin(t))
    return out
def positions(v, first_, second_, steps):    # a history: both waves get a position, in this number of steps
    out = {}
    for (n, m, up), c in v.items():
        for r in range(steps):
            for q in range(steps):
                add(out, (n + r, m + q, up), c * cmath.exp(1j * (r * first_ + q * second_)) / steps)
    return out
def own(v):    # what the atom shows: the chance to be up, and how far its state is from a state of its own (0: it has one, 1/2: as far as possible)
    m_ = [[sum(c * complex(v.get((n, m, b), 0)).conjugate() for (n, m, up), c in v.items() if up == a) for b in (0, 1)] for a in (0, 1)]
    all_ = (m_[0][0] + m_[1][1]).real
    return m_[1][1].real / all_, 1 - (sum(abs(x) ** 2 for row in m_ for x in row)) / all_ ** 2
i = 10
cap, most = 400 * i * i, 2 * i + 2
here = cap + 3 * i + 1
state_ = {(here - 1, 0, 1): .5, (here, 0, 0): .5, (cap - 1, most, 1): -.5, (cap, most, 0): .5}
one_ = positions(state_, .7, 1.9, 16)
parts_ = {b: {k: c for k, c in one_.items() if k[2] == b} for b in (1, 0)}
print("    One history with a position of both waves, and its two parts, in which the atom starts up or down.")
print("    time   up in the whole history   in the first part   in the second part   parts together   distance from a state of its own: whole, parts")
for t in (0, .4, .8, 1.2, math.pi / 2):
    w_, u_, d_ = own(rung(one_, t)), own(rung(parts_[1], t)), own(rung(parts_[0], t))
    print(f"    {t:4.2f}   {w_[0]:.3f}                     {u_[0]:.3f}               {d_[0]:.3f}                {(u_[0] + d_[0]) / 2:.3f}            {w_[1]:.3f}, {u_[1]:.3f}, {d_[1]:.3f}")
    assert abs(w_[0] - .5) < 1e-9 and abs(u_[0] - math.cos(t) ** 2) < .02 and abs(u_[0] + d_[0] - 1) < 1e-9 and abs(w_[1] - .5) < 1e-9 and max(u_[1], d_[1]) < .09

# How usual is this? States drawn at random from one energy, for an atom in tune with the first wave, the usual approximation and a second wave that does nothing to it.
print("14. States drawn at random from one energy: how much of the atom can change in the histories if only the waves have positions there")
import random
def movable(pairs, steps=16, angles=16):    # the state is a sum of pairs; in each pair atom and first wave have the interaction energy +1 or -1, and pairs differ in the quanta of the second wave
    c_ = [[complex(dice.gauss(0, 1), dice.gauss(0, 1)) for _ in range(pairs)] for _ in (0, 1)]
    size = sum(abs(x) ** 2 for row in c_ for x in row)
    found_ = 0
    for q in range(angles):
        by = [cmath.exp(2j * math.pi * q * b / angles) for b in range(steps)]
        p_, r_ = [[sum(by[b] * row[j - b] for b in range(max(0, j - pairs + 1), min(steps, j + 1))) for j in range(pairs + steps - 1)] for row in c_]
        x_, y_ = sum(abs(z) ** 2 for z in p_), sum(abs(z) ** 2 for z in r_)
        z_ = sum(u * v.conjugate() for u, v in zip(p_, r_))
        found_ += math.sqrt((x_ - y_) ** 2 + 4 * abs(z_) ** 2) / (steps * angles * size)
    return found_
dice = random.Random(1)
print("    independent states of this energy    distance from equal chances (1: a state of its own, 0: equal chances), mean of five states")
seen_ = []
for pairs in (1, 10, 100, 1000):
    seen_.append(sum(movable(pairs) for _ in range(5)) / 5)
    print(f"    {2 * pairs:8d}                             {seen_[-1]:.3f}")
assert abs(seen_[0] - 1) < 1e-9 and seen_[0] > seen_[1] > seen_[2] > seen_[3] and seen_[3] < .2

# Two different atoms and one wave with the full interaction, in a state with one exact energy (Commontime.one_time). The atoms do not act on each other.
print("15. Two different atoms and one wave with the full interaction, in a state with one exact energy")
KINDS, QUANTA, WIDTH, WINDOW = ((0.7, 0.3), (1.6, 0.25)), 10 ** 6, 70, 60    # the distance of the levels and the strength of each atom; the wave has the frequency 1
LEVELS = [(x, y) for x in (0, 1) for y in (0, 1)]    # is the first atom up, is the second atom up
SPOTS = 2 * WIDTH + 1
def grow(m):    # the strength with which one quantum more is taken or given
    return math.sqrt((QUANTA + m - WIDTH + 1) / QUANTA)
def flips(s):    # the levels of both atoms after one of them has changed, with the strength
    return [(s ^ 2, KINDS[0][1]), (s ^ 1, KINDS[1][1])]
def factors(e):    # the energy of everything minus e, in the form L D L^T with a narrow band
    size, band = 4 * SPOTS, 6
    d, low = [0.0] * size, [[0.0] * band for _ in range(size)]    # low[i][k] joins i with i - 1 - k
    for i in range(size):
        m, s = divmod(i, 4)
        row = [0.0] * band
        if m:
            for r, c in flips(s):
                row[i - 4 * (m - 1) - r - 1] = c * grow(m - 1)
        diagonal = m - WIDTH + sum(k[0] for k, up in zip(KINDS, LEVELS[s]) if up) - e
        for k in range(band - 1, -1, -1):
            j = i - 1 - k
            if j < 0:
                continue
            for q in range(k + 1, band):
                if i - 1 - q >= 0 and q - k - 1 < band:
                    row[k] -= low[i][q] * d[i - 1 - q] * low[j][q - k - 1]
            low[i][k] = row[k] / d[j]
            diagonal -= low[i][k] ** 2 * d[j]
        d[i] = diagonal or 1e-300
    return d, low
def both_calm():    # the state with the lowest exact energy above zero (zero is the energy of 10^6 quanta with both atoms down)
    count_ = lambda e: sum(x < 0 for x in factors(e)[0])
    low_, top_, k = 0.0, 4.0, count_(0.0)
    while top_ - low_ > 1e-11:
        mid = (low_ + top_) / 2
        low_, top_ = (low_, mid) if count_(mid) > k else (mid, top_)
    d, low = factors(top_ + 1e-10)
    v = [1.0 + 0.001 * i for i in range(4 * SPOTS)]
    for _ in range(4):
        for i in range(len(v)):
            v[i] -= sum(low[i][k] * v[i - 1 - k] for k in range(6) if i - 1 - k >= 0)
        v = [x / y for x, y in zip(v, d)]
        for i in range(len(v) - 1, -1, -1):
            for k in range(6):
                if i - 1 - k >= 0:
                    v[i - 1 - k] -= low[i][k] * v[i]
        norm_ = math.sqrt(math.fsum(x * x for x in v))
        v = [x / norm_ for x in v]
    return top_, v
def shoves(v, t):    # the law without the energies of wave and atoms, which only turn the numbers (they are in the angles)
    out = [0j] * len(v)
    for m in range(SPOTS - 1):
        g_ = grow(m)
        for s in range(4):
            for r, c in flips(s):    # from the pattern (m, s) to (m + 1, r) and back
                change_ = 1 + sum(k[0] * (b - a) for k, a, b in zip(KINDS, LEVELS[s], LEVELS[r]))
                z = c * g_ * cmath.exp(1j * change_ * t)
                out[4 * m + 4 + r] += -1j * z * v[4 * m + s]
                out[4 * m + s] += -1j * z.conjugate() * v[4 * m + 4 + r]
    return out
def alone_(kind, up, t, steps=400):    # one atom under Schrödinger's equation with the classical wave 2 a cos t
    w, a = kind
    q, h_ = ([0j, 1 + 0j] if up else [1 + 0j, 0j]), t / steps
    def rate(q, s):
        x = 2 * a * math.cos(s)
        return [-1j * x * q[1], -1j * (x * q[0] + w * q[1])]
    for i in range(steps):
        s = i * h_
        k1 = rate(q, s); k2 = rate([a_ + h_ / 2 * b for a_, b in zip(q, k1)], s + h_ / 2); k3 = rate([a_ + h_ / 2 * b for a_, b in zip(q, k2)], s + h_ / 2); k4 = rate([a_ + h_ * b for a_, b in zip(q, k3)], s + h_)
        q = [a_ + h_ / 6 * (b + 2 * c + 2 * d + e) for a_, b, c, d, e in zip(q, k1, k2, k3, k4)]
    return abs(q[1]) ** 2
def ups(v):    # the chance for "up" of each atom
    whole_ = math.fsum(abs(x) ** 2 for x in v)
    return [math.fsum(abs(x) ** 2 for i, x in enumerate(v) if LEVELS[i % 4][b]) / whole_ for b in (0, 1)]
energy_2, calm_ = both_calm()
rest_2 = ups(calm_)
print("    chance for \"up\" in the whole state, at every time:  first atom %.3f, second atom %.3f" % tuple(rest_2))
v = [0j] * len(calm_)
for i, x in enumerate(calm_):    # the wave starts at its highest point, and the atoms are asked for their levels: both are up
    for r in range(WINDOW):
        j = i + 4 * (r - WINDOW // 2)
        if i % 4 == 3 and 0 <= j < len(v):
            v[j] += x / math.sqrt(WINDOW)
norm_ = math.sqrt(math.fsum(abs(x) ** 2 for x in v))
v = [x / norm_ for x in v]
print("    One history: the wave starts at the position 1, and both atoms start up. Each atom is compared with its own equation in the classical wave.")
print("    rounds of the wave   first atom up   by its own equation   second atom up   by its own equation")
PIECES, FINE = 8, 16
for piece in range(PIECES + 1):
    t = 2 * math.pi * piece / PIECES
    if piece:
        h_ = 2 * math.pi / PIECES / FINE
        for i in range(FINE):
            s = t - 2 * math.pi / PIECES + i * h_
            k1 = shoves(v, s); k2 = shoves([a + h_ / 2 * b for a, b in zip(v, k1)], s + h_ / 2); k3 = shoves([a + h_ / 2 * b for a, b in zip(v, k2)], s + h_ / 2); k4 = shoves([a + h_ * b for a, b in zip(v, k3)], s + h_)
            v = [a + h_ / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(v, k1, k2, k3, k4)]
    seen_2, by = ups(v), [alone_(k, True, t) for k in KINDS]
    print(f"      {piece}/{PIECES}                  {seen_2[0]:.3f}           {by[0]:.3f}                 {seen_2[1]:.3f}            {by[1]:.3f}")
    assert all(abs(a - b) < .05 for a, b in zip(seen_2, by))

print()
print("16. One atom and one wave with the full interaction, without a largest number of quanta. The wave is asked for amplitude and phase (Lighttime.light_time)")
W_, G_, MEAN_, HALF_ = 1.7, 0.02, 2500, 300    # the frequency of the atom (the wave has 1), the strength of a single quantum, and the numbers of quanta that are kept in the sum
NUMBERS = range(MEAN_ - HALF_, MEAN_ + HALF_ + 1)    # the interaction changes the level and the number of quanta by one, so the level is fixed by the number: up if it is odd
DIAGONAL = [n - MEAN_ + W_ * (n % 2) for n in NUMBERS]
BESIDE = [G_ * math.sqrt(n + 1) for n in NUMBERS]


def lower(e):    # how many exact energies lie below e
    found_, q = 0, 1.
    for i, d in enumerate(DIAGONAL):
        q = d - e - (BESIDE[i - 1] ** 2 / q if i else 0)
        found_ += q < 0
    return found_
def solved(e, y):    # x with (energy of everything - e) x = y
    y, rows, n = y[:], [], len(y)
    row = [DIAGONAL[0] - e, BESIDE[0], 0.]
    for i in range(n - 1):
        below_ = [BESIDE[i], DIAGONAL[i + 1] - e, BESIDE[i + 1] if i < n - 2 else 0.]
        if abs(below_[0]) > abs(row[0]):
            row, below_, y[i], y[i + 1] = below_, row, y[i + 1], y[i]
        r = below_[0] / row[0]
        rows.append(row); y[i + 1] -= r * y[i]; row = [below_[1] - r * row[1], below_[2] - r * row[2], 0.]
    rows.append(row); x = [0.] * (n + 2)
    for i in reversed(range(n)):
        x[i] = (y[i] - rows[i][1] * x[i + 1] - rows[i][2] * x[i + 2]) / (rows[i][0] or 1e-14)
    return x[:n]


low_, high_, which = -9., 9., lower(.3)
for _ in range(60):    # the first exact energy above 0.3
    middle_ = (low_ + high_) / 2
    low_, high_ = (low_, middle_) if lower(middle_) > which else (middle_, high_)
exact_, calm = (low_ + high_) / 2, [math.sin(1.3 * i + .4) for i in range(len(DIAGONAL))]
for _ in range(3):
    calm = solved(exact_, calm); size_ = math.sqrt(math.fsum(x * x for x in calm)); calm = [x / size_ for x in calm]
assert max(abs((DIAGONAL[i] - exact_) * calm[i] + BESIDE[i - 1] * calm[i - 1] + BESIDE[i] * calm[i + 1]) for i in range(1, len(calm) - 1)) < 1e-12 and max(abs(calm[0]), abs(calm[-1])) < 1e-12
kept_ = [(n, x) for n, x in zip(NUMBERS, calm) if abs(x) > 1e-9]


def belongs(z):    # the state of the atom that belongs to the classical wave z
    out, log_ = [0j, 0j], cmath.log(z.conjugate())
    for n, x in kept_:
        out[n % 2] += x * cmath.exp(n * log_ - abs(z) ** 2 / 2 - math.lgamma(n + 1) / 2)
    return out
def by_equation(q, z, rounds_, steps, pace=1., parts=None):    # Schroedinger's equation of the atom in the classical wave that starts at z and turns with this pace, after each part of a round of the wave
    def rate(q, s):
        force_ = 2 * G_ * (z * cmath.exp(-1j * pace * s)).real
        return [-1j * force_ * q[1], -1j * (force_ * q[0] + W_ * q[1])]
    out, h_ = [q], 2 * math.pi / rounds_ / steps / pace
    for i in range((parts or rounds_) * steps):
        s = i * h_
        k1 = rate(q, s); k2 = rate([a + h_ / 2 * b for a, b in zip(q, k1)], s + h_ / 2); k3 = rate([a + h_ / 2 * b for a, b in zip(q, k2)], s + h_ / 2); k4 = rate([a + h_ * b for a, b in zip(q, k3)], s + h_)
        q = [a + h_ / 6 * (b + 2 * c + 2 * d + e) for a, b, c, d, e in zip(q, k1, k2, k3, k4)]
        if (i + 1) % steps == 0:
            out.append(q)
    return out
def share_up(q):
    return abs(q[1]) ** 2 / (abs(q[0]) ** 2 + abs(q[1]) ** 2)


quanta_, up_ = math.fsum(n * x * x for n, x in kept_), math.fsum(x * x for n, x in kept_ if n % 2)
ROUND, STEP = 12, .3
whole_, together_, wrong_ = 0., [0.] * (ROUND + 1), [0.] * (ROUND + 1)
for i in range(24):    # the mean over all classical waves, by radius and angle
    radius_ = math.sqrt(quanta_) + (i - 11.5) * STEP
    ring = [belongs(radius_ * cmath.exp(2j * math.pi * a / ROUND)) for a in range(ROUND)]
    share_ = 2 * radius_ * STEP / ROUND
    for a in range(ROUND):
        path_ = by_equation(ring[a], radius_ * cmath.exp(2j * math.pi * a / ROUND), ROUND, 20)
        whole_ += share_ * math.fsum(abs(c) ** 2 for c in ring[a])
        for j in range(ROUND + 1):    # after j parts of a round the wave has moved on by the angle 2 pi j / ROUND
            there_, turn_ = ring[(a - j) % ROUND], cmath.exp(-1j * (exact_ + MEAN_) * 2 * math.pi * j / ROUND)
            together_[j] += share_ * abs(there_[1]) ** 2
            wrong_[j] += share_ * math.fsum(abs(turn_ * c - d) ** 2 for c, d in zip(there_, path_[j]))
assert abs(whole_ - 1) < 1e-6 and max(abs(x - up_) for x in together_) < 1e-4
print(f"    The state has one exact energy and {quanta_:.0f} quanta on average. A single quantum acts with the strength g = {G_}, all of them with up to {2 * G_ * math.sqrt(quanta_):.2f}.")
print(f"    The chance for \"up\" is {up_:.3f} in the state, at every time. The history starts at the crest of a wave with the mean number of quanta.")
print("    part of a round   up in the history   by Schroedinger's equation   up in all histories together   mean square of the error   bound (g t)^2")
crest = complex(math.sqrt(quanta_)); path_ = by_equation(belongs(crest), crest, ROUND, 40)
for j in range(ROUND + 1):
    time_ = 2 * math.pi * j / ROUND
    here_ = share_up(belongs(crest * cmath.exp(-1j * time_)))
    print(f"      {j:2d}/{ROUND}               {here_:.3f}               {share_up(path_[j]):.3f}                        {together_[j]:.3f}                          {wrong_[j]:.5f}                    {(G_ * time_) ** 2:.5f}")
    assert wrong_[j] <= (G_ * time_) ** 2 + 1e-9 and abs(here_ - share_up(path_[j])) < .01

PACES, PARTS = (.8, .9, 1., 1.1, 1.25), 4    # the same state, if one lets the wave turn too slowly or too fast (Ownpace.own_pace)
overlap_ = [0j] * len(PACES)
for i in range(24):
    radius_ = math.sqrt(quanta_) + (i - 11.5) * STEP
    ring = [belongs(radius_ * cmath.exp(2j * math.pi * a / ROUND)) for a in range(ROUND)]
    for a in range(ROUND):
        for p, pace in enumerate(PACES):
            end_ = by_equation(ring[a], radius_ * cmath.exp(2j * math.pi * a / ROUND), ROUND, 20, pace, PARTS)[-1]
            overlap_[p] += 2 * radius_ * STEP / ROUND * sum(c.conjugate() * d for c, d in zip(ring[(a - PARTS) % ROUND], end_))
print(f"    The same state, if one lets the wave turn with another pace. After {PARTS}/{ROUND} of a round of the wave, with the best choice of the energy in the phase:")
uneven_ = math.sqrt(math.fsum((n - quanta_) ** 2 * x * x for n, x in kept_))    # how far the number of quanta is from being sharp. This times |1 - pace| is the smallest rest in the equation, up to g (Everyrate.rest_is_spread)
print(f"    The number of quanta in the wave is uncertain by {uneven_:.3f}, as the root of the mean square.")
print("    pace   rest in the equation, up to g   mean square of the error of Schroedinger's equation")
errors_ = [2 - 2 * abs(x) for x in overlap_]
for pace, x in zip(PACES, errors_):
    print(f"      {pace:.2f}            {abs(1 - pace) * uneven_:.3f}                         {x:.5f}")
    assert x <= ((abs(1 - pace) * uneven_ + G_) * 2 * math.pi * PARTS / ROUND / pace) ** 2    # Ratespread.rest_from and Lighttime.light_time
assert errors_[2] <= (G_ * 2 * math.pi * PARTS / ROUND) ** 2 and min(errors_[:2] + errors_[3:]) > 10 * errors_[2]
