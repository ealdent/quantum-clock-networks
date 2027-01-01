"""One atom and one wave with the full interaction, in a state with one exact energy. Standard library only.

1. Which laws leave this state alone? (Onlylaw.one_law, Atomlaw.atom_law)
2. The wave is asked with exclusive answers: one of 2J marks. (Exactmarks.exact_clock)

The wave has the frequency 1, the levels of the atom are W apart, and the interaction is l (a + a*) times the dipole. The energy changes the
number of quanta only together with the level, so in the state the level belongs to an even or odd number of quanta."""
import cmath, math

W = 1.7


def state(l, quanta, apart=W):    # the exact energy near this number of quanta, and the state: {(number of quanta, level): amplitude}
    half = min(quanta, max(60, int(18 / math.sqrt(l))))
    numbers = range(quanta - half, quanta + half + 1)
    own = [n - quanta + apart * (n % 2) for n in numbers]
    beside = [l * math.sqrt(n + 1) for n in numbers]

    def below(e):    # how many exact energies lie below e
        count, q = 0, 1.0
        for i, d in enumerate(own):
            q = d - e - (beside[i - 1] ** 2 / q if i else 0)
            count += q < 0
        return count
    low, high, wanted = -9.0, 9.0, below(0.3)
    for _ in range(60):
        middle = (low + high) / 2
        low, high = (low, middle) if below(middle) > wanted else (middle, high)
    e = (low + high) / 2

    def solved(y):    # (energy - e) x = y, with exchange of rows
        y, rows, row = y[:], [], [own[0] - e, beside[0], 0.0]
        for i in range(len(y) - 1):
            under = [beside[i], own[i + 1] - e, beside[i + 1] if i < len(y) - 2 else 0.0]
            if abs(under[0]) > abs(row[0]):
                row, under, y[i], y[i + 1] = under, row, y[i + 1], y[i]
            r = under[0] / row[0]
            rows.append(row)
            y[i + 1] -= r * y[i]
            row = [under[1] - r * row[1], under[2] - r * row[2], 0.0]
        rows.append(row)
        x = [0.0] * (len(y) + 2)
        for i in reversed(range(len(y))):
            x[i] = (y[i] - rows[i][1] * x[i + 1] - rows[i][2] * x[i + 2]) / (rows[i][0] or 1e-14)
        return x[:-2]
    v = [math.sin(1.3 * i + 0.4) for i in range(len(own))]
    for _ in range(3):
        v = solved(v)
        size = math.sqrt(sum(x * x for x in v))
        v = [x / size for x in v]
    wrong = max(abs((own[i] - e) * v[i] + (beside[i - 1] * v[i - 1] if i else 0) + (beside[i] * v[i + 1] if i < len(v) - 1 else 0)) for i in range(len(v)))
    assert wrong < 1e-10 and max(abs(v[0]), abs(v[-1])) < 1e-9
    return quanta + e, {(n, n % 2): complex(x) for n, x in zip(numbers, v) if abs(x) > 1e-12}


print("1. Which laws leave one exact state of atom and wave alone?")
THREE = (((0, 1), (1, 0)), ((0, -1j), (1j, 0)), ((1, 0), (0, -1)))    # all quantities of the atom without a part that is alike on both levels


def on(quantity, v):
    out = {}
    for (n, s), x in v.items():
        for t in (0, 1):
            if quantity[t][s]:
                out[n, t] = out.get((n, t), 0) + quantity[t][s] * x
    return out


def field(l, v):    # l (a + a*)
    out = {}
    for (n, s), x in v.items():
        if n:
            out[n - 1, s] = out.get((n - 1, s), 0) + l * math.sqrt(n) * x
        out[n + 1, s] = out.get((n + 1, s), 0) + l * math.sqrt(n + 1) * x
    return out


def overlap(u, v):
    return sum(x.conjugate() * v[k] for k, x in u.items() if k in v)


def roots(table):    # the roots of the eigenvalues of a symmetric table, by turning pairs
    table, size = [row[:] for row in table], len(table)
    for _ in range(40):
        for p in range(size):
            for q in range(p + 1, size):
                if abs(table[p][q]) < 1e-15:
                    continue
                angle = 0.5 * math.atan2(2 * table[p][q], table[q][q] - table[p][p])
                c, s = math.cos(angle), math.sin(angle)
                for k in range(size):
                    table[p][k], table[q][k] = c * table[p][k] - s * table[q][k], s * table[p][k] + c * table[q][k]
                for k in range(size):
                    table[k][p], table[k][q] = c * table[k][p] - s * table[k][q], s * table[k][p] + c * table[k][q]
    return sorted(math.sqrt(max(table[i][i], 0)) for i in range(size))


print("   A law is a sum of seven parts with real numbers: the number of quanta, three quantities of the atom, and the same three times l (a + a*).")
print("   Its miss is the spread of its energy in the state. Printed are the two smallest values for laws whose numbers have the square sum one.")
print("   The last column also allows an eighth part: l (a + a*) alone, which acts alike on both levels. The theorem does not cover it.")
print("   levels apart   strength l   quanta    smallest miss   the next one   the next one of eight")
for apart in (1.7, 0.4):
    for l, quanta in ((0.1, 100), (0.02, 2500), (0.005, 40000)):
        exact, v = state(l, quanta, apart)
        parts = [{k: (k[0] - exact) * x for k, x in v.items()}] + [on(q, v) for q in THREE] + [on(q, field(l, v)) for q in THREE] + [field(l, v)]
        mean = [overlap(v, p) for p in parts]
        table = [[(overlap(a, b) - mean[i].conjugate() * mean[j]).real for j, b in enumerate(parts)] for i, a in enumerate(parts)]
        first, second = roots([row[:7] for row in table[:7]])[:2]
        more = roots(table)[:2]
        print(f"   {apart:12.1f}   {l:10.3f}   {quanta:6d}   {first:14.0e}   {second:12.3f}   {more[1]:22.3f}")
        assert first < 1e-5 and second > 0.9 and more[0] < 1e-5 and more[1] > 0.7    # only the true law and its multiples

print()
print("2. The wave is asked with exclusive answers: 2J marks on the 2J numbers of quanta around the energy")


def dial(l, quanta, half, rounds=1):
    exact, v = state(l, quanta)
    start, size = math.floor(exact) - half, 2 * half

    def left(b):    # the atom at the mark b, scaled so that equal chances give the length one
        out, turn = [0j, 0j], 2j * math.pi * b / size
        for n in range(start, start + size):
            out[n % 2] += cmath.exp(turn * (n % size)) * v.get((n, n % 2), 0)
        return out
    strength, tau = 2 * l * math.sqrt(exact), 2 * math.pi / size
    fine = max(4, 1500 // size)
    step = tau / fine

    def slope(t, u):    # Schroedinger's equation in the classical wave
        force = strength * math.cos(t)
        return [-1j * force * u[1], -1j * (W * u[1] + force * u[0])]
    u = left(0)
    first, worst, change, chances = u[:], 0.0, 0.0, []
    weight = sum(abs(x) ** 2 for x in first)
    for b in range(1, rounds * size + 1):
        for i in range(fine):
            t = ((b - 1) * fine + i) * step
            k1 = slope(t, u)
            k2 = slope(t + step / 2, [x + step / 2 * y for x, y in zip(u, k1)])
            k3 = slope(t + step / 2, [x + step / 2 * y for x, y in zip(u, k2)])
            k4 = slope(t + step, [x + step * y for x, y in zip(u, k3)])
            u = [x + step / 6 * (p + 2 * q + 2 * r + s) for x, p, q, r, s in zip(u, k1, k2, k3, k4)]
        found, phase = left(b), cmath.exp(-1j * exact * b * tau)
        worst = max(worst, math.sqrt(sum(abs(phase * x - y) ** 2 for x, y in zip(found, u))))
        chance = sum(abs(x) ** 2 for x in found)
        chances.append(chance)
        change = max(change, math.sqrt(max(0, weight * chance - abs(sum(x.conjugate() * y for x, y in zip(first, found))) ** 2)))
    none = 1 - sum(chances[:size]) / size
    return exact, worst, max(abs(c - 1) for c in chances), none, change


size = 10
mark = lambda b, n: cmath.exp(-2j * math.pi * b * n / size) / math.sqrt(size)
assert max(abs(sum(mark(b, n).conjugate() * mark(c, n) for n in range(40, 50)) - (b == c)) for b in range(size) for c in range(size)) < 1e-12    # exclusive
assert max(abs(cmath.exp(-2j * math.pi * n / size) * mark(b, n) - mark(b + 1, n)) for b in range(size) for n in range(40, 50)) < 1e-12    # one step turns each into the next
print("   One solution of Schroedinger's equation starts with the atom at the mark 0. The largest error at any mark of the round is printed.")
print("   strength l   quanta   marks   largest error   times quanta   chances differ by   no mark   largest change of the atom")
for l, quanta, half in ((0.04, 625, 3), (0.04, 625, 25), (0.02, 2500, 12), (0.02, 2500, 50), (0.01, 10000, 50), (0.005, 40000, 50)):
    exact, worst, uneven, none, change = dial(l, quanta, half)
    print(f"   {l:8.3f}   {quanta:7d}   {2 * half:5d}   {worst:13.2e}   {worst * exact:12.3f}   {uneven:17.1e}   {abs(none):7.0e}   {change:10.3f}")
    assert half < 12 or worst * exact < 8 and uneven < 1e-3 and abs(none) < 1e-9 and change > 0.9
print("   The state with 2500 quanta over more rounds, with 24 marks in each:")
for rounds in (1, 10, 50):
    worst = dial(0.02, 2500, 12, rounds)[1]
    print(f"   after {rounds:3d} rounds the largest error is {worst:.2e}, for each round {worst / rounds:.2e}")
    assert worst / rounds < 0.0032
