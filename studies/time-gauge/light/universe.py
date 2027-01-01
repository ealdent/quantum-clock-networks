"""The size of a closed universe as the clock for one wave of a massive field with spin one half. Standard library only.

The state solves the equation without time (Sizelife.Closed): - (p^2 + a^2) / 2 + R + 2 NU (is the wave filled?) + mass a (fill or empty the wave) = 0.
The size a has the levels n + 1/2. The state is fixed by positive sizes (Sizeclock.Turned), so the wave is empty at even n and filled with a pair at odd n.
It is compared with Schroedinger's equation in the universe of the size  largest * cos(time), with conformal time from - pi/2 to pi/2 (Sizeclock.pair_clock)."""
import cmath, math, sys

NU = 1.5    # the lowest wave of such a field in a closed universe


def universe(mass, most):    # a solution with largest size times mass near `most`: N = R - 1/2 and {level: amplitude}
    middle = round(most ** 2 / mass ** 2 / 2)
    half = min(middle, max(60, int(16 * math.sqrt(most / mass))))
    levels = range(middle - half, middle + half + 1)
    own = [n - middle - 2 * NU * (n % 2) for n in levels]
    beside = [-mass * math.sqrt((n + 1) / 2) for n in levels]

    def below(e):    # how many exact values lie below e
        count, q = 0, 1.0
        for i, d in enumerate(own):
            q = d - e - (beside[i - 1] ** 2 / q if i else 0)
            count += q < 0
        return count
    low, high, wanted = -40.0, 40.0, below(0.0)
    for _ in range(60):
        e = (low + high) / 2
        low, high = (low, e) if below(e) > wanted else (e, high)

    def solved(y):    # (levels - e) x = y, with exchange of rows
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
        long = math.sqrt(sum(x * x for x in v))
        v = [x / long for x in v]
    wrong = max(abs((own[i] - e) * v[i] + (beside[i - 1] * v[i - 1] if i else 0) + (beside[i] * v[i + 1] if i < len(v) - 1 else 0)) for i in range(len(v)))
    assert wrong < 1e-9 and max(abs(v[0]), abs(v[-1])) < 1e-9
    return middle + e, dict(zip(levels, v))


def life(mass, most, K, fine=40):    # the matter at the marks -K ... K, and the solution of Schroedinger's equation that starts at the first of them
    N, v = universe(mass, most)
    J, largest, marks = 2 * K, math.sqrt(2 * N), []
    block = range(math.floor(N) - J, math.floor(N) + J)

    def seen(b):    # [empty, filled] at the mark b, scaled so that equal chances give the length one, and without the turning of the phase
        out = [0j, 0j]
        for n in block:
            out[n % 2] += cmath.exp(1j * (N - n) * b * math.pi / J) * v.get(n, 0)
        return out

    def slope(t, u):    # the size is largest * cos(t), the mass mixes the empty and the filled wave, the pair has the energy 2 NU
        mix = mass * largest * math.cos(t)
        return [-1j * mix * u[1], -1j * (2 * NU * u[1] + mix * u[0])]
    u, step = seen(-K), math.pi / J / fine
    for b in range(-K, K + 1):
        marks.append((b * math.pi / J, seen(b), u))
        for i in range(fine):
            t = b * math.pi / J + i * step
            k1 = slope(t, u)
            k2 = slope(t + step / 2, [x + step / 2 * y for x, y in zip(u, k1)])
            k3 = slope(t + step / 2, [x + step / 2 * y for x, y in zip(u, k2)])
            k4 = slope(t + step, [x + step * y for x, y in zip(u, k3)])
            u = [x + step / 6 * (p + 2 * q + 2 * r + s) for x, p, q, r, s in zip(u, k1, k2, k3, k4)]
    return N, largest, 1 - sum(v.get(n, 0) ** 2 for n in block), marks


def spread(mass, most, K, b):    # how far the size in the mark b is from largest * cos(b pi / 2K), as a share of the largest size (Sizedial.shows_size)
    N = universe(mass, most)[0]
    J, wanted = 2 * K, math.sqrt(2 * N) * math.cos(b * math.pi / (2 * K))
    block = range(math.floor(N) - J, math.floor(N) + J)
    g = {n: cmath.exp(1j * n * b * math.pi / J) / math.sqrt(2 * J) for n in block}
    far = sum(abs((math.sqrt(n) * g.get(n - 1, 0) + math.sqrt(n + 1) * g.get(n + 1, 0)) / math.sqrt(2) - wanted * g.get(n, 0)) ** 2 for n in range(block[0] - 1, block[-1] + 2))
    return math.sqrt(far / 2 / N)


if __name__ == "__main__":
    print("One wave of a massive field with spin one half in a closed universe. Lengths and masses are in units of Planck.")
    print("largest size    mass times      largest error at any mark    error times N    chance of    change of the matter")
    print("                largest size    between bang and crunch      N = R - 1/2      no mark      within the life")
    for most in (2.0, 6.0):
        for mass, K in ((0.1, 12), (0.05, 24), (0.02, 50), (0.01, 60), (0.005, 60)):
            K = K if most > 2 else min(K, int(most / mass / 4))
            N, largest, none, marks = life(mass, most, K)
            worst = max(math.sqrt(sum(abs(x - y) ** 2 for x, y in zip(found, u))) for _, found, u in marks)
            first = marks[K][1]
            change = max(math.sqrt(max(0, sum(abs(x) ** 2 for x in found) * sum(abs(x) ** 2 for x in first) - abs(sum(x.conjugate() * y for x, y in zip(first, found))) ** 2)) for _, found, _ in marks)
            print(f"{largest:10.1f}    {mass * largest:12.3f}    {worst:20.2e}    {worst * N:16.1f}    {abs(none):9.0e}    {change:12.3f}")
            assert abs(mass * largest - most) < 0.1 + 3 * mass and change > 0.3 and worst * N < 120
    print()
    print("The life of the universe with the mass 0.005 and the largest size 1200: the chance that the wave holds a particle and an antiparticle")
    print("conformal time    size    chance in the unchanging state, if the size shows this mark    chance from Schroedinger's equation")
    N, largest, none, marks = life(0.005, 6.0, 60)
    for time, found, u in marks[::10]:
        print(f"{time:14.3f}    {largest * max(0, math.cos(time)):6.0f}    {abs(found[1]) ** 2 / sum(abs(x) ** 2 for x in found):40.4f}    {abs(u[1]) ** 2 / sum(abs(x) ** 2 for x in u):40.4f}")
    print()
    print("The size in a mark is sharp: root mean square distance from largest * cos(time), as a share of the largest size")
    for mass, K in ((0.05, 24), (0.01, 60), (0.002, 400)):
        print(f"   largest size {6 / mass:7.0f}, {4 * K:5d} marks: " + ", ".join(f"{spread(mass, 6.0, K, b):.3f}" for b in (0, K // 2, K)))
