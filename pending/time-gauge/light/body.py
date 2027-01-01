"""One atom beside a turning body, in a state with one exact energy. Standard library only. (Spinclock.body_clock, Spinclock.atom_clock)

The body is rigid and turns about one axis. Its angular momentum is a whole number n of units, and its energy is n^2 / (2 N), so with N units
it turns with the frequency 1. The levels of the atom are W apart, and the body acts on the atom by 2 G cos(angle) times the dipole. This changes n
by one together with the level, so in the state the level belongs to an even or odd n. Both directions of turning are kept."""
import cmath, math

W, G = 1.7, 0.5


def state(size):    # an exact energy near that of N units, and the state: {n: amplitude}
    edge = size + 60
    numbers = range(-edge, edge + 1)
    own = [n * n / (2 * size) - size / 2 + W * (n % 2) for n in numbers]

    def below(e):    # how many exact energies lie below e
        count, q = 0, 1.0
        for i, d in enumerate(own):
            q = d - e - (G * G / q if i else 0)
            count += q < 0
        return count
    low, high, wanted = -9.0, 9.0, below(0.3)
    for _ in range(56):
        middle = (low + high) / 2
        low, high = (low, middle) if below(middle) > wanted else (middle, high)
    e = (low + high) / 2

    def solved(y):    # (energy - e) x = y, with exchange of rows
        y, rows, row = y[:], [], [own[0] - e, G, 0.0]
        for i in range(len(y) - 1):
            under = [G, own[i + 1] - e, G if i < len(y) - 2 else 0.0]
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
    v = [math.sin(1.3 * n + 0.4) * (1.0 if n > 0 else 0.6) for n in numbers]
    for _ in range(3):
        v = solved(v)
        length = math.sqrt(sum(x * x for x in v))
        v = [x / length for x in v]
    v = [x + y for x, y in zip(v, reversed(v))]    # two exact energies lie closer together than the computer can tell; this is the state that is alike in both directions
    length = math.sqrt(sum(x * x for x in v))
    v = [x / length for x in v]
    wrong = max(abs((own[i] - e) * v[i] + (G * v[i - 1] if i else 0) + (G * v[i + 1] if i < len(v) - 1 else 0)) for i in range(len(v)))
    assert wrong < 1e-10 and max(abs(v[0]), abs(v[-1])) < 1e-12
    return e, dict(zip(numbers, v))


def clock(size, half, e, v, way):    # the body is asked with 2 half marks, in one direction
    def left(b):    # the atom at the mark b, times the root of the number of marks
        out, turn = [0j, 0j], 1j * math.pi * b / half
        for n in range(size - half, size + half):
            out[n % 2] += cmath.exp(turn * (n % (2 * half))) * v[way * n]
        return out

    def slope(t, u):    # Schroedinger's equation with a force that turns with the frequency 1
        force = 2 * G * math.cos(t)
        return [-1j * force * u[1], -1j * (W * u[1] + force * u[0])]
    share = sum(v[way * n] ** 2 for n in range(size - half, size + half))
    u, tau = left(0), math.pi / half
    first, fine, worst, uneven, change = u[:], max(4, 1500 // (2 * half)), 0.0, 0.0, 0.0
    step = tau / fine
    for b in range(1, 2 * half + 1):
        for i in range(fine):
            t = ((b - 1) * fine + i) * step
            k1 = slope(t, u)
            k2 = slope(t + step / 2, [x + step / 2 * y for x, y in zip(u, k1)])
            k3 = slope(t + step / 2, [x + step / 2 * y for x, y in zip(u, k2)])
            k4 = slope(t + step, [x + step * y for x, y in zip(u, k3)])
            u = [x + step / 6 * (p + 2 * q + 2 * r + s) for x, p, q, r, s in zip(u, k1, k2, k3, k4)]
        found, phase = left(b), cmath.exp(-1j * (e + size) * b * tau)
        worst = max(worst, math.sqrt(sum(abs(phase * x - y) ** 2 for x, y in zip(found, u))))
        chance, start = sum(abs(x) ** 2 for x in found), sum(abs(x) ** 2 for x in first)
        uneven = max(uneven, abs(chance - share))
        change = max(change, math.sqrt(max(0, start * chance - abs(sum(x.conjugate() * y for x, y in zip(first, found))) ** 2)))
    return share, worst / math.sqrt(share), uneven / share, change / share


print("One state with one exact energy. The body is asked for its direction and for one of 2J marks of its angle.")
print("For each direction one solution of Schroedinger's equation starts with the atom at the mark 0. Error and change are for the atom of length one.")
print("   N      marks   direction   chance   largest error   times N   chances differ by   largest change of the atom")
for size, half in ((25, 20), (100, 2), (100, 20), (300, 20), (1600, 20), (6000, 50)):
    e, v = state(size)
    total = 0
    for way, name in ((1, "forward"), (-1, "backward")):
        share, worst, uneven, change = clock(size, half, e, v, way)
        total += share
        print(f"   {size:5d}   {2 * half:4d}    {name:9s}   {share:6.3f}   {worst:13.2e}   {worst * size:7.2f}   {uneven:17.1e}   {change:10.3f}")
        assert half < 20 or worst * size < 12 and uneven < 0.06 and change > 0.5
    assert half < 20 or abs(total - 1) < 1e-9
