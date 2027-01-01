#!/usr/bin/env python3
"""Gravitational waves with a limit on their energy, checked step by step in floating point.

Part 1 solves the whole constraint x' = k s y, y' = -k s (1 + K + b H) x for six waves with three levels each and
one two-level piece of matter. The energy of a wave is that of a gravitational wave, (P^2/a^6 + m^2 Q^2/a^2)/2 relative
to the background, where a is the growth of all lengths since its entry. Q and P are cut to the lowest states. One wave
comes in per unit of volume. The state has a growing and a shrinking part, and the first wave and the matter start in an
arbitrary state. The script prints what the theorem bounds: s |K g| / |g|, and for each later wave the part of the
state in which it has left its quiet state, times its size at entry.
Part 2 puts in the numbers of our universe. Standard library only.
"""
import cmath
import math
import random

random.seed(11)
LEVELS, WAVES = 3, 6
up = [math.sqrt(n + 1) for n in range(LEVELS - 1)]


def product(a, b):
    return [[sum(a[i][m] * b[m][j] for m in range(LEVELS)) for j in range(LEVELS)] for i in range(LEVELS)]


Q = [[(up[min(i, j)] if abs(i - j) == 1 else 0.0) / math.sqrt(2) for j in range(LEVELS)] for i in range(LEVELS)]
A = [[(up[i] if j == i + 1 else -up[j] if i == j + 1 else 0.0) / math.sqrt(2) for j in range(LEVELS)] for i in range(LEVELS)]
AA, Q2 = product(A, A), product(Q, Q)  # P^2 = -(a - a^+)^2 / 2 is a real matrix
P2 = [[-AA[i][j] for j in range(LEVELS)] for i in range(LEVELS)]


def run(k, size, m, nu, steps):
    dim = 2 * LEVELS ** WAVES
    s0, s1 = 1.0, math.sqrt(8.0)
    entry = [math.sqrt(j + 1.0) for j in range(WAVES)]
    place = [2 * LEVELS ** j for j in range(WAVES)]
    digit = [[(i // place[j]) % LEVELS for i in range(dim)] for j in range(WAVES)]
    matter = [(i & 1) * nu for i in range(dim)]

    def energy(j, s):
        """The matrix of wave j, before its mean is taken out."""
        t = (s / entry[j]) ** 2
        if t <= 1:
            return None
        a = t ** (1 / 3)
        f = size / entry[j] ** 2 * (1 - 1 / t) ** 2 / 2
        u, v = f / a ** 6, f * m * m / a ** 2
        return [[u * P2[i][l] + v * Q2[i][l] for l in range(LEVELS)] for i in range(LEVELS)]

    def act(M, v):
        return [sum(M[i][l] * v[l] for l in range(LEVELS)) for i in range(LEVELS)]

    def mean(M, v):
        return sum((v[i].conjugate() * w).real for i, w in enumerate(act(M, v)))

    def advance(j, s, h, v):
        def slope(t, u):
            M = energy(j, t)
            return [0j] * LEVELS if M is None else [-0.5j * k * t * z for z in act(M, u)]
        a = slope(s, v)
        b = slope(s + h / 2, [v[i] + h / 2 * a[i] for i in range(LEVELS)])
        c = slope(s + h / 2, [v[i] + h / 2 * b[i] for i in range(LEVELS)])
        d = slope(s + h, [v[i] + h * c[i] for i in range(LEVELS)])
        return [v[i] + h / 6 * (a[i] + 2 * b[i] + 2 * c[i] + d[i]) for i in range(LEVELS)]

    def energies(s, qs):
        diag, off = [0.0] * dim, []
        for j in range(WAVES):
            M = energy(j, s)
            if M is None:
                continue
            e = mean(M, qs[j])
            g = digit[j]
            for i in range(dim):
                diag[i] += M[g[i]][g[i]] - e
            c = M[0][2]
            low = [i for i in range(dim) if g[i] == 0]
            off.append((c, 2 * place[j], low))
        return diag, off

    def apply(K, x):
        diag, off = K
        out = [a * b for a, b in zip(diag, x)]
        for c, gap, low in off:  # the energy joins the levels 0 and 2 only
            for i in low:
                out[i] += c * x[i + gap]
                out[i + gap] += c * x[i]
        return out

    def turn(x, y, s, h, K):
        mid = s + h / 2
        w, g = k * mid * h, 1 / (k * mid) ** 2
        ux, uy, tx, ty = x[:], y[:], x[:], y[:]
        for n in range(1, 40):
            kx = apply(K, tx)
            tx, ty = [w / n * v for v in ty], [-w / n * (a * (1 + g * b) + c) for a, b, c in zip(tx, matter, kx)]
            ux, uy = [a + b for a, b in zip(ux, tx)], [a + b for a, b in zip(uy, ty)]
            if max(map(abs, tx)) + max(map(abs, ty)) < 1e-15:
                break
        return ux, uy

    def left(g, j, v):
        """The size of the part of g in which wave j is not in the state v."""
        inside = 0.0
        for i in range(dim):
            if digit[j][i] == 0:
                inside += abs(sum(v[l].conjugate() * g[i + l * place[j]] for l in range(LEVELS))) ** 2
        return math.sqrt(max(sum(abs(z) ** 2 for z in g) - inside, 0.0))

    quiet = [[1 + 0j] + [0j] * (LEVELS - 1) for _ in range(WAVES)]

    def start():
        first = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(2 * LEVELS)]
        return [first[i % (2 * LEVELS)] if i < 2 * LEVELS else 0j for i in range(dim)]

    x, y = start(), start()
    y = [0.6 * v for v in y]
    rows, marks = [], [math.sqrt(v) for v in (2, 3, 4, 5, 6, 7, 8)]
    for n in range(steps):
        s, e = (math.sqrt(s0 ** 2 + (s1 ** 2 - s0 ** 2) * (n + i) / steps) for i in (0, 1))
        h = e - s
        mid = [advance(j, s, h / 2, quiet[j]) for j in range(WAVES)]
        x, y = turn(x, y, s, h, energies(s + h / 2, mid))
        quiet = [advance(j, s + h / 2, h / 2, mid[j]) for j in range(WAVES)]
        if marks and e >= marks[0] - 1e-9:
            marks.pop(0)
            K = energies(e, quiet)
            line = [e * e]
            for sg in (1, -1):
                g = [a + sg * 1j * b for a, b in zip(x, y)]
                norm = math.sqrt(sum(abs(v) ** 2 for v in g))
                state = quiet if sg == 1 else [[z.conjugate() for z in v] for v in quiet]
                tie = sum(g[i].conjugate() * g[i | 1] for i in range(0, dim, 2)) / norm ** 2
                line.append((e * math.sqrt(sum(abs(v) ** 2 for v in apply(K, g))) / norm,
                             [entry[j] * left(g, j, state[j]) / norm for j in range(1, WAVES)],
                             tie * cmath.exp(1j * sg * nu * math.log(e) / (2 * k))))
            rows.append(line)
    return rows


print("1. The whole constraint, six waves with three levels each, one per unit of volume")
for sign, name in ((1, "growing part"), (2, "shrinking part")):
    if sign == 1:
        rows = run(k=6.0, size=0.10, m=1.0, nu=5.0, steps=500)
    print(name)
    print("   volume   s|Kg|/|g|     size at entry times how far each of the waves 2 to 6 has left its quiet state    matter, turned back")
    for r in rows:
        a, b, t = r[sign]
        print(f"   {r[0]:6.2f}   {a:9.4f}     " + "  ".join(f"{v:9.6f}" for v in b) + f"       {t.real:+.4f} {t.imag:+.4f}i")
    # the theorem: s|Kg| has a bound, each wave stays near its quiet state for ever, and the matter has a limit
    top = max(r[sign][0] for r in rows)
    assert rows[-1][sign][0] < 1.001 * top and top < 1
    assert all(v < 0.05 for r in rows for v in r[sign][1])
    assert abs(rows[-1][sign][2] - rows[-2][sign][2]) < 0.02

print("\n2. How many quanta each gravitational wave may hold in our universe (estimates)")
c, hbar, G = 2.99792458e8, 1.054571817e-34, 6.6743e-11
year = 3.15576e7 * c


def coupling(length, n, H, r=4.0):
    """The coupling 36 e nu (k e + 2 r), and the energy if all waves were full, relative to the background."""
    rho = 3 * H ** 2 / (8 * math.pi * G) * c ** 2
    k = 3 * hbar * H / 4  # so that log s / (2 k) is the cosmic time over hbar
    nu = 2 * (4 * math.pi / 3) / length ** 3 * k * k / rho  # two polarisations, all waves above this length
    e = 2 * (n + 1) * 2 * math.pi * hbar * c / length / k ** 2
    return 36 * e * nu * (k * e + 2 * r), 1.5 * e * nu


def quanta(length, H):
    lo, hi = 0.0, 90.0
    for _ in range(200):
        mid = (lo + hi) / 2
        g, share = coupling(length, 10 ** mid, H)
        lo, hi = (mid, hi) if g < 1 and share <= 0.5 else (lo, mid)
    return lo


today = 1.8e-18
found = {}
for name, length in (("1000 km", 1e6), ("one light year", year), ("a thousandth of the Hubble length", c / today / 1000), ("the Hubble length", c / today)):
    found[name] = quanta(length, today)
    print(f"   wavelengths above {name:34s} ({length:.1e} m): up to about 10^{found[name]:.0f} quanta in each wave")
amplitude, frequency = 1e-21, 100.0
density = c ** 2 / (32 * math.pi * G) * (2 * math.pi * frequency * amplitude) ** 2
detected = density * (c / frequency) ** 3 / (2 * math.pi * hbar * frequency)
print(f"   for comparison: a wave like the first one detected, 10^-21 at 100 Hz, has about 10^{math.log10(detected):.0f} quanta per cube of its wavelength")
assert 7 < found["1000 km"] < 9 and 31 < found["one light year"] < 34
print("ok")
