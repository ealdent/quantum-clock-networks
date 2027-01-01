#!/usr/bin/env python3
"""Gravitational waves without a limit on their energy, checked in floating point.

Part 1 solves the whole constraint x' = k s y, y' = -k s (1 + K + b H) x for two waves and one two-level piece of matter.
A computer can keep only finitely many levels. The run is therefore repeated with more and more levels in each wave. If
the energy had to be cut off, the results would change with the number of levels. They do not. The first wave and the
matter start in an arbitrary state. The second wave comes in later, in its quiet state. Its energy joins levels that
differ by two, so only even levels are needed.
Part 2 puts in the numbers of our universe. Standard library only.
"""
import cmath
import math
import random

ENTRY = (1.0, math.sqrt(2.0))
K0, SIZE, NU = 4.0, 0.12, 3.0


def run(levels, end, steps):
    """levels: how many even levels each wave keeps."""
    random.seed(5)
    n = [2 * i for i in range(levels)]
    kin = [[0.0] * levels for _ in n]  # g g and f f between even levels, for f = (a + b)/sqrt 2 and g = -i (a - b)/sqrt 2
    pot = [[0.0] * levels for _ in n]
    for i, m in enumerate(n):
        kin[i][i] = pot[i][i] = m + 0.5
        if i + 1 < levels:
            c = math.sqrt((m + 1) * (m + 2)) / 2
            kin[i][i + 1] = kin[i + 1][i] = -c
            pot[i][i + 1] = pot[i + 1][i] = c

    def strengths(j, s):
        S = ENTRY[j]
        return SIZE / S ** 2 * (S / s) ** 4, SIZE / S ** 2 * (S / s) ** (4 / 3)

    def amplitudes(j, s):
        """The two numbers x and y of the quiet state, by the equations of Amplitude.lean."""
        x, y = 1 / math.sqrt(2) + 0j, 1j / math.sqrt(2)
        t, count = ENTRY[j], 400
        h = (s - t) / count
        def slope(t, x, y):
            a, b = strengths(j, t)
            return K0 * t * b * y, -K0 * t * a * x
        for _ in range(count if s > t else 0):
            a1 = slope(t, x, y)
            a2 = slope(t + h / 2, x + h / 2 * a1[0], y + h / 2 * a1[1])
            a3 = slope(t + h / 2, x + h / 2 * a2[0], y + h / 2 * a2[1])
            a4 = slope(t + h, x + h * a3[0], y + h * a3[1])
            x += h / 6 * (a1[0] + 2 * a2[0] + 2 * a3[0] + a4[0])
            y += h / 6 * (a1[1] + 2 * a2[1] + 2 * a3[1] + a4[1])
            t += h
        return x, y

    table = {}

    def matrix(j, s):
        """The energy of wave j without its mean, as diagonal and first side diagonal."""
        if s < ENTRY[j] - 1e-12:
            return None
        if (j, s) not in table:
            a, b = strengths(j, s)
            x, y = amplitudes(j, s)
            m = a * abs(x) ** 2 + b * abs(y) ** 2
            table[j, s] = ([a * kin[i][i] + b * pot[i][i] - m for i in range(levels)], [a * kin[i][i + 1] + b * pot[i][i + 1] for i in range(levels - 1)])
        return table[j, s]

    size = 2 * levels * levels
    place = (2, 2 * levels)

    def energy(s, v):
        out = [0j] * size
        for j in (0, 1):
            M = matrix(j, s)
            if M is None:
                continue
            d, o = M
            p = place[j]
            for i in range(size):
                l = (i // p) % levels
                out[i] += d[l] * v[i]
                if l + 1 < levels:
                    out[i] += o[l] * v[i + p]
                    out[i + p] += o[l] * v[i]
        return out

    def turn(x, y, s, h):
        mid = s + h / 2
        w, b = K0 * mid * h, 1 / (K0 * mid) ** 2
        ux, uy, tx, ty = x[:], y[:], x[:], y[:]
        for r in range(1, 80):
            kx = energy(mid, tx)
            tx, ty = [w / r * v for v in ty], [-w / r * (u * (1 + b * NU * (i & 1)) + c) for i, (u, c) in enumerate(zip(tx, kx))]
            ux, uy = [p + q for p, q in zip(ux, tx)], [p + q for p, q in zip(uy, ty)]
            if max(map(abs, tx)) + max(map(abs, ty)) < 1e-14:
                break
        return ux, uy

    def quiet(j, s, sign):
        """The state that x f + y g sends to zero, on the even levels."""
        x, y = amplitudes(j, s)
        if sign < 0:
            x, y = x.conjugate(), -y.conjugate()
        down, up = x - 1j * y, x + 1j * y  # x f + y g = (down a + up b)/sqrt 2
        v = [1 + 0j]
        for i in range(levels - 1):
            v.append(-up / down * math.sqrt((n[i] + 1) / (n[i] + 2)) * v[-1])
        norm = math.sqrt(sum(abs(z) ** 2 for z in v))
        return [z / norm for z in v]

    keep = [complex(random.gauss(0, 1), random.gauss(0, 1)) * 0.6 ** (i // 2) for i in range(8)]  # the levels 0, 2, 4, 6 of the first wave
    x = [keep[i] if i < 8 else 0j for i in range(size)]
    y = [0.6 * v for v in x]
    marks, rows = [math.sqrt(v) for v in (2, 4, 8, 16, 32)], []
    grid = sorted({ENTRY[0] + (end - ENTRY[0]) * i / steps for i in range(steps + 1)} | set(marks))
    for s, e in zip(grid, grid[1:]):
        x, y = turn(x, y, s, e - s)
        if any(abs(e - m) < 1e-12 for m in marks):
            z = energy(e, x)
            total = math.sqrt(sum(abs(v) ** 2 for v in x) + sum(abs(v) ** 2 for v in y))
            row = [e * e, e * math.sqrt(sum(abs(v) ** 2 for v in z)) / total]
            for sign in (1, -1):
                g = [u + sign * 1j * v for u, v in zip(x, y)]
                norm = sum(abs(v) ** 2 for v in g)
                q = quiet(1, e, sign)
                inside = sum(abs(sum(q[l].conjugate() * g[i + place[1] * l] for l in range(levels))) ** 2 for i in range(place[1]))
                row.append(math.sqrt(max(norm - inside, 0.0) / norm))
                tie = sum(g[i].conjugate() * g[i + 1] for i in range(0, size, 2)) / norm
                row.append(tie * cmath.exp(1j * sign * NU * math.log(e) / (2 * K0)))
            rows.append(row)
    return rows


print("1. The whole constraint for two waves and matter, with more and more levels")
all_rows = {}
for levels in (10, 20, 36):
    all_rows[levels] = run(levels, math.sqrt(32.0), 260)
    print(f"levels 0 to {2 * levels - 2} in each wave")
    print("   volume   s|Kx|/|(x,y)|   wave 2 not quiet, growing part   shrinking part    matter, turned back")
    for r in all_rows[levels]:
        print(f"   {r[0]:6.1f}   {r[1]:11.7f}     {r[2]:14.8f}         {r[4]:14.8f}       {r[3].real:+.6f} {r[3].imag:+.6f}i")
a, b, c = (all_rows[levels] for levels in (10, 20, 36))
change = [max(abs(u - v) for r, t in zip(p, q) for u, v in zip(r, t)) for p, q in ((a, b), (b, c))]
print(f"largest change of any number, from 10 to 20 even levels: {change[0]:.1e}, from 20 to 36: {change[1]:.1e}")
assert change[1] < 1e-4 and change[1] < change[0] / 5
assert max(r[1] for r in c) < 1.5 and all(r[2] < 0.05 and r[4] < 0.05 for r in c)
assert abs(c[-1][3] - c[-2][3]) < abs(c[2][3] - c[1][3])

print("\n2. Which wavelengths the theorem covers in our universe (estimates)")
C, HBAR, G = 2.99792458e8, 1.054571817e-34, 6.6743e-11


def coupling(length, H):
    rho = 3 * H ** 2 / (8 * math.pi * G) * C ** 2
    k = 3 * HBAR * H / 4  # so that log s / (2 k) is the cosmic time over hbar
    nu = 2 * (4 * math.pi / 3) / length ** 3 * k * k / rho  # two polarisations, all waves above this length
    e = math.pi * HBAR * C / length / k ** 2  # half a quantum
    return 6 * e * nu * (612 * (12 * k * e + 10) + 1.5), 72 * e * nu


today = 1.8e-18
for name, length in (("10 km", 1e4), ("1000 km", 1e6), ("one light year", 3.15576e7 * C)):
    g, share = coupling(length, today)
    print(f"   shortest wavelength {name:15s}: coupling {g:.0e}, 72 e nu = {share:.0e}")
    assert g < 1 and share < 1 / 24
def shortest(H):
    """The shortest wavelength for which all waves above it meet the conditions of the theorem."""
    lo, hi = -40.0, math.log10(C / H)
    for _ in range(100):
        mid = (lo + hi) / 2
        g, share = coupling(10 ** mid, H)
        lo, hi = (lo, mid) if max(g, 24 * share) < 1 else (mid, hi)
    return 10 ** hi


now, early = shortest(today), shortest(1e22 / 6.582119569e-16)
print(f"   with the energy of empty space of today: all gravitational waves longer than about {now / 1000:.1f} km")
print(f"   during inflation at 10^13 GeV: longer than about {early:.1e} m, {early * 1e22 / 6.582119569e-16 / C:.1e} of the Hubble length")
assert 1000 < now < 10000 and early * 1e22 / 6.582119569e-16 / C < 1
print("ok")
