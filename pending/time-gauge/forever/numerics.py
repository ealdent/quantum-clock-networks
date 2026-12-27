#!/usr/bin/env python3
"""Waves that come in for ever at a fixed shortest wavelength, checked step by step in floating point.

Part 1 solves the whole constraint x' = k s y, y' = -k s (1 + K + b H) x for waves with two levels each
and one two-level piece of matter. One wave comes in per unit of volume. The state starts with a growing and a
shrinking part, and the first wave and the matter start in an arbitrary state. The script prints what
the theorem bounds: s |K g| / |g| for both parts g = x + iy and x - iy, next to what s |K| could be, and the mean value that ties the
two levels of the matter together, turned back by the time log s / (2k) with the sign of the part.
Part 2 puts in the numbers of our universe. Standard library only.
"""
import cmath
import math
import random

random.seed(7)


def run(waves, k, pair, mass, nu, steps):
    """Exact two-level waves. Wave j has the energy pair * strength * (cos t, sin t), whose axis turns as
    space expands, because its momentum falls and its mass does not."""
    dim = 2 ** (waves + 1)
    s0, s1 = 1.0, math.sqrt(waves + 1.0)
    bits = [[(i >> (j + 1)) & 1 for i in range(dim)] for j in range(waves)]
    flips = [[i ^ (1 << (j + 1)) for i in range(dim)] for j in range(waves)]
    matter = [(i & 1) * nu for i in range(dim)]

    def strength(j, s):
        t = s * s / (j + 1)  # wave j comes in at the volume j + 1
        return 0.0 if t <= 1 else (1 - 1 / t) ** 2

    def axis(j, s):
        a = (s * s / (j + 1)) ** (1 / 3)  # growth of the length since it came in
        q = 1.0 / a
        e = math.hypot(q, mass)
        return pair * strength(j, s) * mass / s ** 2, pair * strength(j, s) * q / s ** 2, e

    # the quiet state of each wave: it follows Schroedinger's equation by itself, from the lowest state at entry
    quiet = []
    for j in range(waves):
        c, d = mass, 1.0
        n = math.hypot(c, d)
        lo = (-d, c + n)  # lowest state of c sz + d sx
        z = math.hypot(*lo)
        quiet.append([complex(lo[0] / z), complex(lo[1] / z)])

    def slope(j, s, v):
        c, d, _ = axis(j, s)
        f = -0.5j * k * s
        return f * (c * v[0] + d * v[1]), f * (d * v[0] - c * v[1])

    def mean(j, s, v):
        c, d, _ = axis(j, s)
        return c * (abs(v[0]) ** 2 - abs(v[1]) ** 2) + 2 * d * (v[0].conjugate() * v[1]).real

    def advance(j, s, h, v):
        a = slope(j, s, v)
        b = slope(j, s + h / 2, (v[0] + h / 2 * a[0], v[1] + h / 2 * a[1]))
        c = slope(j, s + h / 2, (v[0] + h / 2 * b[0], v[1] + h / 2 * b[1]))
        d = slope(j, s + h, (v[0] + h * c[0], v[1] + h * c[1]))
        return [v[i] + h / 6 * (a[i] + 2 * b[i] + 2 * c[i] + d[i]) for i in (0, 1)]

    def energies(s, qs):
        diag, off, base = [0.0] * dim, [], 0.0
        for j in range(waves):
            if strength(j, s) == 0:
                continue
            c, d, _ = axis(j, s)
            base += mean(j, s, qs[j])
            b = bits[j]
            for i in range(dim):
                diag[i] += -c if b[i] else c
            off.append((d, flips[j]))
        return [v - base for v in diag], off

    def apply(K, x):
        diag, off = K
        out = [diag[i] * x[i] for i in range(dim)]
        for d, fl in off:
            for i in range(dim):
                out[i] += d * x[fl[i]]
        return out

    def turn(x, y, s, h, K):
        """One step of the constraint with the energies of the middle of the step, by Taylor series."""
        m = s + h / 2
        w, g = k * m * h, 1 / (k * m) ** 2
        ux, uy, tx, ty = x[:], y[:], x[:], y[:]
        for n in range(1, 40):
            kx = apply(K, tx)
            tx, ty = [w / n * v for v in ty], [-w / n * (tx[i] * (1 + g * matter[i]) + kx[i]) for i in range(dim)]
            size = 0.0
            for i in range(dim):
                ux[i] += tx[i]
                uy[i] += ty[i]
                size += abs(tx[i]) + abs(ty[i])
            if size < 1e-13:
                break
        return ux, uy

    # start: wave 0 and the matter arbitrary, all others quiet
    def start():
        first = [complex(random.gauss(0, 1), random.gauss(0, 1)) for _ in range(4)]
        out = []
        for i in range(dim):
            v = first[(i & 1) + 2 * bits[0][i]]
            for j in range(1, waves):
                v *= quiet[j][bits[j][i]]
            out.append(v)
        return out

    x, y = start(), start()
    y = [0.6 * v for v in y]
    rows, marks = [], [s0 * (s1 / s0) ** (i / 6) for i in range(1, 7)]
    balance0 = None
    v0, v1 = s0 * s0, s1 * s1
    for n in range(steps):
        s, e = math.sqrt(v0 + (v1 - v0) * n / steps), math.sqrt(v0 + (v1 - v0) * (n + 1) / steps)
        h = e - s
        mid = [advance(j, s, h / 2, quiet[j]) for j in range(waves)]
        x, y = turn(x, y, s, h, energies(s + h / 2, mid))
        quiet = [advance(j, s + h / 2, h / 2, mid[j]) for j in range(waves)]
        parts = None
        if n == 0 or (marks and e >= marks[0] - 1e-12):
            parts = [[x[i] + sg * 1j * y[i] for i in range(dim)] for sg in (1, -1)]
            sizes = [sum(abs(v) ** 2 for v in g) for g in parts]
            if balance0 is None:
                balance0 = sizes[0] - sizes[1]
        if marks and e >= marks[0] - 1e-12:
            marks.pop(0)
            K = energies(e, quiet)
            line = [e * e]
            for g, sz, sg in zip(parts, sizes, (1, -1)):
                kg = apply(K, g)
                line.append(e * math.sqrt(sum(abs(v) ** 2 for v in kg) / sz))
                tie = sum(g[i].conjugate() * g[i | 1] for i in range(dim) if not i & 1) / sz
                line.append(tie * cmath.exp(1j * sg * nu * math.log(e) / (2 * k)))
            line.append((sizes[0] - sizes[1]) / balance0 - 1)
            line.append(e * sum(math.hypot(*axis(j, e)[:2]) + abs(mean(j, e, quiet[j])) for j in range(waves)))
            rows.append(line)
    return rows


def show(name, rows):
    print(name)
    print("   volume   s|Kg|/|g| growing  shrinking   if all added up   matter, turned back: growing        shrinking          balance")
    for v, a, ta, b, tb, bal, top in rows:
        print(f"   {v:6.2f}   {a:10.4f}       {b:10.4f}     {top:10.4f}         {ta.real:+.4f} {ta.imag:+.4f}i     {tb.real:+.4f} {tb.imag:+.4f}i    {bal:+.0e}")


print("1. The whole constraint, one wave per unit of volume")
cases = (("weak waves", dict(waves=8, k=8.0, pair=0.02, mass=0.5, nu=6.0, steps=900)),
         ("stronger waves", dict(waves=8, k=8.0, pair=0.06, mass=1.0, nu=6.0, steps=900)))
for name, c in cases:
    rows = run(**c)
    show(name, rows)
    # the theorem says: s|Kg| stays bounded, the matter has a limit, and the balance is exact
    assert all(abs(r[5]) < 1e-9 for r in rows)
    assert rows[-1][6] > 1.8 * rows[1][6] and all(rows[-1][i] < 1.2 * rows[2][i] for i in (1, 3))
    drift = max(abs(r[i] - rows[-1][i]) for r in rows[2:] for i in (2, 4))
    assert drift < 0.03, (name, drift)
    # without turning back, the matter keeps moving
    raw = [r[2] * cmath.exp(-1j * c["nu"] * math.log(r[0]) / (4 * c["k"])) for r in rows]
    assert abs(raw[-1] - raw[0]) > 0.1 * abs(raw[0])

print("\n2. How short the waves may be in our universe (estimates for a field like that of electrons)")
c, hbar, G = 2.99792458e8, 1.054571817e-34, 6.6743e-11
h = 2 * math.pi * hbar


def coupling(length, H, crude, r=3.0):
    """The coupling of the theorem for all pairs with a wavelength above the given length."""
    rho = 3 * H ** 2 / (8 * math.pi * G) * c ** 2  # energy density that drives the expansion
    k = 4 * rho / (3 * hbar * H)
    count = 2 * (4 * math.pi / 3) / length ** 3  # pairs of opposite momenta, two for each momentum
    e2 = 2 * h * c / length / rho  # energy of a filled pair
    e1 = e2 if crude else hbar * H / (4 * rho)  # how fast it leaves the quiet state
    e1, first, second = min(e1, e2), count * min(e1, e2), count * e2
    return 2 * k * (e1 * first + e1 * second + e2 * first) + 6 * r * count * (2 * e1 + e2), 2 * first + second


def shortest(H, crude):
    lo, hi = 1e-40, c / H * 100
    for _ in range(300):
        mid = math.sqrt(lo * hi)
        g, size = coupling(mid, H, crude)
        lo, hi = (lo, mid) if g < 1 and size <= 0.5 else (mid, hi)
    return hi


today, early = 1.8e-18, 1e13 * 1.602176634e-10 / hbar
for name, H in (("now, with the energy of empty space", today), ("inflation at 10^13 GeV", early)):
    a, b = shortest(H, True), shortest(H, False)
    print(f"   {name}: Hubble length {c / H:.1e} m, coupling below one for wavelengths above {a:.1e} m (no assumption on the waves), {b:.1e} m (waves that follow the expansion slowly)")
    print(f"      in Hubble lengths: {a * H / c:.1e} and {b * H / c:.1e}")
assert 100 < shortest(today, True) < 3000 and 1e-4 < shortest(today, False) < 3e-3
print("ok")
