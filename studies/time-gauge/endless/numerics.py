#!/usr/bin/env python3
"""Floating-point checks for infinitely many waves. Standard library only.

1. The exact law for the matter, for random contents that do not commute with each other.
2. One gravitational wave in our kind of universe, started far from its quiet state
   and with a shrinking part. Both parts of the matter settle.
3. The sizes for our universe.
"""
import cmath
import math
import random

I = 1j


def rk4(f, s, v, h):
    a = f(s, v)
    b = f(s + h / 2, [p + h / 2 * q for p, q in zip(v, a)])
    c = f(s + h / 2, [p + h / 2 * q for p, q in zip(v, b)])
    d = f(s + h, [p + h * q for p, q in zip(v, c)])
    return [p + h / 6 * (x + 2 * y + 2 * z + w) for p, x, y, z, w in zip(v, a, b, c, d)]


def dot(u, v):
    return sum(p.conjugate() * q for p, q in zip(u, v))


def pieces(xu, xd, yu, yd, kd, fd, b, bd, om, nu, eu, ed, sg):
    """The part sigma of C = |u><d|, and what disturbs it. kd = K x_d, fd = K' x_d."""
    size, both = dot(xu, xd), dot(xu, yd) + dot(yu, xd)
    weight, kap, k, eta = dot(xu, yd) - dot(yu, xd), dot(xu, kd), dot(xu, fd), ed * dot(xu, xd)
    energy = dot(yu, yd) + size + kap + b * eta
    part = energy + nu * b / 2 * size + sg * I * (weight + nu * b / 4 * both)
    t = om * b / 2
    off = nu * nu * t * b / 4 * both + nu * bd / 2 * size + k + bd * eta + sg * I * (nu * bd / 4 * both - 2 * nu * t * (kap + b * eta) - nu * nu * t * b * size)
    return part, off


def law():
    """The law holds for any contents: two random matrices with different powers of s."""
    rng = random.Random(5)
    worst = 0.0
    for sg in (1, -1):
        n, k = 3, 2.0
        def herm():
            m = [[complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(n)] for _ in range(n)]
            return [[(m[i][j] + m[j][i].conjugate()) / 2 for j in range(n)] for i in range(n)]
        A, B = herm(), herm()
        eu, ed = 0.9, -0.4
        nu = eu - ed
        mul = lambda M, v: [sum(M[i][j] * v[j] for j in range(n)) for i in range(n)]
        K = lambda s, v: [0.5 * s ** -1.3 * p + 0.4 * s ** -2.1 * q for p, q in zip(mul(A, v), mul(B, v))]
        Kd = lambda s, v: [-1.3 * 0.5 * s ** -2.3 * p - 2.1 * 0.4 * s ** -3.1 * q for p, q in zip(mul(A, v), mul(B, v))]
        def split(v):
            return v[:n], v[n:2 * n], v[2 * n:3 * n], v[3 * n:4 * n]
        def look(s, v):
            xu, xd, yu, yd = split(v)
            b = s ** -2 / k ** 2
            return pieces(xu, xd, yu, yd, K(s, xd), Kd(s, xd), b, -2 * b / s, k * s, nu, eu, ed, sg)
        turn = lambda s: cmath.exp(-sg * I * nu * math.log(s) / (2 * k))
        def f(s, v):
            xu, xd, yu, yd = split(v)
            om, b = k * s, s ** -2 / k ** 2
            up = [-om * (p + q + b * eu * p) for p, q in zip(xu, K(s, xu))]
            dn = [-om * (p + q + b * ed * p) for p, q in zip(xd, K(s, xd))]
            return [om * p for p in yu] + [om * p for p in yd] + up + dn + [turn(s) * look(s, v)[1]]
        v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4 * n)] + [0j]
        start, s, h = turn(1.0) * look(1.0, v)[0], 1.0, 1e-3
        for _ in range(4000):
            v = rk4(f, s, v, h)
            s += h
        gone = turn(s) * look(s, v)[0] - start
        worst = max(worst, abs(gone - v[-1]))
        assert abs(gone) > 1e-2
    assert worst < 1e-7
    print(f"The law with random contents: largest mismatch {worst:.1e}.")


def settle():
    """One wave (wave number k l, entry at s = 1), strongly excited, with a shrinking part."""
    k, l, M = 4.0, 2.0, 72
    eu, ed = 0.6, -0.5
    nu = eu - ed
    width = 22.0  # between the width at the entry and the width that the wave keeps in the end
    root = [math.sqrt(j) for j in range(M + 2)]
    def h2p2(v):
        """h^2 v and p^2 v in the oscillator states of this width."""
        hh, pp = [0j] * M, [0j] * M
        for j in range(M):
            lo = root[j] * root[j - 1] * v[j - 2] if j > 1 else 0
            up = root[j + 1] * root[j + 2] * v[j + 2] if j + 2 < M else 0
            hh[j] = ((2 * j + 1) * v[j] + lo + up) / (2 * width)
            pp[j] = ((2 * j + 1) * v[j] - lo - up) * width / 2
        return hh, pp
    def share(s):
        X = l / s ** (2 / 3)
        return (1 + 2 * X * X) / (3 * k * X * s * s)
    def loss(s, d=1e-5):
        return -(share(s + d) - share(s - d)) / (2 * d)
    def KK(s, v):
        hh, pp = h2p2(v)
        b1, be, sh, lo = 4 / 9 / k ** 2 * s ** -4, l * l * s ** (-4 / 3), share(s), loss(s)
        return ([b1 * p + be * q - sh * r for p, q, r in zip(pp, hh, v)], [-4 * b1 / s * p - 4 / 3 * be / s * q + lo * r for p, q, r in zip(pp, hh, v)])
    def f(s, v):
        xu, xd, yu, yd = v[:M], v[M:2 * M], v[2 * M:3 * M], v[3 * M:]
        om, b = k * s, s ** -2 / k ** 2
        return [om * p for p in yu] + [om * p for p in yd] + [-om * (p + q + b * eu * p) for p, q in zip(xu, KK(s, xu)[0])] + [-om * (p + q + b * ed * p) for p, q in zip(xd, KK(s, xd)[0])]
    def see(s, v):
        xu, xd, yu, yd = v[:M], v[M:2 * M], v[2 * M:3 * M], v[3 * M:]
        kd, fd = KK(s, xd)
        out = []
        for sg in (1, -1):
            b = s ** -2 / k ** 2
            size, eta = dot(xu, xd), ed * dot(xu, xd)
            en = dot(yu, yd) + size + dot(xu, kd) + b * eta
            out.append(cmath.exp(-sg * I * nu * math.log(s) / (2 * k)) * (en + sg * I * (dot(xu, yd) - dot(yu, xd))))
        return out
    base = [0j] * M
    base[0], base[2], base[4] = 0.8, 0.5, 0.33j
    grow, shrink = 1.0, 0.45
    x = [(grow + shrink) * p for p in base]
    y = [-I * (grow - shrink) * p for p in base]
    v = [p * 0.7 for p in x] + [p * 0.7 for p in x] + [p * 0.7 for p in y] + [p * 0.7 for p in y]
    s, seen, marks = 1.0, [(1.0, see(1.0, v))], [2.0, 4.0, 8.0]
    for m in marks:
        while s < m - 1e-12:
            h = min(0.03 / (k * s), m - s)
            v = rk4(f, s, v, h)
            s += h
        seen.append((s, see(s, v)))
    top = abs(v[M - 2]) + abs(v[2 * M - 2])
    assert top < 1e-3, top
    print("One excited wave with a shrinking part: size, growing part, shrinking part (each turned back by the time).")
    for s, (g, r) in seen:
        print(f"  {s:4.1f}   {g.real:+.4f}{g.imag:+.4f}i   {r.real:+.4f}{r.imag:+.4f}i")
    step = [max(abs(p - q) for p, q in zip(a[1], b[1])) for a, b in zip(seen, seen[1:])]
    print("  largest change from size to size:", ", ".join(f"{t:.1e}" for t in step))
    assert step[0] > 2 * step[1] > 3 * step[2]
    # without turning back, both parts keep moving
    ang = nu * math.log(2) / (2 * k)
    assert abs(cmath.exp(I * ang) - 1) * abs(seen[-1][1][0]) > 3 * step[2]


def ours():
    """g1 and g2 are what waves of wavelength L add per e-fold of the volume."""
    c, G, hbar = 2.998e8, 6.674e-11, 1.0546e-34
    H = 67.4e3 / 3.0857e22 * math.sqrt(0.685)  # the expansion rate that empty space alone would give
    k = H * c * c / (2 * math.pi * G * hbar)  # one over volume, with the energy of matter in matching units
    print(f"Our universe: k = {k:.2e} per cubic metre.")
    print("  shortest wavelength     sum of shares    sum of costs    e-folds of volume until the costs reach 1%")
    rows = {}
    for name, L in (("1 km", 1e3), ("1000 km", 1e6), ("1 light year", 9.461e15), ("2 pi Hubble lengths", 2 * math.pi * c / H)):
        X = 2 * math.pi * c / H / L
        coef = (1 + 2 * X * X) / (3 * k * X)
        dens = 2 * 4 * math.pi / 3 / L ** 3  # waves of both kinds longer than L, per volume
        g1, g2 = coef * dens, (13.5 * k * coef ** 2 + 3 * coef) * dens
        rows[name] = g1, g2
        print(f"  {name:21s}   {g1:9.1e}        {g2:9.1e}       {0.01 / g2:9.1e}")
    zero = 0.5 * hbar * 2 * math.pi * c / 1e3 / (3 * H * H * c * c / (8 * math.pi * G))
    X = 2 * math.pi * c / H / 1e3
    assert abs((1 + 2 * X * X) / (3 * k * X) / zero - 1) < 1e-6  # the share is the zero-point energy over the energy of empty space
    assert rows["1000 km"][1] < 1e-16 and rows["2 pi Hubble lengths"][1] < 1e-115
    area = 4 * math.pi * (c / H) ** 2 * c ** 3 / (4 * G * hbar)
    print(f"  one over the entropy of the horizon: {1 / area:.1e}")


if __name__ == "__main__":
    law()
    settle()
    ours()
    print("PASS: floating-point calculations.")
