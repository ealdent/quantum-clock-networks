"""One state without time that contains two black holes: does the sum show, and what does a clock inside change?

The sphere has the size b = 1 - s, and c = a^2 b.  The equation without time is  d_s d_c Psi = - k (k - E / a) Psi  for each
level E of the clock.  The clock has the levels 0, w, 2w, ..., (d - 1) w, all equally strong at s = 0.  For d = 1 there is no
clock.  On the two near edges the state is a sum of two quick waves with the units of length q = 1 and q = 1.5.

The script solves the equation on a grid.  It asks only for the two sizes of space, and compares with the mixture of the two
black holes.
  first number:   the difference between state and mixture at each size of space, without its sign, added up over the sizes,
                  as a part of the whole.  It bounds the difference for every question about the sizes (Finely.finely).
  second number:  what the clock has in common with itself at the two ages, 2 |x0 x1 shown|, added up in the same way.
  third, fourth:  the chance of the set of all sizes at which the two waves have the same sign, in the state and in the mixture.
                  This set is made of very many narrow strips.
Without a clock the sum shows for every k (Sumshows.sum_shows).  With a good clock it does not (Clockapart.no_sum_shows).
The clock must be light against k: its highest level must stay far below k, or it changes the black hole.
Standard library only.
"""
import cmath
import math

C0, C1, T, W = 0.4, 2.2, 0.5, 9.0
UNITS = (1.0, 1.5)
S0, U, V = 0.2, 1.55, 2.2


def bend(c):
    return c if c >= C0 else c + 4 / C0**2 * (C0 - c) ** 3


def size(i, n):
    """The amplitude of the two waves, one number for each mass of the black hole."""
    return 1 + 0.3 * math.sin(2 * n) if i == 0 else 0.9 - 0.2 * math.cos(3 * n)


def age(q, s, c, m=12):
    """Proper time of the clock since s = 0 on the path of the unit q through the sizes s and c (Simpson)."""
    if s == 0:
        return 0.0
    d = s / m
    f = lambda j: math.sqrt((1 - j * d) / bend(c - q * q * (s - j * d)))
    return q * d / 3 * (f(0) + f(m) + sum((4 if j % 2 else 2) * f(j) for j in range(1, m)))


def solve(k, energy, ns, nc, rows, lo, hi):
    """One level of the clock.  Gives the squares of the values on some rows and on the points lo to hi of c."""
    ds, dc = T / ns, (C1 - C0) / nc
    row = [sum(cmath.exp(1j * k * c / q) * size(i, c) for i, q in enumerate(UNITS)) for c in (C0 + j * dc for j in range(nc + 1))]
    root = [1 / math.sqrt(C0 + (j + 0.5) * dc) for j in range(nc)]
    f, keep = ds * dc * k / 4, {}
    for n in range(ns):
        s, b = (n + 1) * ds, math.sqrt(1 - (n + 0.5) * ds)
        left = sum(cmath.exp(1j * (k * (C0 / q + q * s) - energy * age(q, s, C0))) * size(i, C0 - q * q * s) for i, q in enumerate(UNITS))
        new = [left]
        put = new.append
        for j in range(nc):
            w = f * (k - energy * b * root[j])
            x0, x1 = row[j], row[j + 1]
            left = (x1 + left - x0 - w * (x0 + x1 + left)) / (1 + w)
            put(left)
        row = new
        if n + 1 in rows:
            keep[n + 1] = [abs(x) ** 2 for x in row[lo:hi]]
    return keep


def run(k, most):
    ns, nc = 22 * k // 2, int(19 * k * (C1 - C0))
    ds, dc = T / ns, (C1 - C0) / nc
    lo, hi = math.ceil((U - C0) / dc), int((V - C0) / dc)
    rows = [n for n in range(math.ceil(S0 / ds), ns + 1) if n % 9 == 0]
    add = {n: [0.0] * (hi - lo) for n in rows}
    places = {}
    for n in rows:
        here = []
        for j in range(lo, hi):
            s, c = n * ds, C0 + j * dc
            x = [size(i, c - q * q * s) for i, q in enumerate(UNITS)]
            here.append((x[0] ** 2 + x[1] ** 2, 2 * x[0] * x[1], math.cos(k * (c / UNITS[1] + UNITS[1] * s - c / UNITS[0] - UNITS[0] * s)) > 0))
        places[n] = here
    gap = {n: [age(UNITS[1], n * ds, C0 + j * dc) - age(UNITS[0], n * ds, C0 + j * dc) for j in range(lo, hi, 20)] for n in rows}
    out = {}
    for level in range(most):
        keep = solve(k, W * level, ns, nc, set(rows), lo, hi)
        for n in rows:
            add[n] = [x + y for x, y in zip(add[n], keep[n])]
        d = level + 1
        if d in (1, 2, 4, 8):
            whole = off = common = strips = mixed = 0.0
            for n in rows:
                for j, (x, (mix, two, same)) in enumerate(zip(add[n], places[n])):
                    whole += mix
                    off += abs(x / d - mix)
                    half = W * gap[n][j // 20] / 2
                    common += two * abs(math.sin(d * half) / (d * math.sin(half)))
                    if same:
                        strips += x / d
                        mixed += mix
            out[d] = (off / whole, common / whole, strips / whole, mixed / whole)
    return out


def main():
    res = {k: run(k, m) for k, m in ((50, 4), (100, 8), (200, 8))}
    for k, r in res.items():
        print("k = %d" % k)
        for d, (off, common, strips, mixed) in r.items():
            print("  levels of the clock %d: difference %.3f, in common %.3f, strips: state %.3f, mixture %.3f" % (d, off, common, strips, mixed))
    assert all(r[1][0] > 0.5 for r in res.values())
    assert all(r[1][0] > r[2][0] > r[4][0] for r in res.values()) and res[200][8][0] < res[200][1][0] / 4
    assert all(off < common + 12 / k for k, r in res.items() for off, common, _, _ in r.values())


if __name__ == "__main__":
    main()
