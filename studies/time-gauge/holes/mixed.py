"""One state without time that contains two black holes: a question about a body is answered as in a mixture of the two.

The sphere has the size b = 1 - s, and c = a^2 b.  The body has two levels and the inner energy H = [[0, g], [g, 0]].  The
equation without time is  d_s d_c Psi = - k (k - H / a) Psi  with  k = (length of the tube) / 2G.

On the two near edges the state is a sum of two quick waves with the units of length q = 1 and q = 1.6.  The body begins in
the first level in both of them.  In the wave q the sizes of space follow the paths c = n + q^2 s, and by relativity the
body then has the age  t = q * (sum of sqrt(b / c) over s).  So at the same sizes the body has two different ages.

The script solves the equation on a grid and knows nothing of Schroedinger's equation inside.  It asks: given that the sizes
are in some range, what is the chance of the second level?  By Mixedinside.inside the answer is the one of the mixture,
sum of x^2 sin^2(g t) over the two waves, divided by the sum of x^2, up to an error that falls like one over k.
For comparison it prints the chance in each of the two black holes alone.
Standard library only.
"""
import cmath
import math

C0, C1, T, G = 0.4, 2.0, 0.9, 2.5
UNITS = (1.0, 1.6)
RANGES = ((0.15, 0.30, 0.9, 1.5), (0.45, 0.60, 0.9, 1.5), (0.70, 0.85, 1.2, 1.9), (0.20, 0.35, 0.5, 1.0))


def bend(c):
    return c if c >= C0 else c + 4 / C0**2 * (C0 - c) ** 3


def pace(s, c):
    return math.sqrt((1 - s) / bend(c))


def size(i, n):
    """The amplitude of the two waves, one number for each mass of the black hole."""
    return 1 + 0.3 * math.sin(2 * n) if i == 0 else 0.8 - 0.2 * math.cos(3 * n)


def age(q, s, c, m=24):
    """Proper time of the body since s = 0 on the path of the unit q through the sizes s and c (Simpson)."""
    if s == 0:
        return 0.0
    d = s / m
    f = lambda j: pace(j * d, c - q * q * (s - j * d))
    return q * d / 3 * (f(0) + f(m) + sum((4 if j % 2 else 2) * f(j) for j in range(1, m)))


def solve(k, sign, ns, nc):
    """The level with the energy sign * g / a.  Gives the values on every fourth row and every fourth point of c."""
    ds, dc = T / ns, (C1 - C0) / nc
    row = [sum(cmath.exp(1j * k * c / q) * size(i, c) for i, q in enumerate(UNITS)) for c in (C0 + j * dc for j in range(nc + 1))]
    root = [1 / math.sqrt(C0 + (j + 0.5) * dc) for j in range(nc)]
    keep = {0: row[::4]}
    for n in range(ns):
        s, b = (n + 1) * ds, math.sqrt(1 - (n + 0.5) * ds)
        left = sum(cmath.exp(1j * (k * (C0 / q + q * s) - sign * G * age(q, s, C0))) * size(i, C0 - q * q * s) for i, q in enumerate(UNITS))
        new = [left]
        put = new.append
        f = ds * dc * k / 4
        for j in range(nc):
            w = f * (k - sign * G * b * root[j])
            x0, x1 = row[j], row[j + 1]
            left = (x1 + left - x0 - w * (x0 + x1 + left)) / (1 + w)
            put(left)
        row = new
        if (n + 1) % 4 == 0:
            keep[n + 1] = row[::4]
    return keep


def chances(k, ns, nc):
    up, down = solve(k, 1, ns, nc), solve(k, -1, ns, nc)
    out = []
    for s0, s1, u, v in RANGES:
        all_, two = 0.0, 0.0
        for n in up:
            if s0 <= n * T / ns <= s1:
                for j in range(len(up[n])):
                    if u <= C0 + 4 * j * (C1 - C0) / nc <= v:
                        x, y = up[n][j], down[n][j]
                        all_ += abs(x) ** 2 / 2 + abs(y) ** 2 / 2
                        two += abs(x - y) ** 2 / 4
        out.append(two / all_)
    return out


def mixture(m=40):
    out = []
    for s0, s1, u, v in RANGES:
        weight, two = [0.0, 0.0], [0.0, 0.0]
        for a in range(m):
            for b in range(m):
                s, c = s0 + (a + 0.5) * (s1 - s0) / m, u + (b + 0.5) * (v - u) / m
                for i, q in enumerate(UNITS):
                    x = size(i, c - q * q * s) ** 2
                    weight[i] += x
                    two[i] += x * math.sin(G * age(q, s, c)) ** 2
        out.append((sum(two) / sum(weight), two[0] / weight[0], two[1] / weight[1]))
    return out


def main():
    want = mixture()
    worst = {}
    for k in (25, 50, 100, 200):
        got = chances(k, 20 * k, 30 * k)
        worst[k] = max(abs(x - y[0]) for x, y in zip(got, want))
        print("k = %3d: chance of the second level, state without time and mixture of two black holes" % k)
        for (s0, s1, u, v), x, y in zip(RANGES, got, want):
            print("  size of the sphere %.2f to %.2f, c %.1f to %.1f: %.4f and %.4f | in one black hole alone %.4f, in the other %.4f" % (1 - s1, 1 - s0, u, v, x, *y))
        print("  largest difference %.5f" % worst[k])
    assert worst[200] < 0.01 and worst[200] < worst[25] / 3
    assert all(abs(y[1] - y[2]) > 0.05 for y in want)


if __name__ == "__main__":
    main()
