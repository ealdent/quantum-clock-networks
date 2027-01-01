"""A body at rest inside of a black hole, from the equation without time.

The sphere has the size b = r - s, and c = a^2 b.  The body has two levels and the inner energy H = [[0, g], [g, 0]].
In the pace in which the sphere shrinks evenly its energy is H / a = H sqrt(b / c).  The equation without time is

    d_s d_c Psi = - k (k - H / a) Psi,        k = (length of the tube) / 2G.

With Psi = exp(i k (c + s)) chi it becomes  d_s d_c chi + i k (d_s + d_c) chi - k (H / a) chi = 0.
The script puts in chi on the edges s = 0 and c = c0 and solves this on a grid.  It never uses Schroedinger's equation inside.
Then it compares the chance of the second level with sin^2(g tau), where tau is the proper time that relativity gives
for the known black hole 2 m = b + c.  The error must fall like one over k.
Standard library only.
"""
import cmath
import math

R, C0, C1, T, G = 1.0, 0.4, 2.0, 0.9, 2.5


def bend(c):
    return c if c >= C0 else c + 4 / C0**2 * (C0 - c) ** 3


def proper(s, n, m=400):
    """Proper time from b = R to b = R - s on the path c = n + s (Simpson). Below c0 the smooth continuation is used."""
    if s == 0:
        return 0.0
    f = lambda x: math.sqrt(R - x) / math.sqrt(bend(n + x))
    d = s / m
    return d / 3 * (f(0) + f(s) + sum((4 if j % 2 else 2) * f(j * d) for j in range(1, m)))


def level(k, e, ns, nc):
    """chi for one eigenvalue e of H, on all grid points c and at four sizes of the sphere."""
    ds, dc = T / ns, (C1 - C0) / nc
    row = [1.0 + 0j] * (nc + 1)  # the body starts in the first level for every mass
    keep = {}
    ic = [1 / math.sqrt(C0 + (j + 0.5) * dc) for j in range(nc)]
    p, q, m = 1 / (ds * dc), 1j * k / (2 * ds), 1j * k / (2 * dc)
    for i in range(ns):
        pace = math.sqrt(R - (i + 0.5) * ds)
        new = [cmath.exp(-1j * e * proper((i + 1) * ds, C0 - (i + 1) * ds))]
        left = new[0]
        for j in range(nc):
            v = k * e * pace * ic[j] / 4
            x00, x01 = row[j], row[j + 1]
            # box scheme: all four terms at the middle of the cell
            rest = (x00 - left - x01) * p + q * (left - x00 - x01) + m * (x01 - x00 - left) - v * (x00 + x01 + left)
            left = -rest / (p + q + m - v)
            new.append(left)
        row = new
        if (i + 1) * 3 % ns == 0:
            keep[(i + 1) * 3 // ns] = row
    return keep


def run(k, ns, nc):
    up, down = level(k, G, ns, nc), level(k, -G, ns, nc)
    worst, table = 0.0, []
    for part in (1, 2, 3):
        s = T * part / 3
        total = 0.0
        for j in range(0, nc + 1, 4):
            c = C0 + (C1 - C0) * j / nc
            t = proper(s, c - s, 200)
            a, b = up[part][j], down[part][j]
            one, two = (a + b) / 2, (a - b) / 2
            total += abs(one - math.cos(G * t)) ** 2 + abs(two + 1j * math.sin(G * t)) ** 2
            if abs(c - (0.5 + s)) < 1e-9:
                table.append((R - s, t, abs(two) ** 2 / (abs(one) ** 2 + abs(two) ** 2), math.sin(G * t) ** 2))
        worst = max(worst, math.sqrt(total / (nc // 4 + 1)))
    return worst, table


def main():
    out = {}
    for k in (50, 100, 200, 400):
        out[k] = run(k, 480, 640)
        print("k = %3d: error of the state, root of the mean square over c, largest of three sizes: %.5f" % (k, out[k][0]))
    fine = run(400, 960, 1280)[0]
    print("k = 400 on a grid twice as fine: %.5f" % fine)
    print("black hole with 2 m = %.1f, k = 400" % (R + 0.5))
    print("size of the sphere | proper time of relativity | chance of the second level: from the state without time | sin^2(g tau)")
    for b, t, p, q in out[400][1]:
        print("%18.2f | %25.4f | %54.4f | %12.4f" % (b, t, p, q))
    ks = sorted(out)
    for a, b in zip(ks, ks[1:]):
        assert 1.8 < out[a][0] / out[b][0] < 2.2, (a, b)
    assert abs(fine - out[400][0]) < 0.1 * fine
    assert len(out[400][1]) == 3


if __name__ == "__main__":
    main()
