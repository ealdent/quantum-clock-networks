"""A body at rest and a moving clock inside of a black hole, from the equation without time.

The sphere has the size b = r - s, and c = a^2 b.  The body has two levels and the inner energy H = [[0, g], [g, 0]].
In the pace in which the sphere shrinks evenly its energy is H / a = H sqrt(b / c).  The equation without time is

    d_s d_c Psi = - k (k - H / a) Psi,        k = (length of the tube) / 2G.

With Psi = exp(i k (c + s)) chi it becomes  d_s d_c chi + i k (d_s + d_c) chi - k (H / a) chi = 0.
The script puts in chi on the edges s = 0 and c = c0 and solves this on a grid.  It never uses Schroedinger's equation inside.
Then it compares the chance of the second level with sin^2(g tau), where tau is the proper time that relativity gives
for the known black hole 2 m = b + c.  The error must fall like one over k.

The second part has a clock that moves along the tube with the momentum P.  Its two levels have the masses M1 and M2, and
the energy of each is sqrt(M^2 + P^2 / a^2) / a.  The clock shows the phase between the levels.  This phase divided by
M1 - M2 is compared with the proper time of the moving clock and with the proper time of a clock at rest.

The third part takes a state whose values on the edges were written down without any thought of a story: waves with several
momenta in both directions, and edges that do not fit them.  For three units of length q it asks for the amplitude to find
the story of the body, at four sizes of the sphere.  By Everyinside.every this amplitude stays the same, up to an error that
falls like one over k.  For comparison it asks for a story in which the body does not change at all.
Standard library only.
"""
import cmath
import math

R, C0, C1, T, G = 1.0, 0.4, 2.0, 0.9, 2.5
M1, M2, P = 3.2, 3.0, 4.0


def bend(c):
    return c if c >= C0 else c + 4 / C0**2 * (C0 - c) ** 3


def added(rate, s, n, m=400):
    """The sum of rate(x, c) along the path c = n + x from x = 0 to x = s (Simpson). Below c0 the smooth continuation is used."""
    if s == 0:
        return 0.0
    d = s / m
    f = lambda j: rate(j * d, bend(n + j * d))
    return d / 3 * (f(0) + f(m) + sum((4 if j % 2 else 2) * f(j) for j in range(1, m)))


def pace(s, c):
    """One over a: the proper time of a body at rest in a unit of s."""
    return math.sqrt(max(R - s, 0.0) / c)


def proper(s, n, m=400):
    return added(pace, s, n, m)


def moving(mass):
    return lambda s, c: pace(s, c) * math.sqrt(mass**2 + (P * pace(s, c)) ** 2)


def level(k, energy, ns, nc):
    """chi for one level with the energy energy(s, c), on all grid points c and at three sizes of the sphere."""
    ds, dc = T / ns, (C1 - C0) / nc
    row = [1.0 + 0j] * (nc + 1)  # the same start for every mass of the black hole
    keep = {}
    mid = [C0 + (j + 0.5) * dc for j in range(nc)]
    p, q, m = 1 / (ds * dc), 1j * k / (2 * ds), 1j * k / (2 * dc)
    for i in range(ns):
        s = (i + 0.5) * ds
        new = [cmath.exp(-1j * added(energy, (i + 1) * ds, C0 - (i + 1) * ds))]
        left = new[0]
        for j in range(nc):
            v = k * energy(s, mid[j]) / 4
            x00, x01 = row[j], row[j + 1]
            # box scheme: all four terms at the middle of the cell
            rest = (x00 - left - x01) * p + q * (left - x00 - x01) + m * (x01 - x00 - left) - v * (x00 + x01 + left)
            left = -rest / (p + q + m - v)
            new.append(left)
        row = new
        if (i + 1) * 3 % ns == 0:
            keep[(i + 1) * 3 // ns] = row
    return keep


def clock(k, ns, nc):
    """Times shown by the moving clock in the black hole 2 m = R + 0.5."""
    one, two = level(k, moving(M1), ns, nc), level(k, moving(M2), ns, nc)
    table = []
    for part in (1, 2, 3):
        s = T * part / 3
        j = round((0.5 + s - C0) / (C1 - C0) * nc)
        assert abs(C0 + (C1 - C0) * j / nc - 0.5 - s) < 1e-9
        shown = -cmath.phase(one[part][j] / two[part][j]) / (M1 - M2)
        own = lambda mass: added(lambda x, c: pace(x, c) * mass / math.sqrt(mass**2 + (P * pace(x, c)) ** 2), s, 0.5)
        table.append((R - s, shown, own(M2), own(M1), proper(s, 0.5)))
    return table


def run(k, ns, nc):
    up, down = level(k, lambda s, c: G * pace(s, c), ns, nc), level(k, lambda s, c: -G * pace(s, c), ns, nc)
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


def start(n, q):
    """The start of the story: zero near the edges, for every size of the sphere."""
    low, high = C0 + 0.05, C1 - 0.05 - q * q * T
    return math.sin(math.pi * (n - low) / (high - low)) ** 4 if low < n < high else 0.0


def any_state(k, ns, nc):
    """A solution for the upper level with edges that were not chosen for any story, at four sizes of the sphere."""
    ds, dc = T / ns, (C1 - C0) / nc

    def first(c):
        return (0.6 * cmath.exp(1j * k * c) * (1 + 0.5 * math.sin(3 * c)) + 0.5 * cmath.exp(1j * (k * c / 0.7 + c * c))
                + 0.4 * cmath.exp(-1j * k * c / 0.8) * math.cos(2 * c) + 0.3 * cmath.exp(2.3j * k * c))

    def edge(s):
        return first(C0) + 0.5 * (cmath.exp(1j * k * s) - 1) + 0.4 * (cmath.exp(-0.8j * k * s) * (1 + s) - 1) + 0.3 * math.sin(1.7 * k * s)

    row = [first(C0 + j * dc) for j in range(nc + 1)]
    root = [1 / math.sqrt(C0 + (j + 0.5) * dc) for j in range(nc)]
    keep = [row]
    for i in range(ns):
        b = math.sqrt(R - (i + 0.5) * ds)
        left = edge((i + 1) * ds)
        new = [left]
        for j in range(nc):
            w = ds * dc * k * (k - G * b * root[j]) / 4
            x0, x1 = row[j], row[j + 1]
            left = (x1 + left - x0 - w * (x0 + x1 + left)) / (1 + w)
            new.append(left)
        row = new
        if (i + 1) * 3 % ns == 0:
            keep.append(row)
    return keep


def found(k, q, g, keep):
    """The amplitude to find the story of a level with the energy g / a, at each of the four sizes."""
    nc = len(keep[0]) - 1
    dc, out = (C1 - C0) / nc, []
    for part, row in enumerate(keep):
        s, total = T * part / 3, 0.0
        for j in range(0, nc + 1, 4):
            c = C0 + dc * j
            x = start(c - q * q * s, q)
            if x:
                turned = added(lambda y, _: pace(y, c - q * q * (s - y)), s, 0.0, 40)
                total += (cmath.exp(1j * (k * (c / q + q * s) - q * g * turned)) * x).conjugate() * row[j] * 4 * dc
        out.append(total)
    return out


def every(k, units=(1.0, 0.7, -0.8)):
    """Two grids, and the error of the grid taken out. For each unit of length: the amplitudes, and the same for a body that does not change."""
    first, second = (any_state(k, n * k, 2 * n * k) for n in (12, 18))
    sharp = lambda q, g: [(2.25 * y - x) / 1.25 for x, y in zip(found(k, q, g, first), found(k, q, g, second))]
    return {q: (sharp(q, G), sharp(q, 0.0)) for q in units}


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
    print("size of the sphere | time shown by the moving clock, k = 400 | its proper time, for each of the two masses | clock at rest")
    hands = clock(400, 480, 640)
    for b, shown, low, high, rest in hands:
        print("%18.2f | %37.4f | %20.4f and %17.4f | %13.4f" % (b, shown, low, high, rest))
    print("a state with any edges: size of the amplitude to find the story at four sizes, and its largest change")
    change = {}
    for k in (50, 100, 200):
        for q, (story, still) in every(k).items():
            change[k, q], other = (max(abs(y - x[0]) for y in x) for x in (story, still))
            print("k = %3d, unit of length %4.1f | %s | change %.5f, for a body that does not change %.5f"
                  % (k, q, " ".join("%.4f" % abs(y) for y in story), change[k, q], other))
            assert k < 200 or other > 20 * change[k, q], (k, q)
            assert k < 200 or 3 * change[k, q] < change[50, q], q
    ks = sorted(out)
    for a, b in zip(ks, ks[1:]):
        assert 1.8 < out[a][0] / out[b][0] < 2.2, (a, b)
    assert abs(fine - out[400][0]) < 0.1 * fine
    assert len(out[400][1]) == 3
    for b, shown, low, high, rest in hands:
        assert low - 2e-3 < shown < high + 2e-3 and shown < 0.9 * rest, b


if __name__ == "__main__":
    main()
