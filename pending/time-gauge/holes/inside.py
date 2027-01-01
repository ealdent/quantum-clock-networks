"""The size of the sphere inside a black hole as a clock for a content with two levels.

The equation without time, d/db d/dc P = K (K - h(b)) P, is solved on a grid of sizes b and of c = a^2 b. Only the state at the
first size is put in, and no time. Then the script asks for the size b and for the momentum k that belongs to c, and compares
what is left of the content with Schroedinger's equation for two levels, solved on its own. It also compares the mean of c with
the classical inside a^2 = 2m/b - 1, that is c = 2m - b. Standard library only.
"""
import cmath, math

K = 40.0                       # length of the tube divided by 2 G, with hbar = c = 1
M2 = 2.0                       # 2 m
B0, B1 = 1.6, 0.5              # the sphere shrinks from B0 to B1
LEFT, RIGHT = -2.5, 4.5        # range of c
SPREAD = 4.0                   # spread of the momentum k around K


def h(b):
    """Energy of the content for each length, as a real symmetric 2x2 matrix (x, y, z) = [[x, y], [y, z]]."""
    return 1.0 / b ** 2, 4.0, -1.0 / b ** 2


def solve(nc, nb, keep):
    """March the slope G = dP/dc in b by Runge-Kutta steps. P is the sum of G from the left. Returns P at the sizes in keep."""
    dc = (RIGHT - LEFT) / nc
    c = [LEFT + i * dc for i in range(nc + 1)]
    # The first state: momentum near K, and c near 2m - b, as for the known black hole. The content starts in its first level.
    start = [cmath.exp(1j * K * x - (SPREAD * (x - (M2 - B0))) ** 2 / 2) for x in c]
    G = [[(1j * K - SPREAD ** 2 * (x - (M2 - B0))) * p for x, p in zip(c, start)], [0j] * (nc + 1)]

    def total(g):
        """Integral from the left, with an error of fourth order in dc."""
        out, s, n = [0j] * len(g), 0j, len(g)
        for i in range(1, n):
            l = g[i - 2] if i > 1 else 0j
            r = g[i + 1] if i < n - 1 else 0j
            s += dc * (13 * (g[i - 1] + g[i]) - l - r) / 24
            out[i] = s
        return out

    def rate(g, b):
        u, v = total(g[0]), total(g[1])
        x, y, z = h(b)
        a, d, o = K * (K - x), K * (K - z), -K * y
        return [[a * p + o * q for p, q in zip(u, v)], [o * p + d * q for p, q in zip(u, v)]]

    def add(g, k, s):
        return [[p + s * q for p, q in zip(g[j], k[j])] for j in (0, 1)]

    db = (B1 - B0) / nb
    found = {0: [total(G[0]), total(G[1])]}
    for n in range(nb):
        b = B0 + n * db
        k1 = rate(G, b)
        k2 = rate(add(G, k1, db / 2), b + db / 2)
        k3 = rate(add(G, k2, db / 2), b + db / 2)
        k4 = rate(add(G, k3, db), b + db)
        G = [[g + db * (p + 2 * q + 2 * r + s) / 6 for g, p, q, r, s in zip(G[j], k1[j], k2[j], k3[j], k4[j])] for j in (0, 1)]
        if (n + 1) * keep % nb == 0:
            found[(n + 1) * keep // nb] = [total(G[0]), total(G[1])]
    return c, dc, found


def part(c, dc, P, k):
    """What the momentum k leaves of the content."""
    w = [cmath.exp(-1j * k * x) * dc for x in c]
    return [sum(p * q for p, q in zip(w, P[j])) for j in (0, 1)]


def schroedinger(v, k, b, e, steps=4000):
    """i dv/db = (K/k) (K - h(b)) v, solved on its own."""
    d = (e - b) / steps

    def f(s, v):
        x, y, z = h(s)
        r = -1j * K / k
        return [r * ((K - x) * v[0] - y * v[1]), r * (-y * v[0] + (K - z) * v[1])]
    for n in range(steps):
        s = b + n * d
        k1 = f(s, v)
        k2 = f(s + d / 2, [v[j] + d / 2 * k1[j] for j in (0, 1)])
        k3 = f(s + d / 2, [v[j] + d / 2 * k2[j] for j in (0, 1)])
        k4 = f(s + d, [v[j] + d * k3[j] for j in (0, 1)])
        v = [v[j] + d * (k1[j] + 2 * k2[j] + 2 * k3[j] + k4[j]) / 6 for j in (0, 1)]
    return v


def norm(v):
    return math.sqrt(sum(abs(x) ** 2 for x in v))


def run(nc, nb, keep=4, ks=(36.0, 40.0, 44.0)):
    """Largest distance from Schroedinger's equation, and the rows of the table for k = K."""
    c, dc, found = solve(nc, nb, keep)
    worst, rows = 0.0, []
    first = {k: part(c, dc, found[0], k) for k in ks}
    at, now = B0, first
    energy = 0.0
    for i in range(1, keep + 1):
        b = B0 + (B1 - B0) * i / keep
        new = {k: schroedinger(now[k], k, at, b) for k in ks}
        for k in ks:
            got, want = part(c, dc, found[i], k), new[k]
            worst = max(worst, norm([x - y for x, y in zip(got, want)]) / norm(first[k]))
        up = abs(part(c, dc, found[i], K)[1]) ** 2 / norm(first[K]) ** 2
        weight = [abs(p) ** 2 + abs(q) ** 2 for p, q in zip(*found[i])]
        mean = sum(x * w for x, w in zip(c, weight)) / sum(weight)
        rows.append((b, up, abs(new[K][1]) ** 2 / norm(first[K]) ** 2, mean))
        at, now = b, new
    return worst, rows


if __name__ == "__main__":
    coarse, _ = run(1400, 600)
    fine, rows = run(2800, 1200)
    print("size of the sphere | chance of the second level: from the state without time | from Schroedinger's equation | mean of c | 2m - b")
    for b, up, want, mean in rows:
        print(f"{b:18.3f} | {up:54.5f} | {want:28.5f} | {mean:9.3f} | {M2 - b:6.3f}")
    print(f"largest error of the content, in parts of its length: grid 1400 x 600: {coarse:.1e}, grid 2800 x 1200: {fine:.1e}")
    assert fine < 1e-3 and fine < coarse / 8, "the error must come from the grid alone"
    assert max(r[1] for r in rows) > 0.5 and min(r[1] for r in rows) < 0.4, "the content must change"
