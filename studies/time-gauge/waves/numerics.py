#!/usr/bin/env python3
"""Floating-point check: one gravitational wave and matter at rest in a universe with positive energy of empty space.

The constraint  Psi'' = -(s^2 - 4/9 s^(-2) d^2/dh^2 + s^(2/3) h^2 + E) Psi  is solved step by step in the size s, on a grid of amplitudes h
of the wave and for three energies E of the matter. The Lean results are used only to compare."""
import cmath
import math

N, L = 121, 3.0
DX = 2 * L / (N - 1)
H = [-L + i * DX for i in range(N)]
ENERGIES = (0.0, 2.0, 4.0)


def second(y):
    """The second derivative on the grid, to fourth order. The state is zero beyond the grid."""
    z = [0j, 0j] + y + [0j, 0j]
    f = 1 / (12 * DX * DX)
    return [f * (16 * (b + d) - a - e - 30 * c) for a, b, c, d, e in zip(z, z[1:], z[2:], z[3:], z[4:])]


def solve(energy, y, v, sizes, turn=0.1):
    """Runge and Kutta for Psi and its derivative. A step is a fixed part of a turn."""
    s, out = sizes[0], []
    hh = [h * h for h in H]
    def bend(s, y):
        k, c, u = s * s + energy, 4 / 9 / s ** 2, s ** (2 / 3)
        return [c * d - (k + u * h) * x for x, d, h in zip(y, second(y), hh)]
    for end in sizes[1:]:
        steps = math.ceil((end * end - s * s) / 2 / turn)
        for _ in range(steps):
            t = (end - s) if s + 1.5 * turn / s > end else turn / s
            a1 = bend(s, y)
            v2 = [q + t / 2 * a for q, a in zip(v, a1)]
            y2 = [x + t / 2 * q for x, q in zip(y, v)]
            a2 = bend(s + t / 2, y2)
            v3 = [q + t / 2 * a for q, a in zip(v, a2)]
            y3 = [x + t / 2 * q for x, q in zip(y, v2)]
            a3 = bend(s + t / 2, y3)
            v4 = [q + t * a for q, a in zip(v, a3)]
            y4 = [x + t * q for x, q in zip(y, v3)]
            a4 = bend(s + t, y4)
            y = [x + t / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(y, v, v2, v3, v4)]
            v = [x + t / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(v, a1, a2, a3, a4)]
            s += t
            if s >= end - 1e-9: break
        s = end
        out.append((y, v))
    return out


def trial(energy, s, phi):
    """The trial solution: each amplitude h keeps its weight, and the matter turns with the time log(s)/2. Returns Psi and its derivative."""
    y, v = [], []
    for h, p in zip(H, phi):
        w = cmath.exp(-1j * (s * s / 2 + 0.75 * s ** (2 / 3) * h * h + energy * math.log(s) / 2)) * p
        rate = -1j * (1 + (s ** (-4 / 3) * h * h + energy / s ** 2) / 2) * w
        y.append(w / math.sqrt(s))
        v.append(math.sqrt(s) * rate - w / (2 * s ** 1.5))
    return y, v


def norm(x): return math.sqrt(sum(abs(a) ** 2 for a in x) * DX)


def scaled(s, y): return [math.sqrt(s) * a for a in y]


PHI = [math.exp(-2 * (h - 0.4) ** 2) * (1 + 0.5j * h) for h in H]


def follows():
    """A solution that starts like the trial solution at the size a stays near it, and the distance falls at least like a^(-2/3)."""
    far = []
    for a in (2.0, 4.0, 8.0):
        sizes = (a, 1.5 * a, 2.2 * a)
        run = solve(ENERGIES[1], *trial(ENERGIES[1], a, PHI), sizes)
        gaps = [norm([x - z for x, z in zip(scaled(s, y), scaled(s, trial(ENERGIES[1], s, PHI)[0]))]) / norm(PHI) for s, (y, _) in zip(sizes[1:], run)]
        far.append(max(gaps))
        print(f"started at the size {a:g}, the solution is away from the trial solution by {gaps[0]:.4f} at {sizes[1]:g} and {gaps[1]:.4f} at {sizes[2]:g}")
    assert far[1] < far[0] * 2 ** (-2 / 3) and far[2] < far[1] * 2 ** (-2 / 3) and far[2] < 0.03


def growing(s, y, v):
    """The part of a solution that turns like a growing universe."""
    return [(math.sqrt(s) * a + 1j * (b / math.sqrt(s) + a / (2 * s ** 1.5))) / 2 for a, b in zip(y, v)]


def one_time():
    """A solution that does not start like the trial solution. The weights of the amplitudes settle, and at each amplitude the matter
    turns with the same time."""
    start = [math.exp(-(h + 0.3) ** 2 / 0.5) * cmath.exp(1.5j * h) for h in H]
    sizes = (2.0, 4.0, 8.0, 16.0, 32.0)
    runs = []
    for e in ENERGIES:
        r = cmath.sqrt(sizes[0] ** 2 + e)
        runs.append([growing(s, y, v) for s, (y, v) in zip(sizes[1:], solve(e, start, [-1j * r * x for x in start], sizes))])
    weights = [[abs(x) ** 2 for x in g] for g in runs[1]]
    total = sum(weights[-1])
    moves = [sum(abs(a - b) for a, b in zip(x, y)) / total for x, y in zip(weights, weights[1:])]
    print("the weights of the amplitudes still change by " + ", ".join(f"{x:.4f}" for x in moves) + " when the size doubles")
    assert all(b < a / 1.5 for a, b in zip(moves, moves[1:])) and moves[-1] < 0.02
    seen = [i for i, h in enumerate(H) if weights[-1][i] > 0.05 * max(weights[-1])][::3]
    spreads = []
    for i, (s, t) in enumerate(zip(sizes[1:], sizes[2:])):
        want = math.log(t / s) / 2  # the time log(s)/2 that has passed
        read = []
        for j, e in ((1, ENERGIES[1]), (2, ENERGIES[2])):
            for n in seen:
                turn = (runs[j][i + 1][n] / runs[0][i + 1][n]) / (runs[j][i][n] / runs[0][i][n])
                read.append(want - cmath.phase(turn * cmath.exp(1j * e * want)) / e)
        print(f"from the size {s:g} to {t:g} the matter turns by a time between {min(read):.4f} and {max(read):.4f}, at {len(seen)} amplitudes and two energies. log(s)/2 gives {want:.4f}")
        spreads.append(max(abs(x - want) for x in read))
    assert all(b < a / 2 for a, b in zip(spreads, spreads[1:])) and spreads[-1] < 0.01


def swings():
    """One wave with h' = p s^(-q-2), p' = -s^(4/3-q-2/3) h: it stops swinging for q > 1/3 and dies down for q below."""
    for q, end in ((1.0, 400.0), (0.6, 400.0), (0.0, 400.0)):
        s, h, p, seen = 1.0, 1.0, 0.3, []
        marks = [end / 8, end / 4, end / 2, end]
        while marks:
            t = min(0.02 * s, 0.01 * s ** (q + 2 / 3), marks[0] - s)
            f = lambda s, h, p: (4 / 9 * p * s ** (-q - 2), -9 / 4 * h * s ** (2 / 3 - q))
            a = f(s, h, p)
            b = f(s + t / 2, h + t / 2 * a[0], p + t / 2 * a[1])
            c = f(s + t / 2, h + t / 2 * b[0], p + t / 2 * b[1])
            d = f(s + t, h + t * c[0], p + t * c[1])
            h += t / 6 * (a[0] + 2 * b[0] + 2 * c[0] + d[0])
            p += t / 6 * (a[1] + 2 * b[1] + 2 * c[1] + d[1])
            s += t
            if s >= marks[0] - 1e-9: seen.append(h); marks.pop(0)
        print(f"q = {q:g}: the amplitude of a wave at the sizes {end / 8:g}, {end / 4:g}, {end / 2:g} and {end:g} is " + ", ".join(f"{x:.4f}" for x in seen))
        if q > 1 / 3: assert abs(seen[3] - seen[2]) < abs(seen[2] - seen[1]) < abs(seen[1] - seen[0]) and abs(seen[3]) > 0.05
        else: assert max(map(abs, seen)) < 0.1


def ties():
    """The phase that ties two contents: the integral of the mixed difference of the square root. When the size doubles, its change is
    multiplied by 2^(1 - 3q - a - b), so it settles if 3q + a + b > 1 and grows without limit if not."""
    def tie(q, a, b, lo, hi, n=400):
        out = 0.0
        for i in range(n):
            x = math.log(lo) + (i + 0.5) * math.log(hi / lo) / n
            s = math.exp(x)
            k, u, v = s ** (2 * q), s ** (-a), s ** (-b)
            r = [math.sqrt(k + z) for z in (0, u, v, u + v)]
            # r0 + r3 - r1 - r2 without loss of digits
            out += s * (v / (r[3] + r[1]) - v / (r[2] + r[0])) * math.log(hi / lo) / n
        return out
    for name, q, a, b in (("matter with matter", 0.0, 0, 0), ("light with light", 0.0, 2 / 3, 2 / 3), ("matter with light", 0.0, 0, 2 / 3), ("matter with light", 0.2, 0, 2 / 3),
                          ("matter with frozen waves", 0.5, 0, -2 / 3), ("matter with frozen waves", 0.6, 0, -2 / 3), ("frozen waves with each other", 0.7, -2 / 3, -2 / 3), ("frozen waves with each other", 0.85, -2 / 3, -2 / 3)):
        r = tie(q, a, b, 2e6, 4e6) / tie(q, a, b, 1e6, 2e6)
        want = 2 ** (1 - 3 * q - a - b)
        assert abs(r / want - 1) < 0.01 and (r < 1) == (3 * q + a + b > 1), (name, q, r, want)
        print(f"q = {q:g}, {name}: each doubling of the size changes the tie {r:.3f} times as much as the last, so it {'settles' if r < 1 else 'grows for ever'}")


if __name__ == "__main__":
    follows()
    one_time()
    swings()
    ties()
    print("PASS: floating-point calculations.")
