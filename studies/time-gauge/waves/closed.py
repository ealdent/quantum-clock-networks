#!/usr/bin/env python3
"""Floating-point check: the closed universe with its two exact gravitational waves, and matter at rest, with positive energy of empty space.

The constraint  Psi'' = -(s^2 - 4/9 s^(-2) (d1^2 + d2^2) + s^(2/3) U(h1, h2) + E) Psi  is solved step by step in the size s, on a grid of the
two amplitudes and for three energies E of the matter. U is the energy of the curvature of the closed space, times 1/50, and capped at 150,
which changes it only at the corners of the grid. It is negative in the middle and has steep walls and three channels. The start is far from a trial solution."""
import cmath
import math

N, L, SCALE = 33, 1.0, 0.02
DX = 2 * L / (N - 1)
AXIS = [-L + i * DX for i in range(N)]
ENERGIES = (0.0, 2.0, 4.0)
SIZES = (1.5, 2.0, 4.0, 8.0, 16.0)


def bent(x, y):
    a, b, c = math.exp(2 * (x + math.sqrt(3) * y)), math.exp(2 * (x - math.sqrt(3) * y)), math.exp(-4 * x)
    return (a * a + b * b + c * c - 2 * (a * b + b * c + c * a)) / 2


POINTS = [(x, y) for x in AXIS for y in AXIS]
U = [min(SCALE * bent(x, y), 150.0) for x, y in POINTS]
PAD = [0j] * (2 * N)


def slopes(y):
    """The sum of the two second derivatives on the grid, to fourth order, times 12 DX^2. The state is zero beyond the grid."""
    z = PAD + y + PAD
    down = [16 * (b + d) - a - e for a, b, d, e in zip(z, z[N:], z[3 * N:], z[4 * N:])]
    out = []
    for i in range(0, N * N, N):
        r = [0j, 0j] + y[i:i + N] + [0j, 0j]
        out += [16 * (b + d) - a - e - 60 * c for a, b, c, d, e in zip(r, r[1:], r[2:], r[3:], r[4:])]
    return [a + b for a, b in zip(down, out)]


def solve(energy, y, v, turn=0.15):
    """Runge and Kutta for Psi and its derivative. A step is a fixed part of a turn."""
    s, out = SIZES[0], []
    def bend(s, y):
        k, c, u = s * s + energy, 4 / 9 / s ** 2 / (12 * DX * DX), s ** (2 / 3)
        return [c * d - (k + u * h) * x for x, d, h in zip(y, slopes(y), U)]
    for end in SIZES[1:]:
        while s < end - 1e-9:
            t = min(turn / s, 0.04, end - s)
            a1 = bend(s, y)
            v2 = [q + t / 2 * a for q, a in zip(v, a1)]
            a2 = bend(s + t / 2, [x + t / 2 * q for x, q in zip(y, v)])
            v3 = [q + t / 2 * a for q, a in zip(v, a2)]
            a3 = bend(s + t / 2, [x + t / 2 * q for x, q in zip(y, v2)])
            v4 = [q + t * a for q, a in zip(v, a3)]
            a4 = bend(s + t, [x + t * q for x, q in zip(y, v3)])
            y = [x + t / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(y, v, v2, v3, v4)]
            v = [x + t / 6 * (a + 2 * b + 2 * c + d) for x, a, b, c, d in zip(v, a1, a2, a3, a4)]
            s += t
        out.append((s, [(math.sqrt(s) * a + 1j * b / math.sqrt(s) + 1j * a / (2 * s ** 1.5)) / 2 for a, b in zip(y, v)]))
    return out


def still(energy, s, g):
    """The growing part without its phase and without the one time log(s)/2."""
    return [cmath.exp(1j * (s * s / 2 + 0.75 * s ** (2 / 3) * u + energy * math.log(s) / 2)) * a for u, a in zip(U, g)]


def norm(x): return math.sqrt(sum(abs(a) ** 2 for a in x)) * DX


def main():
    start = [math.exp(-((x - 0.05) ** 2 + (y + 0.1) ** 2) / 0.1) * cmath.exp(2j * x + 1j * y) for x, y in POINTS]
    runs = {}
    for e in ENERGIES:
        r = cmath.sqrt(SIZES[0] ** 2 + e)
        runs[e] = solve(e, start, [-1j * r * x for x in start])
    for e in ENERGIES:
        rest = [still(e, s, g) for s, g in runs[e]]
        moves = [norm([a - b for a, b in zip(x, y)]) / norm(y) for x, y in zip(rest, rest[1:])]
        print(f"energy {e:g}: without its phase and the one time, the whole state still changes by " + ", ".join(f"{x:.4f}" for x in moves) + " when the size doubles")
        assert all(b < a / 1.5 for a, b in zip(moves, moves[1:])), moves
        outer = [norm([a if math.hypot(*p) > 0.6 else 0 for a, p in zip(g, POINTS)]) / norm(g) for _, g in runs[e]]
        print("  the part at amplitudes beyond 0.6, relative to the state, is " + ", ".join(f"{x:.4f}" for x in outer))
        assert abs(outer[3] - outer[2]) < 0.01 < abs(outer[1] - outer[0])
    for e in ENERGIES[1:]:
        ties = [sum(b * a.conjugate() for a, b in zip(g, h)) for (_, g), (_, h) in zip(runs[0.0], runs[e])]
        read = []
        for (s, _), (t, _), a, b in zip(runs[e], runs[e][1:], ties, ties[1:]):
            want = math.log(t / s) / 2
            read.append(want - cmath.phase(b / a * cmath.exp(1j * e * want)) / e)
        print(f"energies 0 and {e:g} together, over all amplitudes: the matter turns by the times " + ", ".join(f"{x:.4f}" for x in read) + f" when the size doubles. log(s)/2 gives {math.log(2) / 2:.4f}")
        assert abs(read[-1] - math.log(2) / 2) < 0.01 and all(abs(b - math.log(2) / 2) < abs(a - math.log(2) / 2) for a, b in zip(read, read[1:]))


if __name__ == "__main__":
    main()
    print("PASS: floating-point calculations.")
