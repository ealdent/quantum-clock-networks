#!/usr/bin/env python3
"""Floating-point check: solve the equation for the pair and the size of the universe step by step.

The unknowns are the amplitudes f and g of the two parts as functions of the size s (the square root of the volume),
    f'' = -(M f + i m g),   g'' = -(M g - i m f),
in units in which the constant in front is one. The formulas of Grow.lean are used only for the slope at the start and to compare."""
import cmath
import math

m = 1.0


def solve(M, a, b, end, n):
    root = lambda E: cmath.sqrt(complex(-E)) if E < 0 else 1j * math.sqrt(E)
    k1, k2 = root(M + m), root(M - m)
    y = [(a + b) / 2, -1j * (a - b) / 2, -(k1 * a + k2 * b) / 2, 1j * (k1 * a - k2 * b) / 2]
    def slope(y): return [y[2], y[3], -(M * y[0] + 1j * m * y[1]), -(M * y[1] - 1j * m * y[0])]
    h, out = end / n, []
    for i in range(n + 1):
        w = abs(y[0]) ** 2 + abs(y[1]) ** 2
        out.append((i * h, abs(y[0]) ** 2 / w))
        p = slope(y)
        q = slope([u + h / 2 * v for u, v in zip(y, p)])
        r = slope([u + h / 2 * v for u, v in zip(y, q)])
        t = slope([u + h * v for u, v in zip(y, r)])
        y = [u + h / 6 * (A + 2 * B + 2 * C + D) for u, A, B, C, D in zip(y, p, q, r, t)]
    return out


def main():
    a, b = 1.0, 1.0
    for M in (0.0, 0.5, 0.9):
        run = solve(M, a, b, 12.0 if M < 0.6 else 20.0, 6000)
        assert abs(run[-1][1] - 0.5) < 0.02, (M, run[-1])
        print(f"other matter {M} m: the share of the first part goes from {run[0][1]:.2f} to {run[-1][1]:.3f} and stays")
    for M in (1.0, 2.0, 25.0):
        rate = math.sqrt(M + m) - math.sqrt(M - m)
        turn = 2 * math.pi / rate
        run = solve(M, a, b, 3 * turn, 24000)
        assert max(abs(x - (0.5 + 0.5 * math.cos(rate * s))) for s, x in run) < 1e-6
        plain = m / math.sqrt(M)
        assert plain < rate <= math.sqrt(2) * plain * (1 + 1e-12)
        print(f"other matter {M} m: the share swings between 0 and 1 for ever, {rate / plain:.4f} times as fast as without its own energy")
    print("all checks passed")


if __name__ == "__main__":
    main()
