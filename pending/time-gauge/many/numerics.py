#!/usr/bin/env python3
"""Floating-point check: a field with two momenta drives the expansion together with a background energy s^(2q).

The constraint  Psi'' = -(s^(2q) + B(s)) Psi  is solved step by step in the size s, with B(s) the energy of the two pairs.
Only the start of the growing wave is put in by hand. The Lean results are used only to compare."""
import cmath
import math

m = 1.0
SIDE = [[1 if a >> j & 1 else -1 for a in range(4)] for j in range(2)]


def energy(kap, s, y):
    """B(s) y for two pairs, counted from the lowest energy."""
    out = [0j] * 4
    for j in range(2):
        p = kap[j] * s ** (-2 / 3)
        w = math.sqrt(m * m + p * p)
        for a in range(4): out[a] += m * y[a ^ (1 << j)] + (p * SIDE[j][a] + w) * y[a]
    return out


def solve(q, kap, u, sizes, step=0.03, sign=1.0):
    """Runge and Kutta for Psi and Psi'. The step is a fixed fraction of a turn. Returns Psi and Psi' at the given sizes."""
    s = sizes[0]
    r = cmath.sqrt(sign * s ** (2 * q))
    y = list(u) + [-(1j * r + q / (2 * s)) * x for x in u]
    def slope(s, y):
        b = energy(kap, s, y[:4])
        k = sign * s ** (2 * q)
        return y[4:] + [-(k * x + z) for x, z in zip(y[:4], b)]
    out = [y]
    for end in sizes[1:]:
        while s < end - 1e-12:
            h = min(step / math.sqrt(s ** (2 * q) + 5 * m), end - s)
            a = slope(s, y)
            b = slope(s + h / 2, [x + h / 2 * z for x, z in zip(y, a)])
            c = slope(s + h / 2, [x + h / 2 * z for x, z in zip(y, b)])
            d = slope(s + h, [x + h * z for x, z in zip(y, c)])
            y = [x + h / 6 * (e + 2 * f + 2 * g + i) for x, e, f, g, i in zip(y, a, b, c, d)]
            s += h
        out.append(y)
    return out


def time(q, s): return math.log(s) / 2 if q == 1 else s ** (1 - q) / (2 * (1 - q))


def calm(y):
    """The two moves of the excitations as eigenvectors: amplitudes for the numbers of pairs."""
    return [sum((1 if (a & T).bit_count() % 2 == 0 else -1) * y[a] for a in range(4)) / 2 for T in range(4)]


ENERGY = [2 * m * (2 - T.bit_count()) for T in range(4)]


def turned_back(q, s, y, sign, turn=1):
    """One of the two waves, the growing one for sign 1, with its phase and Schroedinger's equation for the time tau taken out."""
    x = [s ** (q / 2) * z for z in y[:4]]
    p = [s ** (-q / 2) * d + q / 2 * s ** (-q / 2 - 1) * z for z, d in zip(y[:4], y[4:])]
    wave = [cmath.exp(1j * sign * s ** (q + 1) / (q + 1)) * (a + 1j * sign * b) / 2 for a, b in zip(x, p)]
    return [z * cmath.exp(1j * turn * sign * e * time(q, s)) for z, e in zip(calm(wave), ENERGY)]


def distance(x, y): return math.sqrt(sum(abs(a - b) ** 2 for a, b in zip(x, y)))


def exact():
    """With q > 1/3 both waves settle once Schroedinger's equation is taken out, with momenta and pairs made by the expansion.
    What the momenta still do beyond the size s is at most the sum of |kappa| times s^(1/3 - q)/(q - 1/3). The rest is at most
    about E s^(-2q)/4 from the other wave plus E^2 s^(1 - 3q)/(8 (3q - 1)) from bending, with E = 4 m the largest energy."""
    u = [0.5, 0.1 + 0.3j, -0.4j, 0.6]
    for q, sizes in ((1.0, (3, 6, 12, 24, 48)), (0.7, (3, 9, 27, 81, 162))):
        for kap in ((0.0, 0.0), (0.7, 1.3)):
            run = solve(q, kap, u, sizes)
            for sign, name in ((1, "growing"), (-1, "contracting")):
                back = [turned_back(q, s, y, sign) for s, y in zip(sizes, run)]
                size = distance(turned_back(q, sizes[-1], run[-1], 1), [0] * 4)
                moves = [distance(a, b) / size for a, b in zip(back, back[1:])]
                for s, x in zip(sizes, moves):
                    assert x < sum(kap) * s ** (1 / 3 - q) / (q - 1 / 3) + m * s ** (-2 * q) + 2 * m * m * s ** (1 - 3 * q) / (3 * q - 1), (q, kap, name, s, x)
                print(f"q = {q}, {'moving' if any(kap) else 'resting'} pairs, {name} wave: with Schroedinger's equation taken out it still moves by " + ", ".join(f"{x:.4f}" for x in moves))
            bare = [turned_back(q, s, y, 1, 0) for s, y in zip(sizes, run)]
            assert distance(bare[-1], bare[-2]) / size > 0.3  # the control: without this step it keeps turning


def tie():
    """The phase that ties two pairs at rest to each other, from the solutions themselves."""
    for q, sizes, grows in ((-1 / 3, (3, 6, 12, 24, 48), True), (0.0, (3, 6, 12, 24, 48), True), (1 / 3, (3, 9, 27, 81, 243), True), (1.0, (3, 6, 12, 24, 48), False)):
        # amplitudes for no, one and two pairs, each started as a growing wave with its own energy
        phases = []
        for e in (0.0, 2 * m, 4 * m):
            s = sizes[0]
            r = math.sqrt(s ** (2 * q) + e)
            y, z, last, total, out = 1 + 0j, -1j * r - q * s ** (2 * q - 1) / (2 * r * r), 0.0, 0.0, [0.0]
            for end in sizes[1:]:
                while s < end - 1e-12:
                    h = min(0.02 / math.sqrt(s ** (2 * q) + e), end - s)
                    k = lambda t: -(t ** (2 * q) + e)
                    a1, b1 = z, k(s) * y
                    a2, b2 = z + h / 2 * b1, k(s + h / 2) * (y + h / 2 * a1)
                    a3, b3 = z + h / 2 * b2, k(s + h / 2) * (y + h / 2 * a2)
                    a4, b4 = z + h * b3, k(s + h) * (y + h * a3)
                    new = y + h / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
                    z += h / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
                    total += cmath.phase(new / y)
                    y = new
                    s += h
                out.append(total)
            phases.append(out)
        ties = [-(a + c - 2 * b) for a, b, c in zip(*phases)]
        steps = [abs(b - a) for a, b in zip(ties, ties[1:])]
        if q == 0:
            want = 2 * math.sqrt(1 + 2 * m) - 1 - math.sqrt(1 + 4 * m)
            assert abs(abs(ties[-1]) - want * (sizes[-1] - sizes[0])) < 1e-3
        elif grows:
            assert steps[-1] > 0.9 * steps[-2]  # equal steps for equal factors of the size
        else:
            # the sum of the bends from the start on, added up by itself
            bend = lambda t: 2 * math.sqrt(t * t + 2 * m) - t - math.sqrt(t * t + 4 * m)
            n = 20000
            for s, t in zip(sizes[1:], ties[1:]):
                want = sum(bend(sizes[0] + (i + 0.5) * (s - sizes[0]) / n) for i in range(n)) * (s - sizes[0]) / n
                assert abs(abs(t) - want) < 0.01, (s, t, want)
        print(f"q = {q:.2f}: the tie between two pairs reaches " + ", ".join(f"{t:.4f}" for t in ties[1:]) + (" and grows on" if grows else " and stops"))


def negative():
    """With a negative energy of empty space every growing or shrinking start ends in a state that dies out or blows up.
    Solve from a large size inwards, where the bounded solution is the stable one, and read it outwards."""
    top, low, n = 6.0, 1.0, 6000
    h = (low - top) / n
    y = [0.5, 0.1 + 0.3j, -0.4j, 0.6]
    y = y + [-top * x for x in y]
    def slope(s, y): return y[4:] + [s * s * x - z for x, z in zip(y[:4], energy((0.7, 1.3), s, y[:4]))]
    s, sizes = top, []
    for _ in range(n):
        sizes.append(math.sqrt(sum(abs(x) ** 2 for x in y[:4])))
        a = slope(s, y)
        b = slope(s + h / 2, [x + h / 2 * z for x, z in zip(y, a)])
        c = slope(s + h / 2, [x + h / 2 * z for x, z in zip(y, b)])
        d = slope(s + h, [x + h * z for x, z in zip(y, c)])
        y = [x + h / 6 * (e + 2 * f + 2 * g + i) for x, e, f, g, i in zip(y, a, b, c, d)]
        s += h
    ratio = sizes[0] / max(sizes)
    assert ratio < 1e-3
    print(f"negative energy of empty space: the size of the bounded state falls by a factor {1 / ratio:.0f} up to s = {top}")


def main():
    exact()
    tie()
    negative()
    print("all checks passed")


if __name__ == "__main__":
    main()
