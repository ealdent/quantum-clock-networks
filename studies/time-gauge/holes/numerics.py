"""Floating-point checks, independent of the Lean files, with a model of a black hole.

The energies are those of a random matrix (1500 levels), stretched so that their density is the one of the smooth formula, sinh(2 sqrt(a E)).

1. The smooth formula for what two moments have in common agrees with the sum over the levels at early times.
2. At late times the smooth formula goes to zero, and the sum over the levels does not: on average it stays at Z(2b) / Z(b)^2.
3. The own time of the pair is the outside time times the temperature.
4. The speed of the own time is the spread of the logarithms of the weights, and equal weights have none.
"""
import cmath
import math
import random

random.seed(2)
a, n, TOP = 2.0, 1500, 5.0


def eigenvalues(d, e):
    """Eigenvalues of a symmetric matrix with the diagonal d and the entries e next to it (QL steps)."""
    d, e, m = d[:], e[:] + [0.0], len(d)
    for l in range(m):
        while True:
            k = l
            while k < m - 1 and abs(e[k]) > 1e-14 * (abs(d[k]) + abs(d[k + 1])):
                k += 1
            if k == l:
                break
            g = (d[l + 1] - d[l]) / (2 * e[l])
            r = math.hypot(g, 1)
            g = d[k] - d[l] + e[l] / (g + math.copysign(r, g))
            s = c = 1.0
            p = 0.0
            for i in range(k - 1, l - 1, -1):
                f, h = s * e[i], c * e[i]
                r = math.hypot(f, g)
                e[i + 1] = r
                if r == 0:
                    d[i + 1] -= p
                    e[k] = 0
                    break
                s, c = f / r, g / r
                g = d[i + 1] - p
                r = (d[i] - g) * s + 2 * c * h
                p = s * r
                d[i + 1] = g + p
                g = c * r - h
            else:
                d[l] -= p
                e[l] = g
                e[k] = 0.0
    return sorted(d)


def black_hole(n):
    """Levels of a random Hermitian matrix (Dumitriu and Edelman), stretched to the density sinh(2 sqrt(a E)) below a largest energy."""
    d = [random.gauss(0, 1) for _ in range(n)]
    e = [math.sqrt(random.gammavariate(n - 1 - i, 1)) for i in range(n - 1)]
    x = [v / (2 * math.sqrt(n)) for v in eigenvalues(d, e)]
    share = [0.5 + (max(-1, min(1, v)) * math.sqrt(max(0, 1 - v * v)) + math.asin(max(-1, min(1, v)))) / math.pi for v in x]

    def below(E):
        s = 2 * math.sqrt(a * E)
        return (s * math.cosh(s) - math.sinh(s)) / (2 * a)

    out = []
    for u in share:
        lo, hi = 0.0, TOP
        for _ in range(60):
            mid = (lo + hi) / 2
            lo, hi = (mid, hi) if below(mid) < u * below(TOP) else (lo, mid)
        out.append(lo)
    return out


def Z(E, z):
    return sum(cmath.exp(-z * x) for x in E)


def smooth(t, b):
    q = b * b + t * t
    return (b * b / q) ** 0.75 * math.exp(-a / b * t * t / q)


if __name__ == "__main__":
    E = black_hole(n)
    # a cut at the top energy matters little if the temperature is low enough
    B = 2.0
    Z1 = Z(E, B).real
    for t in (0.3, 0.6, 1.0, 1.5):
        got = abs(Z(E, B + 1j * t)) / Z1
        assert abs(got - smooth(t, B)) < 0.04, (t, got, smooth(t, B))
    print("1: the smooth formula holds at early times")
    G = Z(E, 2 * B).real / Z1 ** 2
    late = [abs(Z(E, B + 1j * t)) ** 2 / Z1 ** 2 for t in (3000 + 7.3 * k for k in range(400))]
    mean = sum(late) / len(late)
    assert 0.8 < mean / G < 1.2 and smooth(3000, B) ** 2 < 1e-6
    print(f"2: late average {mean:.5f}, Z(2b)/Z(b)^2 = {G:.5f}, smooth formula {smooth(3000, B) ** 2:.1e}")
    p = [math.exp(-B * x) / Z1 for x in E]
    t = 0.9
    own = [cmath.exp(1j * t * math.log(q)) for q in p]
    out = [cmath.exp(-1j * B * t * x) for x in E]
    turn = own[0] / out[0]
    assert all(abs(u - turn * v) < 1e-9 for u, v in zip(own, out))
    print("3: own time = outside time times temperature")
    m = sum(q * math.log(q) for q in p)
    spread = sum(q * (math.log(q) - m) ** 2 for q in p)
    for t in (0.05, 0.1, 0.2):
        got = abs(sum(q * cmath.exp(1j * t * math.log(q)) for q in p))
        assert 1 - t * t / 2 * spread <= got <= 1 - t * t / 2 * spread + spread ** 2 * t ** 4 + 0.05 * t ** 2
    flat = [1 / n] * n
    assert abs(abs(sum(q * cmath.exp(3j * math.log(q)) for q in flat)) - 1) < 1e-12
    print(f"4: speed of the own time {math.sqrt(spread):.3f}, at most {sum(map(math.sqrt, p)) ** 2:.0f} moments can be told apart")
