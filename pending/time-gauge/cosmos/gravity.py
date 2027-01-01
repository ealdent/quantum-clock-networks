"""Two theorems about a universe with more of gravity than one size, checked by numbers.

The equation without time is  Psi'' + (K^2 p^2 + 2 K h) Psi = 0  in the size a.  The state splits exactly into a growing and a
shrinking part.  Claim: they follow  v' = -i (h/p) v  and  w' = +i (h/p) w  with an error of at most C/K.

Part A (with_waves):   p^2 = r + m a + e a^4,          h = a H + (P^2/a^2 + n^2 a^2 G^2)/2,  one wave cut off at N levels.
Part B (uneven_space): p^2 = r + m a + e a^4 + s/a^2,  h = a H,  s = b^2 + c^2.
Part C: Einstein's equations.  The Ricci tensor is computed from the metric with exact fractions.  The classical motion of a
space with three lengths is integrated from it and compared with the formulas of Part B.
Part D: sizes of the numbers for our universe.

Psi comes from its power series around each grid point, once more with half the step and once more with Runge-Kutta.
Floating point, apart from the exact part of C.  Standard library only.  Every claim has an assert.
"""
import cmath
import math
import random
from fractions import Fraction as F

R, M, E = 0.02, 0.35, 0.7          # light, matter, cosmological constant
END = 1.0
BODY = ((0.6, 1.1), (1.1, -0.8))   # the body with two levels


# ---- vectors and small matrices ----
def length(v):
    return math.sqrt(sum(abs(x) ** 2 for x in v))


def less(u, v):
    return [x - y for x, y in zip(u, v)]


def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c)) for c in cols] for r in a]


def star(a):
    return [[complex(x).conjugate() for x in c] for c in zip(*a)]


def kron(a, b):
    return [[x * y for x in r for y in s] for r in a for s in b]


def one(n):
    return [[1.0 * (i == j) for j in range(n)] for i in range(n)]


def norm(a):
    """Largest singular value: a a* is squared ten times, then one Rayleigh quotient."""
    m = mul(a, star(a))
    w = m
    for _ in range(10):
        top = max(abs(x) for r in w for x in r)
        w = [[x / top for x in r] for r in w]
        w = mul(w, w)
    v = max(zip(*w), key=lambda c: sum(abs(x) ** 2 for x in c))
    u = [sum(x * y for x, y in zip(r, v)) for r in m]
    return math.sqrt(sum((complex(x).conjugate() * y).real for x, y in zip(v, u)) / sum(abs(x) ** 2 for x in v))


def thin(a):
    return [[(j, x) for j, x in enumerate(r) if x != 0] for r in a]


def use(t, v):
    return [sum([x * v[j] for j, x in r]) for r in t]


# ---- one content: h = a H + PP/(2 a^2) + a^2 n^2 GG/2 ----
class Content:
    def __init__(self, body, N=1, n=0.0, first=1.0):
        """`body` is a matrix; the wave has N levels of the oscillator that fits the size `first`."""
        self.N, self.n, self.first, self.D = N, n, first, N * len(body)
        unit = one(len(body))
        self.H = thin(kron(body, one(N)))
        if N > 1:
            g, q = 1 / math.sqrt(2 * n * first ** 2), math.sqrt(n * first ** 2 / 2)
            G = [[g * (math.sqrt(j) * (i == j - 1) + math.sqrt(i) * (j == i - 1)) for j in range(N)] for i in range(N)]
            P = [[q * (-1j * math.sqrt(j) * (i == j - 1) + 1j * math.sqrt(i) * (j == i - 1)) for j in range(N)] for i in range(N)]
            com = [[x - y for x, y in zip(r, t)] for r, t in zip(mul(G, P), mul(P, G))]
            assert all(abs(com[i][j] - 1j * (i == j)) < 1e-12 for i in range(N - 1) for j in range(N - 1))   # [G, P] = i, except at the cut
            assert abs(com[N - 1][N - 1] + 1j * (N - 1)) < 1e-9
            clean = lambda a: [[x.real if abs(x) > 1e-12 else 0 for x in r] for r in ([complex(x) for x in r] for r in a)]
            self.PP, self.GG = (thin(kron(unit, clean(mul(x, x)))) for x in (P, G))
        else:
            self.PP = self.GG = None

    def h(self, a, v, wave_at=None, wave=True):
        out = [a * x for x in use(self.H, v)]
        if self.PP and wave:
            u = wave_at or a
            s, t = 1 / (2 * u * u), u * u * self.n ** 2 / 2
            out = [x + s * y + t * z for x, y, z in zip(out, use(self.PP, v), use(self.GG, v))]
        return out

    def quanta(self, v, a):
        """Mean number of quanta, as defined at the size a."""
        dot = lambda u: sum((x.conjugate() * y).real for x, y in zip(map(complex, v), u))
        return (dot(use(self.PP, v)) / (2 * a * a) + dot(use(self.GG, v)) * (a * self.n) ** 2 / 2) / (self.n * length(v) ** 2) - 0.5


def pace(a, s=0.0):
    return math.sqrt(R + M * a + E * a ** 4 + s / a ** 2)


# ---- the equation without time ----
def series_step(c, K, s, extra, a, d, psi, g, order=18):
    """Psi and its slope at a + d.  a^2 times the equation has polynomials in a as coefficients, so the power series is exact term by term.
    `extra` is a further term  extra/a^2  in the bracket (the order of the factors)."""
    poly = lambda terms, top: [sum(x * math.comb(n, j) * a ** (n - j) for n, x in terms if n >= j) * d ** j for j in range(top + 1)]
    S = poly(((0, K * K * s + extra), (2, K * K * R), (3, K * K * M), (6, K * K * E)), 6)
    A3, A4 = poly(((3, 2 * K),), 3), poly(((4, K * c.n ** 2),), 4)
    size, q0, q1 = range(c.D), a * a, 2 * a * d
    u = [list(psi), [d * x for x in g]]

    def along(w, j):
        k = min(j, len(w) - 1)
        rows = [u[j - i] for i in range(k + 1)]
        return [sum([x * y for x, y in zip(w, t)]) for t in zip(*rows)]
    for j in range(order):
        new = [x + y for x, y in zip(along(S, j), use(c.H, along(A3, j)))]
        if c.PP:
            new = [x + K * y + z for x, y, z in zip(new, use(c.PP, u[j]), use(c.GG, along(A4, j)))]
        k1, k2, k3, now, nxt = -d * d / (q0 * (j + 1) * (j + 2)), q1 * (j + 1) * j, j * (j - 1) * 1.0, u[j], u[j + 1]
        u.append([k1 * (new[i] + k3 * now[i]) - k2 * nxt[i] / (q0 * (j + 1) * (j + 2)) for i in size])
    return [sum(t) for t in zip(*reversed(u))], [sum(t) / d for t in zip(*([n * x for x in u[n]] for n in range(len(u) - 1, 0, -1)))]


def runge_step(c, K, s, extra, a, d, psi, g):
    def force(a, v):
        e = K * K * pace(a, s) ** 2 + extra / a ** 2
        return [-e * x - 2 * K * y for x, y in zip(v, c.h(a, v))]
    add = lambda u, t, w: [x + t * y for x, y in zip(u, w)]
    u1, f1 = g, force(a, psi)
    u2, f2 = add(g, d / 2, f1), force(a + d / 2, add(psi, d / 2, u1))
    u3, f3 = add(g, d / 2, f2), force(a + d / 2, add(psi, d / 2, u2))
    u4, f4 = add(g, d, f3), force(a + d, add(psi, d, u3))
    mix = lambda s, t: [x + d / 6 * (y1 + 2 * y2 + 2 * y3 + y4) for x, y1, y2, y3, y4 in zip(s, *t)]
    return mix(psi, (u1, u2, u3, u4)), mix(g, (f1, f2, f3, f4))


def join(K, p, s, x, y):
    e, r = cmath.exp(-1j * K * s), math.sqrt(p)
    return [(e * u + v / e) / r for u, v in zip(x, y)], [-1j * K * r * (e * u - v / e) for u, v in zip(x, y)]


def split(K, p, s, psi, g):
    """`growing` and `shrinking` of Onesize.lean."""
    e, r = cmath.exp(1j * K * s), math.sqrt(p)
    return [e * (r * u + 1j * v / (K * r)) / 2 for u, v in zip(psi, g)], [(r * u - 1j * v / (K * r)) / (2 * e) for u, v in zip(psi, g)]


def integral(f, a, b, m=2000):
    d = (b - a) / m
    return d / 3 * (f(a) + f(b) + sum((4 if i % 2 else 2) * f(a + i * d) for i in range(1, m)))


def grid(first, sizes):
    return [first + (END - first) * i / sizes for i in range(sizes + 1)]


def parts(c, K, first, sizes, x0, y0, s=0.0, extra=0.0, finer=1, step=series_step):
    """Both parts at all sizes."""
    at = grid(first, sizes)
    top = max(pace(a, s) for a in at)
    m = math.ceil(finer * K * top * (at[1] - at[0]) / 0.9)
    psi, g = join(K, pace(first, s), 0.0, x0, y0)
    out, phase = [(list(x0), list(y0))], 0.0
    for a, b in zip(at, at[1:]):
        d = (b - a) / m
        for j in range(m):
            psi, g = step(c, K, s, extra, a + j * d, d, psi, g)
        phase += integral(lambda u: pace(u, s), a, b, 60)
        out.append(split(K, pace(b, s), phase, psi, g))
    return out


def schroedinger(c, sign, first, sizes, x, m, **how):
    """v' = sign i (h/p) v with Runge-Kutta."""
    at, v, out = grid(first, sizes), list(x), [list(x)]

    def f(a, v):
        t = 1j * sign / pace(a)
        return [t * y for y in c.h(a, v, **how)]
    for a, b in zip(at, at[1:]):
        d = (b - a) / m
        for j in range(m):
            u = a + j * d
            k1 = f(u, v)
            k2 = f(u + d / 2, [y + d / 2 * k for y, k in zip(v, k1)])
            k3 = f(u + d / 2, [y + d / 2 * k for y, k in zip(v, k2)])
            k4 = f(u + d, [y + d * k for y, k in zip(v, k3)])
            v = [y + d / 6 * (p + 2 * q + 2 * r + t) for y, p, q, r, t in zip(v, k1, k2, k3, k4)]
        out.append(v)
    return out


def worst(run, up, down, weight):
    return tuple(max(length(less(r[i], v)) for r, v in zip(run, way)) / weight for i, way in enumerate((up, down)))


def bounded(x):
    """Error times K for several K: bounded and not falling away."""
    return max(x) < 1.35 * min(x)


def rate(a):
    """g = p'/(2p)."""
    return (M + 4 * E * a ** 3) / (4 * pace(a) ** 2)


def leading(c, first, sizes, x0, y0, m):
    """K times the error for large K, found by averaging over the quick phase 2 K sigma.  For the growing part
        e' = -i (h/p) e + i (g^2 + h^2/p^2)/(2p) v   and   - [ i e^(2iK sigma) (g - i h/p)/(2p) w ]  from the first size to a,
    for the shrinking part the same with -i for i.  Gives a function of K."""
    at, sides = grid(first, sizes), []

    def second(a, v):
        p = pace(a)
        return [(rate(a) ** 2 * x + y / p ** 2) / (2 * p) for x, y in zip(v, c.h(a, c.h(a, v)))]

    def source(sign, x):
        D, both, out = len(x), list(x) + [0j] * len(x), [(list(x), [0j] * len(x))]

        def f(a, z):
            v, e, t = z[:D], z[D:], 1j * sign
            return [t * y / pace(a) for y in c.h(a, v)] + [t * (y / pace(a) - q) for y, q in zip(c.h(a, e), second(a, v))]
        for a, b in zip(at, at[1:]):
            d = (b - a) / m
            for j in range(m):
                u = a + j * d
                k1 = f(u, both)
                k2 = f(u + d / 2, [y + d / 2 * k for y, k in zip(both, k1)])
                k3 = f(u + d / 2, [y + d / 2 * k for y, k in zip(both, k2)])
                k4 = f(u + d, [y + d * k for y, k in zip(both, k3)])
                both = [y + d / 6 * (p + 2 * q + 2 * r + s) for y, p, q, r, s in zip(both, k1, k2, k3, k4)]
            out.append((both[:D], both[D:]))
        return out
    up, down = source(-1, x0), source(1, y0)
    phases = [0.0]
    for a, b in zip(at, at[1:]):
        phases.append(phases[-1] + integral(pace, a, b, 60))

    def edge(a, v, sign):
        p = pace(a)
        return [(rate(a) * x + 1j * sign * y / p) / (2 * p) for x, y in zip(v, c.h(a, v))]
    # the value of the edge term at the first size is carried along by Schroedinger's equation
    carried_up = [v for v in schroedinger(c, -1, first, sizes, [1j * x for x in edge(first, y0, -1)], m)]
    carried_down = [v for v in schroedinger(c, 1, first, sizes, [-1j * x for x in edge(first, x0, 1)], m)]

    def at_K(K):
        out = []
        for a, s, (v, e), (w, f), cu, cd in zip(at, phases, up, down, carried_up, carried_down):
            t = cmath.exp(2j * K * s)
            out.append(([x - 1j * t * y + z for x, y, z in zip(e, edge(a, w, -1), cu)], [x + 1j / t * y + z for x, y, z in zip(f, edge(a, v, 1), cd)]))
        return out
    return at_K


# ---- Part A: weak waves ----
FIRST, WAVE, LEVELS, SIZES = 0.4, 2.0, 12, 12


def with_waves():
    print("PART A  one wave of gravity, n = %.1f, from a = %.1f to 1, %d levels, body with 2 levels" % (WAVE, FIRST, LEVELS))
    c = Content(BODY, LEVELS, WAVE, FIRST)
    pick = lambda table: [table.get((i, j), 0j) for i in range(2) for j in range(LEVELS)]
    x0 = pick({(0, 0): 0.5, (0, 1): 0.2j, (0, 2): -0.3, (1, 0): 0.3 - 0.2j, (1, 3): 0.3})
    y0 = pick({(0, 0): -0.3j, (0, 1): 0.4, (1, 0): 0.3, (1, 2): 0.4 - 0.2j, (1, 3): 0.1j})
    weight = math.sqrt(length(x0) ** 2 + length(y0) ** 2)
    print("strongly mixed start: |growing| = %.3f, |shrinking| = %.3f, wave in its levels 0 to 3" % (length(x0), length(y0)))
    ways = {}
    for name, how in (("right", {}), ("kept", {"wave_at": FIRST}), ("no wave", {"wave": False})):
        ways[name] = [schroedinger(c, sign, FIRST, SIZES, x, 80, **how) for sign, x in ((-1, x0), (1, y0))]
    fine = schroedinger(c, -1, FIRST, SIZES, x0, 160)
    off = max(length(less(u, v)) for u, v in zip(fine, ways["right"][0]))
    print("Schroedinger with half the step: %.0e" % off)
    assert off < 1e-6
    print("largest error (growing, shrinking)")
    limit = leading(c, FIRST, SIZES, x0, y0, 80)
    print("    K     error x K         limit for large K   rest x K^2       error               wave energy kept     time of the body only   |gr|^2-|sh|^2 kept to   other order of factors, error x K")
    rows = []
    for K in (100, 200, 400, 800, 1600, 3200):
        run = parts(c, K, FIRST, SIZES, x0, y0)
        lead = limit(K)
        top = [max(length(v[i]) for v in lead) / weight for i in (0, 1)]
        rest = [max(length([x - y - z / K for x, y, z in zip(u[i], ways["right"][i][j], v[i])]) for j, (u, v) in enumerate(zip(run, lead))) / weight * K * K for i in (0, 1)]
        good, kept, none = (worst(run, *ways[w], weight) for w in ("right", "kept", "no wave"))
        gap = [length(u) ** 2 - length(v) ** 2 for u, v in run]
        keep = max(abs(g - gap[0]) for g in gap)
        order = worst(parts(c, K, FIRST, SIZES, x0, y0, extra=0.25), *ways["right"], weight) if K < 800 else None
        print("  %4d   %6.2f %6.2f     %6.2f %6.2f     %6.0f %6.0f    %.5f %.5f     %.3f %.3f          %.3f %.3f             %.0e                   %s" % (
            K, K * good[0], K * good[1], *top, *rest, *good, *kept, *none, keep, "%.2f %.2f" % (K * order[0], K * order[1]) if order else "-"))
        assert keep < 1e-9 and min(kept + none) > 0.1
        rows.append((good, kept, none, top, rest))
    for side in (0, 1):
        scaled = [K * r[0][side] for K, r in zip((100, 200, 400, 800, 1600, 3200), rows)]
        # bounded: error x K stays below the limit for large K, which comes from a formula and not from Psi, and reaches it
        assert all(x < 1.05 * r[3][side] for x, r in zip(scaled, rows)) and abs(scaled[5] / rows[5][3][side] - 1) < 0.03
        assert rows[5][4][side] < 1.25 * rows[4][4][side]
        for j in (1, 2):
            assert rows[5][j][side] > 0.7 * rows[1][j][side] and rows[5][j][side] > 20 * rows[5][0][side]
    a = parts(c, 100, FIRST, SIZES, x0, y0)[-1]
    b = parts(c, 100, FIRST, SIZES, x0, y0, finer=2)[-1]
    r = parts(c, 100, FIRST, SIZES, x0, y0, finer=12, step=runge_step)[-1]
    half, other = (max(length(less(u, v)) for u, v in zip(a, t)) for t in (b, r))
    print("K = 100: half the step changes the parts by %.0e, Runge-Kutta instead by %.0e" % (half, other))
    assert half < 1e-9 and other < 1e-3


def classical_quanta(n, first, m=4000):
    """Number of quanta made out of the lowest state, from the classical wave (a^2 u')' + n^2 a^2 u = 0.  No cut-off."""
    u, w, d = 1 / math.sqrt(2 * n * first ** 2), -1j * math.sqrt(n * first ** 2 / 2), (END - first) / m
    f = lambda a, u, w: (w / (a * a * pace(a)), -n * n * a * a * u / pace(a))
    for i in range(m):
        a = first + i * d
        k1 = f(a, u, w)
        k2 = f(a + d / 2, u + d / 2 * k1[0], w + d / 2 * k1[1])
        k3 = f(a + d / 2, u + d / 2 * k2[0], w + d / 2 * k2[1])
        k4 = f(a + d, u + d * k3[0], w + d * k3[1])
        u += d / 6 * (k1[0] + 2 * k2[0] + 2 * k3[0] + k4[0])
        w += d / 6 * (k1[1] + 2 * k2[1] + 2 * k3[1] + k4[1])
    return (abs(w) ** 2 / END ** 2 + (n * END * abs(u)) ** 2) / (2 * n) - 0.5


def quanta():
    exact = classical_quanta(WAVE, FIRST)
    print("\nquanta made out of the lowest state between a = %.1f and 1 (defined at a = 1); classical wave without cut-off: %.5f" % (FIRST, exact))
    print("   N     Schroedinger    growing part, error to Schroedinger x K:  K = 100      200      400")
    told = {}
    for N in (8, 12, 16, 20, 24, 32):
        c = Content(BODY, N, WAVE, FIRST)
        low = lambda u, v: [x if j == 0 else 0j for x in (u, v) for j in range(N)]
        x0, y0 = low(0.6, 0.4j), low(0.5j, -0.4)      # both parts are present, the wave is in its lowest state
        told[N] = c.quanta(schroedinger(c, -1, FIRST, 4, x0, 60 + 10 * N)[-1], END)
        line, scaled = [], []
        if N in (12, 20):
            for K in (100, 200, 400):
                got = c.quanta(parts(c, K, FIRST, 2, x0, y0)[-1][0], END)
                line.append("%.5f (%.2f)" % (got, K * (got - told[N])))
                scaled.append(K * (got - told[N]))
            assert bounded(scaled) and got > 0.2
        print("  %2d     %.5f         %s" % (N, told[N], "  ".join(line)))
    far = [abs(told[N] - exact) for N in sorted(told)]
    assert all(y < x / 1.8 for x, y in zip(far, far[1:])) and far[-1] < 5e-4 and exact > 0.2


def every_start():
    """Norm of the whole error matrix (every start of weight 1) for a wave alone, for several cut-offs."""
    print("\nerror x K at a = 1 for EVERY start (norm of the error matrix), one wave alone")
    print("   N     K = 400    K = 1600   limit for large K   largest norm of h   K_0 of Anycontent.lean")
    rows, columns_of = [], lambda m: [list(r) for r in zip(*m)]
    for N in (4, 6, 8, 12, 16):
        c, zero = Content(((0.0,),), N, WAVE, FIRST), [0j] * N
        m = 100 + 40 * N
        starts = [(e[:N], e[N:]) for e in one(2 * N)]
        size = {}
        if N <= 8:
            ends = [(schroedinger(c, -1, FIRST, 1, x, m)[-1], schroedinger(c, 1, FIRST, 1, y, m)[-1]) for x, y in starts]
            for K in (400, 1600) if N <= 6 else (400,):
                out = []
                for (x, y), (v, w) in zip(starts, ends):
                    u = parts(c, K, FIRST, 1, x, y)[-1]
                    out.append(less(u[0], v) + less(u[1], w))
                size[K] = K * norm(columns_of(out))
        top = norm(columns_of([sum(leading(c, FIRST, 1, x, y, m)(1600)[-1], []) for x, y in starts]))
        at = lambda a: norm(columns_of([c.h(a, e) for e in one(N)]))
        slope = lambda a: norm(columns_of([[(y - x) / 2e-4 for x, y in zip(c.h(a - 1e-4, e), c.h(a + 1e-4, e))] for e in one(N)]))
        big, big1 = (max(f(a) for a in grid(FIRST, 6)) for f in (at, slope))
        least = (4 * big + 4 * big1 * (END - FIRST) + 1) / pace(FIRST) ** 2
        rows.append((top, size))
        print("  %2d     %7s    %7s    %7.0f             %6.1f              %5.0f" % (N, *("%.0f" % size[K] if K in size else "-" for K in (400, 1600)), top, big, least))
    tops = [r[0] for r in rows]
    assert all(y > 1.3 * x for x, y in zip(tops, tops[1:]))                                     # C grows with the cut-off
    assert all(abs(r[1][1600] / r[0] - 1) < abs(r[1][400] / r[0] - 1) + 0.02 for r in rows[:2])   # the computed error goes to the limit
    assert abs(rows[0][1][1600] / rows[0][0] - 1) < 0.1
    print("   growth of the limit from N = 8 to 16: factor %.1f.  C has no bound that holds for all N." % (tops[4] / tops[2]))


# ---- Part B: space stretched unevenly ----
def turned(t, v):
    """exp(-i BODY t) v."""
    (a, b), (_, d) = BODY
    mid, z = (a + d) / 2, (a - d) / 2
    n = math.hypot(z, b)
    c, s, e = math.cos(n * t), math.sin(n * t) / n, cmath.exp(-1j * mid * t)
    return [e * ((c - 1j * s * z) * v[0] - 1j * s * b * v[1]), e * (-1j * s * b * v[0] + (c + 1j * s * z) * v[1])]


def age(a, first, s):
    return integral(lambda u: u / pace(u, s), first, a, 400) if a > first else 0.0


def uneven():
    first, sizes, b, c = 0.2, 20, 0.24, -0.1
    s, body = b * b + c * c, Content(BODY)
    x0, y0 = [0.6, 0.3 - 0.4j], [-0.2 + 0.3j, 0.5]
    weight, at = math.sqrt(length(x0) ** 2 + length(y0) ** 2), grid(first, sizes)
    print("\nPART B  space stretched unevenly: b = %.2f, c = %.2f, s = %.4f, from a = %.1f to 1.  Age of a body: %.4f with s, %.4f without s" % (
        b, c, s, first, age(1, first, s), age(1, first, 0)))
    print("largest error (growing, shrinking)")
    print("    K     error x K         error               age of an even space   no ageing")
    rows = []
    for K in (100, 200, 400, 800):
        run = parts(body, K, first, sizes, x0, y0, s)
        line = []
        for clock in (lambda a: age(a, first, s), lambda a: age(a, first, 0), lambda a: 0.0):
            line.append(worst(run, [turned(clock(a), x0) for a in at], [turned(-clock(a), y0) for a in at], weight))
        good, even, none = line
        print("  %4d   %6.3f %6.3f     %.5f %.5f     %.3f %.3f            %.3f %.3f" % (K, K * good[0], K * good[1], *good, *even, *none))
        rows.append(line)
    for side in (0, 1):
        assert bounded([K * r[0][side] for K, r in zip((100, 200, 400, 800), rows)])
        for j in (1, 2):
            assert rows[3][j][side] > 0.7 * rows[1][j][side] and rows[3][j][side] > 20 * rows[3][0][side]


def three_sizes():
    """Finite differences of order 8 for a sum of three waves in x and y."""
    K, body = 40, Content(BODY)
    waves = ((0.24, -0.1, 1.0), (-0.15, 0.2, 0.7j), (0.05, 0.3, -0.5 + 0.4j))
    here, x, y, d = 0.6, 0.31, -0.47, 0.0025
    w = (-205 / 72, 8 / 5, -1 / 5, 8 / 315, -1 / 560)
    steps = range(-4, 5)
    near = []
    for i, (b, c, z) in enumerate(waves):
        s = b * b + c * c
        psi, g = join(K, pace(here, s), 0.3 * i, [0.6, 0.2j + 0.1 * i], [0.3, -0.4])
        near.append({j: [z * v for v in (series_step(body, K, s, 0, here, j * d, psi, g)[0] if j else psi)] for j in steps})

    def whole(j, x, y):
        out = [0j, 0j]
        for (b, c, _), n in zip(waves, near):
            t = cmath.exp(1j * K * (b * x + c * y))
            out = [u + t * v for u, v in zip(out, n[j])]
        return out
    second = lambda f: [sum(w[abs(j)] * v for j, v in zip(steps, t)) / d ** 2 for t in zip(*(f(j) for j in steps))]
    aa, xx, yy = second(lambda j: whole(j, x, y)), second(lambda j: whole(0, x + j * d, y)), second(lambda j: whole(0, x, y + j * d))
    psi = whole(0, x, y)
    flat = [K * K * pace(here) ** 2 * u + 2 * K * v for u, v in zip(psi, body.h(here, psi))]
    size = length(aa)
    right = length([p + q - (u + v) / here ** 2 for p, q, u, v in zip(aa, flat, xx, yy)]) / size
    dropped = length([p + q for p, q in zip(aa, flat)]) / size
    sign = length([p + q + (u + v) / here ** 2 for p, q, u, v in zip(aa, flat, xx, yy)]) / size
    print("\nequation with three sizes, three waves, K = %d: what is left over / |Psi_aa| = %.0e  (without the x and y terms: %.2f, with the other sign: %.2f)" % (K, right, dropped, sign))
    assert right < 1e-7 and dropped > 0.05 and sign > 0.1


def drift():
    """A packet of waves in x: its middle follows  dx/da = b / (a^2 p)."""
    K, first, c, mid, wide, body = 400, 0.3, 0.1, 0.24, 0.03, Content(BODY)
    bs = [mid + 0.01 * i for i in range(-9, 10)]
    near = []
    for b in bs:
        size = math.exp(-((b - mid) / (2 * wide)) ** 2)
        x, _ = parts(body, K, first, 1, [0.8 * size, 0.6j * size], [0, 0], b * b + c * c)[-1]
        phase = integral(lambda u: pace(u, b * b + c * c), first, END, 400)
        near.append([cmath.exp(-1j * K * phase) * v for v in x])
    told = integral(lambda u: mid / (u * u * pace(u, mid ** 2 + c * c)), first, END)
    period = 2 * math.pi / (K * 0.01)
    top = total = 0.0
    for i in range(400):
        x = told - period / 2 + period * i / 400
        psi = [sum(cmath.exp(1j * K * b * x) * v[j] for b, v in zip(bs, near)) for j in (0, 1)]
        top, total = top + x * length(psi) ** 2, total + length(psi) ** 2
    print("packet of %d waves, K = %d: middle in x at a = 1 is %.4f, relativity (integral of b/(a^2 p)) says %.4f, width of the packet about %.3f" % (
        len(bs), K, top / total, told, 1 / (2 * K * wide)))
    assert abs(top / total - told) < 0.02 * told


# ---- Part C: Einstein's equations ----
def ricci(g, d1, d2):
    """Ricci tensor of a diagonal metric in four dimensions from its first and second slopes at one point.  Textbook definition, exact.
    g[i] is the component, d1[k][i] its slope along k, d2[k][l][i] its second slope."""
    N = range(4)
    low = lambda i, j, k: (d1[j][i] * (i == k) + d1[k][i] * (i == j) - d1[i][j] * (j == k)) / F(2)
    slope = lambda m, i, j, k: (d2[m][j][i] * (i == k) + d2[m][k][i] * (i == j) - d2[m][i][j] * (j == k)) / F(2)
    G = [[[low(i, j, k) / g[i] for k in N] for j in N] for i in N]
    dG = [[[[(slope(m, i, j, k) - d1[m][i] * G[i][j][k]) / g[i] for k in N] for j in N] for i in N] for m in N]
    return [[sum(dG[i][i][j][k] - dG[k][i][j][i] + sum(G[i][i][l] * G[l][j][k] - G[i][k][l] * G[l][j][i] for l in N) for i in N) for k in N] for j in N]


def exact_geometry():
    dice = random.Random(7)
    pick = lambda: F(dice.randint(-9, 9), dice.randint(1, 7))
    size = lambda: F(dice.randint(1, 9), dice.randint(1, 7))
    zero = lambda: [[F(0)] * 4 for _ in range(4)]
    for _ in range(5):
        # three lengths X_i(t) in cosmic time
        X, V, W = [size() for _ in range(3)], [pick() for _ in range(3)], [pick() for _ in range(3)]
        d1, d2 = zero(), [zero() for _ in range(4)]
        d1[0] = [F(0)] + [2 * x * v for x, v in zip(X, V)]
        d2[0][0] = [F(0)] + [2 * (v * v + x * w) for x, v, w in zip(X, V, W)]
        r = ricci([F(-1)] + [x * x for x in X], d1, d2)
        H = [v / x for x, v in zip(X, V)]
        assert r[0][0] == -sum(w / x for x, w in zip(X, W))
        for i in range(3):
            assert r[i + 1][i + 1] / X[i] ** 2 == W[i] / X[i] + H[i] * (sum(H) - H[i])
        trace = -r[0][0] + sum(r[i + 1][i + 1] / X[i] ** 2 for i in range(3))
        assert r[0][0] + trace / 2 == H[0] * H[1] + H[1] * H[2] + H[2] * H[0]
        # a wave: a(t)^2 (-dt^2 + e^q dx^2 + e^-q dy^2 + dz^2) in conformal time, q = q(t, z)
        a, a1, a2, e, qt, qz, qtt, qzz, qtz = size(), pick(), pick(), size(), pick(), pick(), pick(), pick(), pick()
        A, At, Att = a * a, 2 * a * a1, 2 * (a1 * a1 + a * a2)
        g, d1, d2 = [-A, A * e, A / e, A], zero(), [zero() for _ in range(4)]
        d1[0] = [-At, e * (At + A * qt), (At - A * qt) / e, At]
        d1[3] = [F(0), A * e * qz, -A * qz / e, F(0)]
        d2[0][0] = [-Att, e * (Att + 2 * At * qt + A * (qtt + qt * qt)), (Att - 2 * At * qt + A * (qt * qt - qtt)) / e, Att]
        d2[3][3] = [F(0), A * e * (qzz + qz * qz), A * (qz * qz - qzz) / e, F(0)]
        d2[0][3] = d2[3][0] = [F(0), e * (At * qz + A * (qtz + qt * qz)), (A * (qt * qz - qtz) - At * qz) / e, F(0)]
        r = ricci(g, d1, d2)
        trace = sum(r[i][i] / g[i] for i in range(4))
        assert r[0][0] + A * trace / 2 == 3 * (a1 / a) ** 2 - (qt ** 2 + qz ** 2) / 4          # energy
        assert r[1][1] / g[1] - r[2][2] / g[2] == (qtt + 2 * a1 / a * qt - qzz) / A              # the wave equation
        assert r[0][3] == -qt * qz / 2                                                          # momentum
    print("\nPART C  exact at 5 random points: Ricci tensor of a space with three lengths, and of the plane wave a^2(-dt^2 + e^q dx^2 + e^-q dy^2 + dz^2):")
    print("   G_00 = 3 (a'/a)^2 - (q_t^2 + q_z^2)/4,   wave equation q_tt + 2 (a'/a) q_t - q_zz = 0,   R_0z = - q_t q_z / 2")


def sphere(m=12):
    """Directions n^2 = (n1^2, n2^2, n3^2) spread evenly over the sphere (one eighth is enough)."""
    out = []
    for i in range(m):
        z = (i + 0.5) / m
        for j in range(m):
            f = (j + 0.5) / m * math.pi / 2
            out.append(((1 - z * z) * math.cos(f) ** 2, (1 - z * z) * math.sin(f) ** 2, z * z))
    return out


def lengths(free, steps, time=0.9, every=3):
    """Lengths X_i of a space with light, matter and cosmological constant from Einstein's equations in cosmic time.
    Unit: 8 pi G rho = 3 (r/a^4 + m/a^3), Lambda = 3 e.  free: the light flies freely.  Otherwise its pressure is the same on all sides."""
    X = [0.2 * math.exp(u) for u in (0.3, -0.1, -0.2)]
    start, V0, rays = list(X), X[0] * X[1] * X[2], sphere() if free else None

    def light(X):
        vol = X[0] * X[1] * X[2]
        if not free:
            rho = R * vol ** (-4 / 3)
            return rho, [rho / 3] * 3
        q = [(s / x) ** 2 for s, x in zip(start, X)]
        rho, P = 0.0, [0.0] * 3
        for n in rays:
            k = [u * v for u, v in zip(n, q)]
            w = math.sqrt(sum(k))
            rho += w
            P = [p + u / w for p, u in zip(P, k)]
        f = R * V0 ** (-4 / 3) * V0 / vol / len(rays)
        return f * rho, [f * p for p in P]

    def force(X, H):
        """H_i' from  R_ii/g_ii = X_i''/X_i + H_i (H_j + H_k) = 8 pi G (P_i - T/2) + Lambda."""
        dust = M / (X[0] * X[1] * X[2])
        rho, P = light(X)
        T = -dust - rho + sum(P)
        return [3 * (p - T / 2) + 3 * E - h * sum(H) for p, h in zip(P, H)]
    rho = light(X)[0] + M / V0
    H = [5.5, 1.0]
    H.append((3 * (rho + E) - H[0] * H[1]) / (H[0] + H[1]))      # the constraint G_00 = 8 pi G rho + Lambda
    d, out = time / steps, [(0.0, list(X), list(H), rho)]
    add = lambda u, t, w: [x + t * y for x, y in zip(u, w)]
    slope = lambda X, H: ([x * h for x, h in zip(X, H)], force(X, H))
    for i in range(steps):
        k1 = slope(X, H)
        k2 = slope(add(X, d / 2, k1[0]), add(H, d / 2, k1[1]))
        k3 = slope(add(X, d / 2, k2[0]), add(H, d / 2, k2[1]))
        k4 = slope(add(X, d, k3[0]), add(H, d, k3[1]))
        X = [x + d / 6 * (p + 2 * q + 2 * r + s) for x, p, q, r, s in zip(X, k1[0], k2[0], k3[0], k4[0])]
        H = [x + d / 6 * (p + 2 * q + 2 * r + s) for x, p, q, r, s in zip(H, k1[1], k2[1], k3[1], k4[1])]
        if (i + 1) % (steps // every) == 0:
            out.append(((i + 1) * d, list(X), list(H), light(X)[0] + M / (X[0] * X[1] * X[2])))
    return out


def einstein():
    def read(X, H):
        a, rate = (X[0] * X[1] * X[2]) ** (1 / 3), sum(H) / 3
        beta, db = [math.log(x / a) for x in X], [h - rate for h in H]
        place = lambda q: ((q[0] + q[1]) / 2, (q[0] - q[1]) / (2 * math.sqrt(3)))
        return a, rate, place(beta), [a ** 3 * u for u in place(db)], db
    print("\nspace with three lengths from Einstein's equations; x = (B1+B2)/2 = -B3/2, y = (B1-B2)/(2 sqrt 3), b = a^3 dx/dt, c = a^3 dy/dt")
    print("   time     a        b         c        (rate)^2    r/a^4+m/a^3+e+s/a^6   the same with x = B1, y = B2    age from the formula   x - x0, integral of b/(a^3 rate a)")
    run = lengths(False, 30000)
    a0, _, place0, (b, c), _ = read(run[0][1], run[0][2])
    s = b * b + c * c
    for t, X, H, rho in run:
        a, rate, place, (bb, cc), db = read(X, H)
        base = R / a ** 4 + M / a ** 3 + E
        told, wrong = base + s / a ** 6, base + db[0] ** 2 + db[1] ** 2
        old = age(a, a0, s) if t else 0.0
        far = integral(lambda u: b / (u * u * pace(u, s)), a0, a) if t else 0.0
        print("  %.3f   %.4f   %.5f  %.5f   %10.5f   %10.5f            %10.5f                     %.5f                %.5f  %.5f" % (t, a, bb, cc, rate ** 2, told, wrong, old, place[0] - place0[0], far))
        assert abs(rate ** 2 / told - 1) < 1e-6 and abs(bb / b - 1) < 1e-6 and abs(cc / c - 1) < 1e-6
        assert abs(old - t) < 1e-5 and abs(place[0] - place0[0] - far) < 1e-5
        assert abs(H[0] * H[1] + H[1] * H[2] + H[2] * H[0] - 3 * (rho + E)) < 1e-5 * rate ** 2
        assert abs(sum(u * u for u in db) / 6 * a ** 6 / s - 1) < 1e-6 and (t > 0 or wrong / told > 1.3)
    free = lengths(True, 1500)
    _, _, _, (b1, _), _ = read(free[-1][1], free[-1][2])
    print("   light that flies freely instead (pressure not the same on all sides): b goes from %.5f to %.5f, so b is not conserved" % (b, b1))
    assert abs(b1 / b - 1) > 0.02


# ---- Part D: our universe ----
def ours():
    c, G, hbar = 299792458.0, 6.67430e-11, 1.054571817e-34
    H0 = 67.4e3 / 3.0856775814913673e22
    V = 4 * math.pi / 3 * (c / H0) ** 3
    K = 3 * V * c * c * H0 / (4 * math.pi * G * hbar)
    planck = math.sqrt(hbar * c ** 5 / G)
    r, m = 9.2e-5, 0.315
    e = 1 - r - m

    def light(first, m_=20000):
        d = -math.log(first) / m_
        f = lambda i: (lambda a: a / (2 * (r + m * a + e * a ** 4) ** 1.5))(first * math.exp(i * d))
        return d / 3 * (f(0) + f(m_) + sum((4 if i % 2 else 2) * f(i) for i in range(1, m_)))
    J = light(1e-9)
    print("\nPART D  Hubble volume: K = (Planck energy / hbar H0)^2 = %.2e.  For energies that go like light: error = J (spread / Planck energy)^2, J = %.0f from a = 1e-9, %.0f from 1/1100" % (K, J, light(1 / 1100)))
    assert abs(K / (planck / (hbar * H0)) ** 2 - 1) < 1e-9
    w = 2 * math.pi * 100
    q = hbar * w
    print("one quantum of 100 Hz: %.2e J = %.1e Planck energies, n = %.1e" % (q, q / planck, w / H0))
    for name, k in (("coherent, spread 1 quantum", 1), ("thermal, spread sqrt 2", math.sqrt(2)), ("squeezed, spread 2", 2)):
        print("   %-28s spread/Planck = %.1e, error about %.0e" % (name, k * q / planck, J * (k * q / planck) ** 2))
    assert J * (2 * q / planck) ** 2 < 1e-60
    whole = 1e-9 * K / 2 * hbar * H0
    print("all waves, Omega = 1e-9: mean energy %.1e J = %.1e Planck energies" % (whole, whole / planck))
    print("   frequency   spread/Planck if coherent, sqrt(E hbar w)   if random (Gaussian), E/sqrt(number of modes)   number of modes in the volume up to w")
    rows = []
    for f in (1e-17, 1e-8, 100.0):
        n = 2 * math.pi * f / H0
        modes = 2 * 4 * math.pi / 3 * n ** 3 * (4 * math.pi / 3) / (2 * math.pi) ** 3
        rows.append((math.sqrt(whole * hbar * n * H0) / planck, whole / math.sqrt(max(modes, 1)) / planck))
        print("   %.0e Hz   %.1e                                  %.1e                                        %.1e" % (f, *rows[-1], modes))
    assert rows[0][0] < 1 < rows[1][0] and all(x[1] > 1e10 for x in rows)


if __name__ == "__main__":
    with_waves()
    quanta()
    every_start()
    uneven()
    three_sizes()
    drift()
    exact_geometry()
    einstein()
    ours()
    print("\nall checks passed")
