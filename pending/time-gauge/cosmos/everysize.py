"""Every state of a universe with one size a: do both of its parts follow Schroedinger's equation, and with which time?

The equation without time is  Psi'' + (K^2 p^2 + 2 K h) Psi = 0  with  p^2 = R + M a + C a^2 + D a^4,  the right side of
Friedmann's equation.  The content has four states: a body at rest with two levels and a light mode.  Its energy for conformal
time is  h = a H + L.  The state is split into a growing and a shrinking part.

First table (H and L do not commute).  The start is a strong mixture of both parts.  The script compares each part with the
solution of  v' = -i (h/p) v  (growing) and  v' = +i (h/p) v  (shrinking) at 40 sizes and prints the largest error times K.
"every start" is the largest error for any start of weight 1: the norm of the whole error matrix, not a sample of starts.
"leading" is the same norm for the leading term, found by averaging over the quick phase 2 K s (s' = p):
    growing - v = (1/K) { U int U* i (g^2 + h^2/p^2) / (2p) U x0  -  [ i e^(2iKs) (g - i h/p) / (2p) y ] from the first size to a },
with g = p'/(2p).  "rest" is the norm of error minus leading term, times K^2.  "kept" is the largest change of
|growing|^2 - |shrinking|^2 for any start.  "half step" is the change of the parts if the step is halved.
Second table (H and L commute): the error with cosmic time for the body, without ageing, and with conformal time for the body,
also with the best possible constant rate; "inf" is the limit of large K, from Schroedinger's equation alone.  Third table: ticks of light for each tick of the body, from the computed state.
Last part: formulas only, the numbers for our universe, and the bound that is proven in Everysize.lean.

Psi is computed from its power series around each grid point, and once more with Runge-Kutta for K = 100.
Floating point.  Standard library only.
"""
import cmath
import math

Q = (0.02, 0.35, -0.07, 0.0, 0.7)
A, B, SIZES = 0.05, 1.0, 40
BODY = ((0.6, 1.1), (1.1, -0.8))
LIGHT = 1.3
X0 = (0.5, 0.3 - 0.4j, -0.2j, 0.45)
Y0 = (-0.3 + 0.2j, 0.5, 0.4, 0.1 - 0.45j)
N4 = range(4)


# ---- small matrices ----
def mul(a, b):
    cols = list(zip(*b))
    return [[sum(x * y for x, y in zip(r, c)) for c in cols] for r in a]


def star(a):
    return [[complex(x).conjugate() for x in c] for c in zip(*a)]


def lin(s, a, t, b):
    return [[s * x + t * y for x, y in zip(r, q)] for r, q in zip(a, b)]


def one(n):
    return [[1.0 * (i == j) for j in range(n)] for i in range(n)]


def kron(a, b):
    return [[x * y for x in r for y in s] for r in a for s in b]


def beside(a, b):
    return [list(r) + list(s) for r, s in zip(a, b)]


def norm(a):
    """Largest singular value: a a* is squared ten times, then one Rayleigh quotient."""
    m = mul(a, star(a))
    size = max(abs(x) for r in m for x in r)
    if size == 0:
        return 0.0
    w = m
    for _ in range(10):
        top = max(abs(x) for r in w for x in r)
        w = [[x / top for x in r] for r in w]
        w = mul(w, w)
    v = max(zip(*w), key=lambda c: sum(abs(x) ** 2 for x in c))
    u = [sum(x * y for x, y in zip(r, v)) for r in m]
    return math.sqrt(sum((complex(x).conjugate() * y).real for x, y in zip(v, u)) / sum(abs(x) ** 2 for x in v))


def length(v):
    return math.sqrt(sum(abs(x) ** 2 for x in v))


def use(m, v):
    return [sum(x * y for x, y in zip(r, v)) for r in m]


def less(u, v):
    return [x - y for x, y in zip(u, v)]


# ---- sizes ----
def shape(a, q=Q):
    """p and its first two slopes."""
    f = q[0] + a * (q[1] + a * (q[2] + a * (q[3] + a * q[4])))
    f1 = q[1] + a * (2 * q[2] + a * (3 * q[3] + a * 4 * q[4]))
    f2 = 2 * q[2] + a * (6 * q[3] + a * 12 * q[4])
    p = math.sqrt(f)
    return p, f1 / (2 * p), f2 / (2 * p) - f1 * f1 / (4 * p ** 3)


def grid():
    return [A + (B - A) * i / SIZES for i in range(SIZES + 1)]


# ---- the equation without time ----
def series_step(k, h, l, a, d, psi, g, order=20):
    """Psi and its slope at a + d from the power series around a."""
    q = [d ** (j + 2) * k * k * sum(math.comb(n, j) * Q[n] * a ** (n - j) for n in range(j, 5)) for j in range(5)]
    m0 = [[2 * k * d * d * (a * x + y) for x, y in zip(r, s)] for r, s in zip(h, l)]
    for i in N4:
        m0[i][i] += q[0]
    m1 = [[2 * k * d ** 3 * x for x in r] for r in h]
    for i in N4:
        m1[i][i] += q[1]
    c = [list(psi), [d * x for x in g]]
    for n in range(order):
        new = use(m0, c[n])
        if n > 0:
            new = [x + y for x, y in zip(new, use(m1, c[n - 1]))]
        for j in (2, 3, 4):
            if n >= j:
                new = [x + q[j] * y for x, y in zip(new, c[n - j])]
        c.append([-x / ((n + 1) * (n + 2)) for x in new])
    return [sum(t) for t in zip(*reversed(c))], [sum(t) / d for t in zip(*([n * x for x in c[n]] for n in range(len(c) - 1, 0, -1)))]


def runge_step(k, h, l, a, d, psi, g):
    def force(s, v):
        e = k * k * shape(s)[0] ** 2
        return [-e * x - 2 * k * (s * y + z) for x, y, z in zip(v, use(h, v), use(l, v))]
    add = lambda u, t, w: [x + t * y for x, y in zip(u, w)]
    u1, f1 = g, force(a, psi)
    u2, f2 = add(g, d / 2, f1), force(a + d / 2, add(psi, d / 2, u1))
    u3, f3 = add(g, d / 2, f2), force(a + d / 2, add(psi, d / 2, u2))
    u4, f4 = add(g, d, f3), force(a + d, add(psi, d, u3))
    mix = lambda s, t: [x + d / 6 * (y1 + 2 * y2 + 2 * y3 + y4) for x, y1, y2, y3, y4 in zip(s, *t)]
    return mix(psi, (u1, u2, u3, u4)), mix(g, (f1, f2, f3, f4))


def join(k, p, s, x, y):
    """Psi and its slope from the two parts."""
    e, r = cmath.exp(-1j * k * s), math.sqrt(p)
    return [(e * u + v / e) / r for u, v in zip(x, y)], [-1j * k * r * (e * u - v / e) for u, v in zip(x, y)]


def split(k, p, s, psi, g):
    """The growing and the shrinking part."""
    e, r = cmath.exp(1j * k * s), math.sqrt(p)
    return [e * (r * u + 1j * v / (k * r)) / 2 for u, v in zip(psi, g)], [(r * u - 1j * v / (k * r)) / (2 * e) for u, v in zip(psi, g)]


def parts(k, h, l, ways, starts, finer=1, step=series_step):
    """Both parts at all sizes, for each start (x0, y0)."""
    at, m = grid(), finer * math.ceil(k * (B - A) / SIZES)
    out = []
    for x0, y0 in starts:
        psi, g = join(k, shape(A)[0], 0.0, x0, y0)
        row = [(list(x0), list(y0))]
        for i in range(SIZES):
            d = (at[i + 1] - at[i]) / m
            for j in range(m):
                psi, g = step(k, h, l, at[i] + j * d, d, psi, g)
            row.append(split(k, shape(at[i + 1])[0], ways[i + 1][0], psi, g))
        out.append(row)
    return out


# ---- what relativity and Schroedinger's equation say ----
def clocks(m=100):
    """s, cosmic time and conformal time at all sizes (Simpson)."""
    at, now = grid(), (0.0, 0.0, 0.0)
    out = [now]
    f = lambda a: (lambda p: (p, a / p, 1 / p))(shape(a)[0])
    for i in range(SIZES):
        d = (at[i + 1] - at[i]) / m
        for j in range(m):
            a = at[i] + j * d
            now = tuple(n + d / 6 * (x + 4 * y + z) for n, x, y, z in zip(now, f(a), f(a + d / 2), f(a + d)))
        out.append(now)
    return out


def schroedinger(h, l, sign, m=60):
    """U with U' = sign i (h/p) U, and the integral of U* (g^2 + (h/p)^2) / (2p) U (Runge-Kutta and Simpson)."""
    at, u, z = grid(), one(4), lin(0, one(4), 0, one(4))
    out = [(u, z)]

    def pull(a):
        p, p1, _ = shape(a)
        e = lin(a / p, h, 1 / p, l)
        return e, lin(1 / (2 * p), mul(e, e), (p1 / (2 * p)) ** 2 / (2 * p), one(4))
    for i in range(SIZES):
        d = (at[i + 1] - at[i]) / m
        for j in range(m):
            a = at[i] + j * d
            (e0, w0), (e1, w1), (e2, w2) = pull(a), pull(a + d / 2), pull(a + d)
            t = 1j * sign
            k1 = mul(e0, u)
            k2 = mul(e1, lin(1, u, t * d / 2, k1))
            k3 = mul(e1, lin(1, u, t * d / 2, k2))
            k4 = mul(e2, lin(1, u, t * d, k3))
            new = [[x + t * d / 6 * (b + 2 * c + 2 * e + f) for x, b, c, e, f in zip(*r)] for r in zip(u, k1, k2, k3, k4)]
            half = lin(0.5, lin(1, u, 1, new), t * d / 8, lin(1, k1, -1, mul(e2, new)))
            for weight, w, v in ((1, w0, u), (4, w1, half), (1, w2, new)):
                z = lin(1, z, d * weight / 6, mul(star(v), mul(w, v)))
            u = new
        out.append((u, z))
    return out


def leading(k, h, l, ways, up, down):
    """K times the leading term of the error at all sizes, as matrices on (x0, y0), for both parts."""
    def passing(a, sign):
        p, p1, _ = shape(a)
        return lin(1 / (2 * p), lin(p1 / (2 * p), one(4), 1j * sign / p, lin(a, h, 1, l)), 0, one(4))
    out = []
    for a, (s, _, _), (u, zu), (w, zw) in zip(grid(), ways, up, down):
        e = cmath.exp(2j * k * s)
        x = beside(lin(1j, mul(u, zu), 0, u), lin(-1j * e, mul(passing(a, -1), w), 1j, mul(u, passing(A, -1))))
        y = beside(lin(1j / e, mul(passing(a, 1), u), -1j, mul(w, passing(A, 1))), lin(-1j, mul(w, zw), 0, w))
        out.append((x, y))
    return out


# ---- the proven bound ----
def proven(T, d, P, P2, M, M1, s, L):
    """`number` of Everysize.lean, with `slopes`, and with `rest` and `bound` of Branchtime.lean."""
    m, c = M / d, P / (2 * d) + M / d
    c1 = P2 / (2 * d) + P ** 2 / (2 * d ** 2) + (M1 / d + P / d ** 2 * M)
    rest = m * (c / (2 * d)) + P / (2 * d ** 2) * c + (c1 + c * (m + c)) / (2 * d)
    bound = 2 * (math.e * ((c / (2 * d)) ** 2 + T ** 2 * rest ** 2) + (c / (2 * d)) ** 2)
    return bound * (3 * (s / d) * math.exp(4 * L + 1))


def proven_for(q, first, M, M1, points=4000):
    """The bound from the size `first` to 1 with l = log p (p must grow).  Gives the number and the least K that is allowed."""
    rows = [shape(first ** (1 - i / points), q) for i in range(points + 1)]
    assert all(r[1] > 0 for r in rows)
    d, T = rows[0][0], 1 - first
    number = proven(T, d, max(r[1] for r in rows), max(abs(r[2]) for r in rows), M, M1, d, math.log(rows[-1][0] / d))
    return number, 4 * max(M, M1 * T) / d ** 2


# ---- the checks ----
def first_table(ways):
    h = kron(BODY, one(2))
    l = lin(1, kron(one(2), ((0.0, 0.0), (0.0, LIGHT))), 0.35, kron(((0, 1j), (-1j, 0)), ((0.2, 1.0), (1.0, -0.4))))
    print("H and L do not commute: |HL - LH| = %.2f" % norm(lin(1, mul(h, l), -1, mul(l, h))))
    up, down = schroedinger(h, l, -1), schroedinger(h, l, 1)
    fine = schroedinger(h, l, -1, 120)
    off = max(norm(lin(1, x[0], -1, y[0])) for x, y in zip(up, fine))
    print("half step for v: %.0e" % off)
    assert off < 1e-8
    number, least = proven_for(Q, A, norm(h) * B + norm(l), norm(h))
    print("proven bound: error x K <= %.1e, allowed for K >= %.0f" % (math.sqrt(number), least))
    basis = [(r[:4], r[4:]) for r in one(8)]
    weight = math.sqrt(length(X0) ** 2 + length(Y0) ** 2)
    print("start: |growing| = %.3f, |shrinking| = %.3f" % (length(X0), length(Y0)))
    print("error x K          this start          every start         leading            rest x K^2")
    print("   K            growing shrinking   growing shrinking   growing shrinking   growing shrinking   kept    half step")
    rows = []
    for k in (100, 200, 400, 800):
        runs, again = parts(k, h, l, ways, basis), parts(k, h, l, ways, basis, 2)
        lead = leading(k, h, l, ways, up, down)
        mine, every, first, rest, kept, half = [0, 0], [0, 0], [0, 0], [0, 0], 0, 0
        for i in range(SIZES + 1):
            whole = []
            for side, v in enumerate((up, down)):
                m = [list(r) for r in zip(*(run[i][side] for run in runs))]
                other = [list(r) for r in zip(*(run[i][side] for run in again))]
                half = max(half, norm(lin(1, m, -1, other)))
                zero = lin(0, one(4), 0, one(4))
                e = lin(1, m, -1, beside(v[i][0], zero) if side == 0 else beside(zero, v[i][0]))
                mine[side] = max(mine[side], k * length(use(e, X0 + Y0)) / weight)
                every[side] = max(every[side], k * norm(e))
                first[side] = max(first[side], norm(lead[i][side]))
                rest[side] = max(rest[side], k * k * norm(lin(1, e, -1 / k, lead[i][side])))
                whole.append(mul(star(m), m))
            sign = [[(1 if r < 4 else -1) * (r == c) for c in range(8)] for r in range(8)]
            kept = max(kept, norm(lin(1, lin(1, whole[0], -1, whole[1]), -1, sign)))
        print("  %4d          %6.2f  %6.2f      %6.2f  %6.2f      %6.2f  %6.2f      %6.0f  %6.0f     %.0e   %.0e" % (k, *mine, *every, *first, *rest, kept, half))
        rows.append((mine, every, first, rest))
        assert kept < 1e-10 and half < 1e-10
        assert k < least or max(every) ** 2 <= number
    for j in (0, 1, 3):
        for side in (0, 1):
            x = [r[j][side] for r in rows]
            assert x[3] < 1.25 * x[1] and x[3] > 0.7 * x[1]
    assert all(abs(rows[3][1][s] / rows[3][2][s] - 1) < 0.1 for s in (0, 1))
    k, m = 100, 30
    a, b = parts(k, h, l, ways, [(X0, Y0)])[0][-1], parts(k, h, l, ways, [(X0, Y0)], m, runge_step)[0][-1]
    off = max(length(less(x, y)) for x, y in zip(a, b))
    print("K = 100 with Runge-Kutta instead: the parts differ by %.0e" % off)
    assert off < 1e-5


def turn2(t):
    """exp(-i BODY t)."""
    (a, b), (_, d) = BODY
    mid, z = (a + d) / 2, (a - d) / 2
    n = math.hypot(z, b)
    c, s, e = math.cos(n * t), math.sin(n * t) / n, cmath.exp(-1j * mid * t)
    return ((e * (c - 1j * s * z), -1j * e * s * b), (-1j * e * s * b, e * (c + 1j * s * z)))


def second_table(ways):
    h, l = kron(BODY, one(2)), kron(one(2), ((0.0, 0.0), (0.0, LIGHT)))
    told = lambda body, light: kron(turn2(body), ((1, 0), (0, cmath.exp(-1j * LIGHT * light))))
    print("\nH and L commute.  Times from a = %.2f to 1: cosmic %.3f, conformal %.3f" % (A, ways[-1][1], ways[-1][2]))
    print("largest error (growing, shrinking) if the body ages with")
    print("   K      cosmic time        no time            conformal time     best constant rate x conformal time")
    rows = []
    exact = [(use(told(t, n), X0), use(told(-t, -n), Y0)) for _, t, n in ways]
    for k in (100, 200, 400, 800, 0):
        run = parts(k, h, l, ways, [(X0, Y0)])[0] if k else exact

        def worst(age):
            out = [0, 0]
            for (x, y), (_, t, n) in zip(run, ways):
                for side, (now, start, sign) in enumerate(((x, X0, 1), (y, Y0, -1))):
                    out[side] = max(out[side], length(less(now, use(told(sign * age(t, n), sign * n), start))) / length(start))
            return out
        good, none, wrong = worst(lambda t, n: t), worst(lambda t, n: 0), worst(lambda t, n: n)
        best = [min(x) for x in zip(*(worst(lambda t, n: r / 50 * n) for r in range(0, 76)))]
        print("  %4s   %.4f  %.4f     %.3f  %.3f       %.3f  %.3f       %.3f  %.3f" % (k or "inf", *good, *none, *wrong, *best))
        rows.append((good, none, wrong, best))
    for side in (0, 1):
        assert rows[3][0][side] < rows[0][0][side] / 6
        assert all(rows[4][j][side] > 0.2 and abs(rows[3][j][side] / rows[4][j][side] - 1) < 0.1 and rows[3][j][side] > 5 * rows[3][0][side] for j in (1, 2, 3))


def third_table(ways):
    """Phases between two levels of the body and between two levels of the light, read from the growing part."""
    k = 3200
    h, l = kron(BODY, one(2)), kron(one(2), ((0.0, 0.0), (0.0, LIGHT)))
    run, at = parts(k, h, l, ways, [(X0, Y0)])[0], grid()
    (a, b), (_, d) = BODY
    gap = 2 * math.hypot((a - d) / 2, b)
    ang = math.atan2(b, (a - d) / 2) / 2
    high, low = (math.cos(ang), math.sin(ang)), (-math.sin(ang), math.cos(ang))
    body, light = [0.0], [0.0]
    level = lambda x, v, n: v[0] * x[n] + v[1] * x[2 + n]
    for (x, _), (y, _) in zip(run, run[1:]):
        body.append(body[-1] - cmath.phase(level(y, high, 0) / level(y, low, 0) * level(x, low, 0) / level(x, high, 0)) / (2 * math.pi))
        light.append(light[-1] - cmath.phase(level(y, high, 1) / level(y, high, 0) * level(x, high, 0) / level(x, high, 1)) / (2 * math.pi))
    print("\nTicks of light for each tick of the body, K = %d, from the computed state (growing part)" % k)
    print("  sizes             ticks of body, of light   ratio    ratio x middle size    LIGHT / gap of the body = %.4f" % (LIGHT / gap))
    for i in range(0, SIZES, 5):
        x, y = body[i + 5] - body[i], light[i + 5] - light[i]
        mid = (ways[i + 5][1] - ways[i][1]) / (ways[i + 5][2] - ways[i][2])
        print("  %.3f to %.3f     %.5f  %.5f          %.3f    %.4f" % (at[i], at[i + 5], x, y, y / x, y / x * mid))
        assert abs(y / x * mid * gap / LIGHT - 1) < 0.02


# ---- our universe ----
def ours():
    c, G, hbar, ev = 299792458.0, 6.67430e-11, 1.054571817e-34, 1.602176634e-19
    H0 = 67.4e3 / 3.0856775814913673e22
    q = (9.2e-5, 0.315, 0.0, 0.0, 1 - 0.315 - 9.2e-5)
    V = 4 * math.pi / 3 * (c / H0) ** 3
    K = 3 * V * c * c * H0 / (4 * math.pi * G * hbar)
    planck = math.sqrt(hbar * c ** 5 / G)
    assert abs(K * G * hbar * H0 ** 2 / c ** 5 - 1) < 1e-12 and abs(K / (planck / (hbar * H0)) ** 2 - 1) < 1e-12
    print("\nOur universe: Hubble volume %.2e m^3, K = c^5/(G hbar H0^2) = (Planck energy / hbar H0)^2 = %.3e" % (V, K))

    def integral(f, first, m=20000):
        d = -math.log(first) / m
        g = lambda i: first * math.exp(i * d) * f(first * math.exp(i * d))
        return d / 3 * (g(0) + g(m) + sum((4 if i % 2 else 2) * g(i) for i in range(1, m)))
    cases = (("(a) hydrogen, 13.6 eV", 13.6 * ev), ("(b) a gram, 1 J", 1.0))
    for name, first in (("1e-9", 1e-9), ("1/1100", 1 / 1100)):
        rest = integral(lambda a: a * a / (2 * shape(a, q)[0] ** 3), first)
        light = integral(lambda a: 1 / (2 * shape(a, q)[0] ** 3), first)
        bare = integral(lambda a: shape(a, q)[1] ** 2 / (8 * shape(a, q)[0] ** 3), first)
        print(" from a = %s to 1:  J = int a^2/(2p^3) da = %.4f   (light: int 1/(2p^3) da = %.3g;  without content: int p'^2/(8p^3) da = %.3g)" % (name, rest, light, bare))

        def number(e):
            return proven_for(q, first, e, e)
        for what, joule in cases:
            e = joule / (hbar * H0)
            ends = sum((shape(a, q)[1] / (2 * shape(a, q)[0]) + e * a / shape(a, q)[0]) / (2 * shape(a, q)[0]) for a in (first, 1.0))
            n, least = number(e)
            print("  %-22s E/(hbar H0) = %.2e, E/Planck = %.2e: error %.2e (ends and bare part at most %.0e), proven: %.1e, K allowed: %s" % (
                what, e, joule / planck, e * e * rest / K, (ends + bare) / K, math.sqrt(n) / K, K >= least))
            print("  %-22s the error is 1 %% if the region is only %.1e Hubble volumes, a cube of %.1e m" % ("", e * e * rest / K / 0.01, (e * e * rest / K / 0.01 * V) ** (1 / 3)))
            assert e * e * rest / K < 1e-15 and K >= least and math.sqrt(n) / K >= e * e * rest / K
        one_percent = planck * math.sqrt(0.01 / rest)
        lo, hi = 1.0, planck / (hbar * H0)
        for _ in range(300):
            mid = math.sqrt(lo * hi)
            lo, hi = (mid, hi) if math.sqrt(number(mid)[0]) / K < 0.01 else (lo, mid)
        print("  (c) error 1 %% at E = %.3e J = %.2e kg c^2 = %.4f Planck energies;  the proven bound is 1 %% at %.1e J = %.1e kg c^2 = %.1e Planck energies" % (
            one_percent, one_percent / c ** 2, one_percent / planck, lo * hbar * H0, lo * hbar * H0 / c ** 2, lo * hbar * H0 / planck))


def main():
    ways = clocks()
    assert max(abs(x - y) for u, v in zip(ways, clocks(200)) for x, y in zip(u, v)) < 1e-10
    first_table(ways)
    second_table(ways)
    third_table(ways)
    ours()


if __name__ == "__main__":
    main()
