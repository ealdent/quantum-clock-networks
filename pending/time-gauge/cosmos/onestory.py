"""One state, one history: a universe whose sizes reach down to zero, with a condition on the state at the size zero.

The equation without time is  Psi'' + (K^2 p^2 + 2 K a H) Psi = 0  with  p^2 = R + M a + C a^2 + D a^4  and  R > 0.  The content
is a body at rest with the inner energy H.  At the size zero the state meets  c Psi = d Psi'.  Each energy E of the body has its
own equation, so the script solves one equation for one number for each E.

First table: the parts of the state against one solution phi of Schroedinger's equation for all times: the expanding part against
phi(t) and the contracting part against u phi(-t), where t is the time of relativity since the size zero and u a phase.  The
largest error for all sizes and all starts, times K.
Second table: the body carries a clock with fifteen levels that is set at the size zero.  The state has no time.  The table asks
what the body does if the clock shows k.  Three columns of answers for the body: from both parts of the state without time, from the
formula in Onestory.lean (phi(t) and phi(-t) at each size), and from Schroedinger's equation at the time of the clock alone.
The answers of the two parts are added, as Twohistories.lean allows for a smooth window.  This step is not tested here.
The readings are not perfectly sharp, so the last column cannot agree exactly.
Third table: the same question to a state that does not meet the condition.  Its two parts have different contents.

Floating point.  Standard library only.
"""
import cmath
import math

R, M, C, D = 0.02, 0.35, -0.07, 0.7
SIZES = 120
AT = [i / SIZES for i in range(SIZES + 1)]


def speed(a):
    return math.sqrt(R + a * (M + a * (C + a * a * D)))


def clocks(m=40):
    """The phase s and the time of relativity t at all sizes, from the size zero (Simpson)."""
    now, out = (0.0, 0.0), [(0.0, 0.0)]
    f = lambda a: (speed(a), a / speed(a))
    for i in range(SIZES):
        d = 1 / SIZES / m
        for j in range(m):
            a = AT[i] + j * d
            now = tuple(n + d / 6 * (x + 4 * y + z) for n, x, y, z in zip(now, f(a), f(a + d / 2), f(a + d)))
        out.append(now)
    return out


WAYS = clocks()
LAST = WAYS[-1][1]


def solve(k, e, psi, g, finer=1):
    """Psi and its slope at all sizes, from the power series around each point."""
    m = finer * math.ceil(1.2 * k / SIZES)
    d = 1 / SIZES / m
    out = [(psi, g)]
    for i in range(SIZES):
        for j in range(m):
            a = AT[i] + j * d
            q0 = d * d * (k * k * (R + a * (M + a * (C + a * a * D))) + 2 * k * e * a)
            q1 = d ** 3 * (k * k * (M + a * (2 * C + 4 * a * a * D)) + 2 * k * e)
            q2, q3, q4 = d ** 4 * k * k * (C + 6 * a * a * D), d ** 5 * k * k * 4 * a * D, d ** 6 * k * k * D
            c4 = c3 = c2 = 0.0
            c1, c0 = psi, d * g
            total, slope = c1 + c0, c0
            # c1 is the coefficient n, c0 the coefficient n + 1
            for n in range(18):
                new = -(q0 * c1 + q1 * c2 + q2 * c3 + q3 * c4 + (q4 * last if n > 3 else 0.0)) / ((n + 1) * (n + 2))
                last = c4
                c4, c3, c2, c1, c0 = c3, c2, c1, c0, new
                total += new
                slope += (n + 2) * new
            psi, g = total, slope / d
        out.append((psi, g))
    return out


def split(k, i, psi, g):
    """The growing and the shrinking part at the size number i."""
    r, z = math.sqrt(speed(AT[i])), cmath.exp(1j * k * WAYS[i][0])
    return z * (r * psi + 1j * g / (k * r)) / 2, (r * psi - 1j * g / (k * r)) / (2 * z)


def start(k, c, d):
    """A state and a slope with c Psi = d Psi' whose growing part is 1, and the phase u of the shrinking part."""
    r = math.sqrt(speed(0))
    g = 2 / (r * d + 1j * c / (k * r))
    return d * g, c * g, (r * d - 1j * c / (k * r)) * g / 2


def first():
    print("largest error for a body with the energies -1.5 ... 1.5, times K")
    print("    K    condition        growing  shrinking  half step")
    rows = []
    for k in (100, 200, 400, 800):
        for name, c, d in (("state zero", 1, 0), ("slope zero", 0, 1), ("slope = K state", k, 1)):
            psi, g, u = start(k, c, d)
            assert abs(abs(u) - 1) < 1e-12
            worst, half = [0.0, 0.0], 0.0
            for e in (-1.5, -0.7, 0.0, 0.7, 1.5):
                one, two = solve(k, e, psi, g), solve(k, e, psi, g, 2)
                for i in range(SIZES + 1):
                    x, y = split(k, i, *one[i])
                    half = max(half, abs(x - split(k, i, *two[i])[0]))
                    t = WAYS[i][1]
                    worst[0] = max(worst[0], k * abs(x - cmath.exp(-1j * e * t)))
                    worst[1] = max(worst[1], k * abs(y - u * cmath.exp(1j * e * t)))
            print("  %4d  %-16s %7.2f   %7.2f    %.0e" % (k, name, *worst, half))
            assert half < 1e-9
            rows.append(max(worst))
    assert all(rows[9 + j] < 1.25 * rows[3 + j] for j in range(3))


READINGS, MID = 15, 7
TURN = 2 * LAST * 1.5
STEP = TURN / READINGS
SET = [math.cos(math.pi * (j - MID) / (READINGS + 1)) / math.sqrt((READINGS + 1) / 2) for j in range(READINGS)]
SHOWN = [n for n in range(-MID, MID + 1) if abs(n * STEP) < 0.9 * LAST]
BODY = (-0.9, 0.9)
ONE = (math.sqrt(0.5), math.sqrt(0.5) * cmath.exp(0.6j))   # not its own mirror image in time
OTHER = (math.sqrt(0.5), -1j * math.sqrt(0.5))


def window(a):
    return (16 * (a - 0.0) ** 2 * (1 - a) ** 2) if 0 < a < 1 else 0.0


def given(contents):
    """For each reading: how often, and the body's answer to 'is it in the state (1, i) / sqrt 2', summed over sizes and ways."""
    out = []
    for n in SHOWN:
        often = yes = 0.0
        for i, row in enumerate(contents):
            for weight, amp in row:
                v = [sum(amp[b][j] * cmath.exp(2j * math.pi * (j - MID) * n / READINGS) for j in range(READINGS)) / math.sqrt(READINGS) for b in (0, 1)]
                w = weight * window(AT[i])
                often += w * (abs(v[0]) ** 2 + abs(v[1]) ** 2)
                yes += w * abs(v[0] - 1j * v[1]) ** 2 / 2
        out.append((often, yes / often))
    return out


def energies(b, j):
    return BODY[b] + (j - MID) * 2 * math.pi / TURN


def story(x, t):
    """The body with the clock at the time t, if the body is x at the time zero."""
    return [[x[b] * cmath.exp(-1j * energies(b, j) * t) * SET[j] for j in range(READINGS)] for b in (0, 1)]


def smooth(k, x, y):
    """The two parts of the state without time, for each energy.  The quick waves between them average out in a window."""
    r = speed(0)
    runs = {}
    for b in (0, 1):
        for j in range(READINGS):
            u, v = x[b] * SET[j], y[b] * SET[j]
            psi, g = (u + v) / math.sqrt(r), -1j * k * math.sqrt(r) * (u - v)
            runs[b, j] = [split(k, i, *q) for i, q in enumerate(solve(k, energies(b, j), psi, g))]
    return runs


def tables():
    k = 12000
    alone = lambda n: abs(ONE[0] * cmath.exp(-1j * BODY[0] * n * STEP) - 1j * ONE[1] * cmath.exp(-1j * BODY[1] * n * STEP)) ** 2 / 2
    for title, x, y in (("the state is zero at the size zero", ONE, tuple(-z for z in ONE)), ("no condition: the two parts have different bodies", ONE, OTHER)):
        runs = smooth(k, x, y)
        exact = given([[(1 / speed(AT[i]), [[runs[b, j][i][side] for j in range(READINGS)] for b in (0, 1)]) for side in (0, 1)] for i in range(SIZES + 1)])
        lean = given([[(1 / speed(AT[i]), story(x, WAYS[i][1])), (1 / speed(AT[i]), story(y, -WAYS[i][1]))] for i in range(SIZES + 1)])
        total = sum(q[0] for q in exact)
        print("\nK = %d, %s" % (k, title))
        print("clock shows   at time   how often   body: state without time   formula   Schroedinger at that time")
        for n, p, q in zip(SHOWN, exact, lean):
            print("     %2d       %6.3f     %.3f              %.3f             %.3f          %.3f" % (n, n * STEP, p[0] / total, p[1], q[1], alone(n)))
            assert abs(p[1] - q[1]) < 0.03
        gap = max(abs(p[1] - alone(n)) for n, p in zip(SHOWN, exact))
        print("largest gap to one history: %.3f" % gap)
        assert (gap < 0.05) == (y[0] == -x[0])


def ours():
    """The number in the error for our universe from the size zero on: sqrt(2 number) / K, with `number` of Everysize.lean."""
    h = 1.054571817e-34 * 67.4e3 / 3.0856775814913673e22
    K = 7.211e121
    r, m, e = 9.2e-5, 0.315, 1 - 0.315 - 9.2e-5
    f = lambda a: r + m * a + e * a ** 4
    f1, f2 = (lambda a: m + 4 * e * a ** 3), (lambda a: 12 * e * a * a)
    p = lambda a: math.sqrt(f(a))
    at = [(i / 4000) ** 3 for i in range(4001)]
    d = p(0)
    P = max(f1(a) / (2 * p(a)) for a in at)
    P2 = max(abs(f2(a) / (2 * p(a)) - f1(a) ** 2 / (4 * p(a) ** 3)) for a in at)
    print("\nour universe from the size zero to today: proven bound for the error")
    for name, joule in (("hydrogen, 13.6 eV", 13.6 * 1.602176634e-19), ("a gram, 1 J", 1.0)):
        M = joule / h
        u, c = M / d, P / (2 * d) + M / d
        c1 = P2 / (2 * d) + P ** 2 / (2 * d ** 2) + (M / d + P / d ** 2 * M)
        rest = u * (c / (2 * d)) + P / (2 * d ** 2) * c + (c1 + c * (u + c)) / (2 * d)
        number = 2 * (math.e * ((c / (2 * d)) ** 2 + rest ** 2) + (c / (2 * d)) ** 2) * 3 * math.exp(4 * math.log(p(1) / d) + 1)
        print("  %-18s %.1e" % (name, math.sqrt(2 * number) / K))
        assert math.sqrt(2 * number) / K < 1e-6


if __name__ == "__main__":
    print("time of relativity from the size zero to the size one: %.4f" % LAST)
    first()
    tables()
    ours()
