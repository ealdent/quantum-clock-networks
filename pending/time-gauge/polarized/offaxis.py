"""The geometry away from the axis as a least value.

On the axis the metric is a matrix M(t) with determinant one. A trial is a polynomial p in z with a given vector v in the
middle of the unit disc. Its length is the average of p* M(t + r cos x) p over the points z = e^(ix). The least length over
all trials is v* g v.

1. With one polarization g is the pulse: e^H and e^(-H) with H = sum of Re 2n/sqrt((s + it)^2 + r^2).
2. With both polarizations g has the determinant one, goes over into M on the axis, and solves Einstein's equations for the
   metric: d/dr (r g^-1 dg/dr) = d/dt (r g^-1 dg/dt). These equations are not linear.
3. The averages of e^(i(k - j)x) M(t + r cos x) for j, k < N make a matrix with 2N rows. Its determinant rises with N and
   has the limit e^(2G), where G obeys Einstein's equations for the rate of clocks:
   dG/dr = r/4 tr((g^-1 dg/dr)^2 + (g^-1 dg/dt)^2) and dG/dt = r/2 tr(g^-1 dg/dr g^-1 dg/dt).
4. For the quantum state with both polarizations, with the two lengths A and B, the least values and the limit of the
   determinants are the ones in closed form.
"""
from cmath import sqrt
from math import cos, exp, log, pi

POINTS, DEGREE = 96, 20
COS = [cos(2 * pi * k / POINTS) for k in range(POINTS)]


def solve(rows, columns):
    """The given columns of the inverse matrix."""
    n = len(rows)
    a = [list(row) + [float(i == c) for c in columns] for i, row in enumerate(rows)]
    for i in range(n):
        k = max(range(i, n), key=lambda k: abs(a[k][i]))
        a[i], a[k] = a[k], a[i]
        d = a[i][i]
        a[i] = [x / d for x in a[i]]
        for k in range(n):
            f = a[k][i]
            if k != i and f:
                a[k] = [x - f * y for x, y in zip(a[k], a[i])]
    return [row[n:] for row in a]


def times(a, b):
    return [[sum(a[i][k] * b[k][j] for k in (0, 1)) for j in (0, 1)] for i in (0, 1)]


def inverse(a):
    d = a[0][0] * a[1][1] - a[0][1] * a[1][0]
    return [[a[1][1] / d, -a[0][1] / d], [-a[1][0] / d, a[0][0] / d]]


def averages(m, r, t, n):
    """The matrix of the averages of e^(i(k - j)x) M(t + r cos x) for j, k < n."""
    values = [m(t + r * x) for x in COS]
    c = [[sum(v[e] * COS[j * k % POINTS] for k, v in enumerate(values)) / POINTS for e in range(3)] for j in range(n)]
    return [[c[abs(i // 2 - j // 2)][i % 2 + j % 2] for j in range(2 * n)] for i in range(2 * n)]


def determinant(a):
    a, d = [list(row) for row in a], 1.
    for i in range(len(a)):
        d *= a[i][i]
        for k in range(i + 1, len(a)):
            f = a[k][i] / a[i][i]
            a[k] = [x - f * y for x, y in zip(a[k], a[i])]
    return d


def least(m, r, t):
    """The matrix g of least lengths. The square form of the averages has the entries c[|i - j|]; the least value for a
    given vector in the middle is the inverse of the first block of its inverse."""
    first = solve(averages(m, r, t, DEGREE), (0, 1))
    return inverse(first[:2])


def slope(f, x, e=2e-3):
    p, q = f(x + e), f(x - e)
    return [[(p[i][j] - q[i][j]) / (2 * e) for j in (0, 1)] for i in (0, 1)]


def largest(a):
    return max(abs(x) for row in a for x in row)


# one polarization
waves = ((1.1 + .4j, .5), (.9 - .7j, .8))
height = lambda r, t: sum((2 * n / sqrt((s + 1j * t)**2 + r * r)).real for s, n in waves)
one = lambda t: (exp(height(0, t)), 0., exp(-height(0, t)))
worst = 0
for r, t in ((.3, .2), (.8, -.5), (1.2, .6)):
    g, h = least(one, r, t), height(r, t)
    worst = max(worst, abs(g[0][0] / exp(h) - 1), abs(g[1][1] / exp(-h) - 1), abs(g[0][1]))
assert worst < 1e-6
print(f"one polarization: 3 events, the largest error is {worst:.0e}")


# both polarizations
def both(t):
    a = exp(1.3 / (1 + t * t))
    w = .8 * t / (1 + (t - .5)**2) + .3 / (2 + t * t)
    return a, a * w, (1 + a * a * w * w) / a


near = least(both, 1e-4, .3)
assert max(abs(x - y) for x, y in zip((near[0][0], near[0][1], near[1][1]), both(.3))) < 1e-6
for r, t in ((.7, .2), (.9, -.4)):
    g = least(both, r, t)
    assert abs(g[0][0] * g[1][1] - g[0][1]**2 - 1) < 1e-5
    out = lambda x: [[x * y for y in row] for row in times(inverse(least(both, x, t)), slope(lambda y: least(both, y, t), x))]
    on = lambda x: [[r * y for y in row] for row in times(inverse(least(both, r, x)), slope(lambda y: least(both, r, y), x))]
    a, b = slope(out, r), slope(on, t)
    rest = largest([[a[i][j] - b[i][j] for j in (0, 1)] for i in (0, 1)])
    print(f"both polarizations, distance {r}, time {t}: twist {g[0][1]:.3f}, size of the terms {largest(a):.2f}, rest {rest:.0e}")
    assert rest < 1e-4 * largest(a) + 1e-5

# the rate of clocks
for r, t in ((.7, .2), (.9, -.4)):
    rows = [determinant(averages(both, r, t, n)) for n in (1, 2, 4, 8, 16)]
    assert all(1 <= x <= y * (1 + 1e-12) for x, y in zip(rows, rows[1:]))
    G = lambda r, t: log(determinant(averages(both, r, t, 16))) / 2
    g = inverse(least(both, r, t))
    a, b = times(g, slope(lambda x: least(both, x, t), r)), times(g, slope(lambda x: least(both, r, x), t))
    trace = lambda m: m[0][0] + m[1][1]
    out, on = (G(r + 2e-3, t) - G(r - 2e-3, t)) / 4e-3, (G(r, t + 2e-3) - G(r, t - 2e-3)) / 4e-3
    rest = max(abs(out - r / 4 * (trace(times(a, a)) + trace(times(b, b)))), abs(on - r / 2 * trace(times(a, b))))
    print(f"rate of clocks, distance {r}, time {t}: determinants {', '.join(f'{x:.5f}' for x in rows)}, rest of the equations {rest:.0e}")
    assert rest < 1e-5

# the quantum state with both polarizations
A, B = .9, 1.6
S = (B * B - A * A)**.5


def turned(t):
    d = ((A * A + t * t) * (B * B + t * t))**.5
    return (B * B + t * t + B * S) / d, t * S / d, (B * B + t * t - B * S) / d


def wide(a, r, t):
    s = r * r + t * t + a * a
    return (s + (s * s - 4 * r * r * t * t)**.5) / 2


for r, t in ((.7, .2), (.9, -.4), (.3, 1.1)):
    u, v, q, p = wide(A, r, t), wide(B, r, t), r * r, t * t
    o = u * v - q * p
    c, x, y = (v / u)**.5, ((v - u) * (v - p) / o)**.5, t * ((v - u) * (u - q) / (u * o))**.5
    g, h = least(turned, r, t), ((c + x, y), (y, c - x))
    error = largest([[g[i][j] - h[i][j] for j in (0, 1)] for i in (0, 1)])
    clock = (u * (v - q) * o * o / (v * (u - q) * (u * u - q * p) * (v * v - q * p)))**.5
    limit = determinant(averages(turned, r, t, 16))
    print(f"quantum state, distance {r}, time {t}: error of the metric {error:.0e}, determinant {limit:.8f}, closed form {clock:.8f}")
    assert error < 1e-6 and abs(limit / clock - 1) < 1e-6
print("all checks passed")
