"""Any state without time inside of a black hole, asked only for the sizes of space.

The sphere has the size b = 1 - s, and c = a^2 b.  The body has two levels and the inner energy H = [[0, g], [g, 0]].  The
equation without time is  d_s d_c Psi = - k (k - H / a) Psi  with  k = (length of the tube) / 2G.

The state is made by hand without regard to any known black hole.  Its first edge holds a wave whose momentum changes from
place to place, a second wave in the other direction and some slow waves.  The second edge has nothing to do with the first
one.  The script solves the equation on a grid and knows nothing of Schroedinger's equation inside.

At the size t of the sphere it asks for c through a window of the width w = 1.3 / k^(1/3), together with the momentum.  The
answers are  (m, k / q)  with  k / q = pi j / (2 w).  Each answer names one black hole: the path c = m - q^2 t + q^2 s.
By Askedbody.every_body the body is then in the state that the same answer leaves at s = 0, older by the proper time of this
black hole.  The script compares both states for all answers with |q| <= 1.25, and it compares the chance of the second level
with the one of the mixture.  For comparison it prints the same chance if the body did not age.
Standard library only.
"""
import cmath
import math

C0, C1, T, G, Q = 0.4, 2.6, 0.35, 4.0, 1.25
LOW, HIGH = 1.45, 2.05


def first(k, c):
    """The state at the first size of the sphere, for both levels of the energy."""
    a = (0.6 + 0.4 * math.sin(2 * c)) * cmath.exp(1j * k * (1.2 * c + 0.1 * math.sin(2.3 * c)))
    b = 0.5 * math.cos(1.7 * c) * cmath.exp(-1j * k * (1.05 * c + 0.04 * c * c))
    d = 0.12 * cmath.exp(1j * 3 * c)
    return a + b + d, a - 0.3j * b + d


def second(k, s):
    """The state at the edge c = C0.  It is not the one that a known black hole would give."""
    f = 1 + 0.5 * math.sin(6 * s)
    g = cmath.exp(1j * k * (0.8 * s + 0.3 * s * s))
    x, y = first(k, C0)
    return x * f * g, y * f * g


def solve(k, level, ns, nc):
    """The level with the energy +g / a (level 0) or -g / a (level 1), at s = 0 and at s = T, on every fourth point of c."""
    ds, dc = T / ns, (C1 - C0) / nc
    sign = 1 - 2 * level
    row = [first(k, C0 + j * dc)[level] for j in range(nc + 1)]
    root = [1 / math.sqrt(C0 + (j + 0.5) * dc) for j in range(nc)]
    start = row[::4]
    f = ds * dc * k / 4
    for n in range(ns):
        b = math.sqrt(1 - (n + 0.5) * ds)
        left = second(k, (n + 1) * ds)[level]
        new = [left]
        put = new.append
        for j in range(nc):
            w = f * (k - sign * G * b * root[j])
            x0, x1 = row[j], row[j + 1]
            left = (x1 + left - x0 - w * (x0 + x1 + left)) / (1 + w)
            put(left)
        row = new
    return start, row[::4]


def age(q, n, m=40):
    """Proper time of the body from s = 0 to s = T on the path c = n + q^2 s (Simpson), with the sign of q."""
    d = T / m
    f = lambda j: math.sqrt((1 - j * d) / (n + q * q * j * d))
    return q * d / 3 * (f(0) + f(m) + sum((4 if j % 2 else 2) * f(j) for j in range(1, m)))


def run(k):
    ns, nc = int(22 * k * T / 4) * 4, int(19 * k * (C1 - C0) / 4) * 4
    dc = 4 * (C1 - C0) / nc
    w = 1.3 / k ** (1 / 3)
    plus, minus = solve(k, 0, ns, nc), solve(k, 1, ns, nc)
    half = int(w / dc)
    shape = [(1 - (i * dc / w) ** 2) ** 3 for i in range(-half, half + 1)]
    norm = sum(x * x for x in shape) * dc
    shape = [x / math.sqrt(norm) for x in shape]

    def left(row, p, mid):
        """What is left of one level: the window around the point mid, with the turning of the momentum p taken away."""
        u, step = cmath.exp(-1j * p * (C0 + (mid - half) * dc)), cmath.exp(-1j * p * dc)
        out = 0j
        for x, y in zip(shape, row[mid - half:mid + half + 1]):
            out += x * u * y
            u *= step
        return out * dc

    places = 30
    whole = second_level = mixed = frozen = named = wrong = 0.0
    top = int(2 * w * 1.9 * k / math.pi)
    for a in range(places):
        mid = round((LOW + (a + 0.5) * (HIGH - LOW) / places - C0) / dc)
        m = C0 + mid * dc
        x, y = plus[1][mid - half:mid + half + 1], minus[1][mid - half:mid + half + 1]
        whole += sum(z * z * (abs(p) ** 2 + abs(r) ** 2) / 2 for z, p, r in zip(shape, x, y)) * dc
        second_level += sum(z * z * abs(p - r) ** 2 / 4 for z, p, r in zip(shape, x, y)) * dc
        for j in range(-top, top + 1):
            if j == 0:
                continue
            p = math.pi * j / (2 * w)
            q = k / p
            if abs(q) > Q:
                continue
            n = m - q * q * T
            at = round((n - C0) / dc)
            shift = cmath.exp(-1j * k * q * T)
            now = [shift * left(z[1], p, mid) for z in (plus, minus)]
            then = [left(z[0], p, at) * cmath.exp(-1j * p * (n - C0 - at * dc)) for z in (plus, minus)]
            t = age(q, n)
            old = [then[0] * cmath.exp(-1j * G * t), then[1] * cmath.exp(1j * G * t)]
            named += (abs(now[0]) ** 2 + abs(now[1]) ** 2) / 2 / (4 * w)
            wrong += (abs(now[0] - old[0]) ** 2 + abs(now[1] - old[1]) ** 2) / 2 / (4 * w)
            mixed += abs(old[0] - old[1]) ** 2 / 4 / (4 * w)
            frozen += abs(then[0] - then[1]) ** 2 / 4 / (4 * w)
    return w, wrong / whole, 1 - named / whole, second_level / whole, mixed / whole, frozen / whole


def main():
    out = {}
    print("    k  window  error of all answers  chance outside  second level: state   mixture   without ageing")
    for k in (50, 100, 200, 400):
        out[k] = run(k)
        print("  %3d  %.3f   %.4f                %.4f          %.4f                %.4f    %.4f" % (k, *out[k]))
    assert out[400][1] < out[50][1] / 3
    assert all(abs(x[2]) < 0.1 for x in out.values())
    assert abs(out[400][3] - out[400][4]) < 0.02 and abs(out[400][3] - out[400][5]) > 0.1


if __name__ == "__main__":
    main()
