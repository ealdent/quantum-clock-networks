"""The space inside of a black hole, filled with matter at rest, and a body in it that is a clock.

The matter has the energy k mu / a, where a is the stretch along the tube, b = r - s the size of the sphere and c = a^2 b.
The body has the energy g / a.  The equation without time is

    d_s d_c Psi = - k (k - (k mu + g) sqrt(b / c)) Psi.

The matter is so heavy that it changes the space.  With it there is no horizon: a = mu when the sphere is largest.  By the theory of relativity the speed t at which the sphere shrinks
in proper time, the stretch a and the mass M obey

    b (1 + t^2) = M,    a = mu (1 + t arctan t) + q t,    proper time since the largest sphere = M (arctan t + t / (1 + t^2)).

The script first checks with difference quotients that this path solves Einstein's equations for matter at rest.  Then it
solves the equation without time on a grid, for one level of the body and for edges
that contain this wave among others and do not fit each other.  It asks at four sizes of the sphere for
the amplitude to find the body in the state that belongs to this proper time.  By Heavyinside.every_heavy this amplitude is
the same at every size, up to an error that falls like one over k.  Two other stories are asked for comparison: a body
with no energy, and the story of the same body in a black hole without matter.  Standard library only.
"""
import cmath
import math

R, C0, C1, T, G = 1.0, 0.8, 4.0, 0.45, 2.5


def age(t):
    return math.atan(t) + t / (1 + t * t)


def pull(mu, q, t):
    return mu * (1 + t * math.atan(t)) + q * t


def speed(mu, q, a):
    """The inverse of pull, by Newton's rule."""
    t = (a - mu) / (q + mu)
    for _ in range(50):
        d = (pull(mu, q, t) - a) / (mu * age(t) + q)
        t -= d
        if abs(d) < 1e-14 * (1 + t):
            break
    return t


def path(mu, q, s, c):
    """Phase, its slope in c, spreading, mass and proper time since the largest sphere."""
    b = R - s
    a = math.sqrt(c / b)
    t = speed(mu, q, a)
    mass = b * (1 + t * t)
    return b * (a * t - (a - mu) / t), t / a, (mu * age(t) + q) ** -0.5, mass, mass * age(t)


def einstein(mu, q, mass, t, d=1e-4):
    """Density, pressure along the tube (also in its integrated form), and pressure around the sphere. All should be zero."""
    b, a, tau = (lambda x: mass / (1 + x * x)), (lambda x: pull(mu, q, x)), (lambda x: mass * age(x))
    rate = lambda f, x: (f(x + d) - f(x - d)) / (tau(x + d) - tau(x - d))
    db, da = rate(b, t), rate(a, t)
    ddb, dda = rate(lambda x: rate(b, x), t), rate(lambda x: rate(a, x), t)
    return (2 * b(t) * da * db + a(t) * (1 + db * db) - mu, 2 * b(t) * ddb + db * db + 1, b(t) * (1 + db * db) - mass,
            b(t) * dda + a(t) * ddb + da * db)


def any_state(k, mu, ns, nc):
    """A solution with edges that were not chosen for any story, at four sizes of the sphere."""
    ds, dc = T / ns, (C1 - C0) / nc
    turn = lambda c, q: cmath.exp(1j * k * path(mu, q, 0.0, c)[0])

    def first(c):
        return (0.6 * turn(c, 0.8) * (1 + 0.5 * math.sin(3 * c)) + 0.5 * turn(c, 0.5) * cmath.exp(1j * c * c)
                + 0.4 * cmath.exp(-1j * k * c / 0.8) * math.cos(2 * c) + 0.3 * cmath.exp(2.3j * k * c))

    corner = first(C0)

    def edge(s):
        return corner + 0.5 * (cmath.exp(1j * k * s) - 1) + 0.4 * (cmath.exp(-0.8j * k * s) * (1 + s) - 1) + 0.3 * math.sin(1.7 * k * s)

    row = [first(C0 + j * dc) for j in range(nc + 1)]
    root = [1 / math.sqrt(C0 + (j + 0.5) * dc) for j in range(nc)]
    keep = [row]
    for i in range(ns):
        b = math.sqrt(R - (i + 0.5) * ds)
        left = edge((i + 1) * ds)
        new = [left]
        for j in range(nc):
            w = ds * dc * k * (k - (k * mu + G) * b * root[j]) / 4
            x0, x1 = row[j], row[j + 1]
            left = (x1 + left - x0 - w * (x0 + x1 + left)) / (1 + w)
            new.append(left)
        row = new
        if (i + 1) * 3 % ns == 0:
            keep.append(row)
    return keep


def seen(k, mu, q, g, keep, own=None):
    """The amplitude to find the story at the four sizes. `own` is the amount of matter that the story believes in."""
    own = mu if own is None else own
    low, high = path(own, q, 0.0, C0)[3] + 0.02, path(own, q, T, C1)[3] - 0.02
    nc = len(keep[0]) - 1
    dc, out = (C1 - C0) / nc, []
    for part, row in enumerate(keep):
        total = 0.0
        for j in range(0, nc + 1, 4):
            phase, flow, thick, mass, tau = path(own, q, T * part / 3, C0 + dc * j)
            if low < mass < high:
                x = math.sin(math.pi * (mass - low) / (high - low)) ** 4
                total += (cmath.exp(1j * (k * phase - g * tau)) * thick * x).conjugate() * flow * row[j] * 4 * dc
        out.append(total)
    return out


def main():
    worst = max(abs(x) for mu in (0.0, 0.3, 0.6) for q in (0.5, 0.8) for t in (0.4, 1.0, 2.5) for x in einstein(mu, q, 1.7, t))
    print("Einstein's equations for matter at rest along the path, largest error of the difference quotients: %.1e" % worst)
    assert worst < 1e-4
    print("size of the amplitude to find the story of the body at b = 1.00, 0.85, 0.70, 0.55, and its largest change")
    change = {}
    for mu in (0.3, 0.6):
        for k in (50, 100, 200):
            first, second = (any_state(k, mu, n * k // 3 * 3, 2 * n * k) for n in (9, 13))
            w = (13 / 9) ** 2
            sharp = lambda q, g, own=None: [(w * y - x) / (w - 1) for x, y in zip(seen(k, mu, q, g, first, own), seen(k, mu, q, g, second, own))]
            most = lambda x: max(abs(y - x[0]) for y in x)
            story, still, empty = sharp(0.8, G), sharp(0.8, 0.0), sharp(0.8, G, 0.0)
            change[mu, k] = most(story)
            print("matter %.1f, k = %3d | %s | change %.5f, body with no energy %.5f | without matter: %s"
                  % (mu, k, " ".join("%.4f" % abs(y) for y in story), most(story), most(still), " ".join("%.4f" % abs(y) for y in empty)))
            assert k < 200 or most(still) > 30 * most(story)
        assert 3 * change[mu, 200] < change[mu, 50]


if __name__ == "__main__":
    main()
