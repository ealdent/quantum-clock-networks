"""The geometry behind a haze, by quadrature. All averages are sums over equally spaced angles, which converge very fast.

1. The metric on the axis averaged over a haze of the width e and applied to empty space is one wave at e - i t.
2. The average of the pole 1/(z - i r cos x) over a ring has the square 1/(z^2 + r^2).
3. In empty space the commutator of the geometry at two events is small if no light can go from one to the other: at most
   4 e m / (r1^2 - m^2)^(3/2) with m = |t1 - t2| + r2. If light can go, it is at least 1/(t2 - t1 + r2).
4. The bound of 3 relative to the size inside of the cone goes down like the haze divided by the distance.
5. How the fluctuations of the first entry of the metric grow with the energy E. If waves do not act on each other, it is
   the exponential of a free field, and the overlap at a distance s is exp(1/s) - 1. This is the sum over all energies of
   exp(-s E) times a density that grows like exp(2 sqrt(E)). If they do, the overlap is 1/(s - 1), and the density is
   exp(E).
"""
from cmath import sqrt
from math import cos, exp, log, pi, tan


def ring(f, n=400):
    return sum(f(cos((j + .5) * pi / n)) for j in range(n)) / n


def haze(f, e, t, n=2000):
    return sum(f(t + e * tan((j + .5) * pi / n - pi / 2)) for j in range(n)) / n


overlap = {True: lambda s: s / (s - 1), False: lambda s: s / (s * s - 1)}

for same, k in overlap.items():
    for e, t, z in ((.8, .7, 1.6 + .3j), (.55, -2., 1.2 - 1j), (3., 5., 2.5 + 2j)):
        seen = haze(lambda w: k(z.conjugate() - 1j * w), e, t)
        assert abs(seen - k(z.conjugate() + e - 1j * t)) < 1e-9
print("one wave from empty space: 6 cases")

for z, r in ((.3 + .4j, 1.2), (.4 + 3j, 1.1), (2 - 1j, 5.)):
    v = ring(lambda x: 1 / (z - 1j * r * x), 4000)
    assert v.real > 0 and abs(v * v * (z * z + r * r) - 1) < 1e-9
print("the average over a ring: 3 cases")


def split(e, r1, t1, r2, t2, same):
    """The size of the commutator in empty space, from the overlaps of the waves of the two rings."""
    pole = lambda a, c: 1 / sqrt((a + 1j * (c - t1))**2 + r1**2)
    seen = lambda c: pole(2 * e - 1, c) if same else (pole(2 * e - 1, c) + pole(2 * e + 1, c)) / 2
    return 2 * abs(ring(lambda x: seen(t2 - r2 * x), 2000).imag)


for same in overlap:
    for e, r1, t1, r2, t2 in ((.6, 5, .3, 2, -.5), (1., 20, 0, 3, 9), (.7, 300, 5, 100, 90)):
        m = abs(t1 - t2) + r2
        assert m < r1 and split(e, r1, t1, r2, t2, same) <= 4 * e * m / (r1**2 - m**2)**1.5
    for e, r1, t1, r2, t2 in ((.6, 2, 0, 1, 9), (1., 20, 1, 3, 40), (.7, 100, 5, 100, 290)):
        assert (r1**2 + (2 * e + 1)**2)**.5 + r2 <= t2 - t1
        assert split(e, r1, t1, r2, t2, same) >= 1 / (t2 - t1 + r2)
print("the commutator outside and inside of the cone of light: 12 cases")

shares = []
for d in (10, 100, 1000):
    shares.append(split(.75, 3 * d, 0, d, d, True) / split(.75, d, 0, d, 3 * d, True))
print("outside relative to inside, at the distances 10, 100, 1000:", *(f"{s:.2e}" for s in shares))
assert all(9 < a / b < 11 for a, b in zip(shares, shares[1:]))


def density(E):
    total, term, n = 0., 1., 1
    while n < 5 or term > 1e-18 * total:
        total, term, n = total + term, term * E / (n * (n + 1)), n + 1
    return total


step, s = .002, 1.3
assert abs(sum(density((k + .5) * step) * exp(-s * (k + .5) * step) for k in range(30000)) * step - (exp(1 / s) - 1)) < 1e-6
rates = [log(density(E)) / E**.5 for E in (100, 1000, 10000)]
assert rates[0] < rates[1] < rates[2] < 2 and rates[2] > 1.9
print("without interaction the logarithm of the density at the energies 100, 1000, 10000 is", *(f"{log(density(E)):.0f}" for E in (100, 1000, 10000)), "and with it 100, 1000, 10000")
print("all checks passed")
