"""Exact spot checks. No packages or downloaded data."""
from fractions import Fraction as F
from itertools import product
from math import prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def words(n):
    return list(product((0, 1), repeat=n))


# X consists of two setting leaves. Y is a noisy parity report.
target = {v: F(1 if sum(v) % 2 else 9, 40) for v in words(3)}
err = F(1, 100)
for leaves in (3, 2):
    def kernel(v, z, scale):
        return prod(scale * int(i == j) + (1 - scale) / 2
                    for i, j in zip(v[:leaves], z[:leaves])) * (v[leaves:] == z[leaves:])
    raw = {z: sum(p * kernel(z, v, 1 / (1 - err)) for v, p in target.items())
           for z in target}
    assert min(raw.values()) > 0 and sum(raw.values()) == 1
    actual = {v: sum(p * kernel(v, z, 1 - err) for z, p in raw.items()) for v in target}
    assert actual == target
    for a, b in product((F(1, 2), F(2, 3), F(1, 5)), repeat=2):
        tilted = {v: 4 * p * (a if v[0] else 1-a) * (b if v[1] else 1-b)
                  for v, p in actual.items()}
        assert sum(tilted.values()) == 1
        for x in words(2):
            row = sum(tilted[x+(y,)] for y in (0, 1))
            assert row == (a if x[0] else 1-a) * (b if x[1] else 1-b)
            assert tilted[x+(sum(x)%2,)] == row * F(9, 10)
even = [v for v in target if sum(v)%2 == 0]
assert all(target[v] > sum(p for z,p in target.items() if sum(i!=j for i,j in zip(z,v)) == 1)
           for v in even)
assert len(even) == 4
assert prod(target[v] for v in even) == 9**4 * prod(target[v] for v in target if v not in even)
print("Positive 8- and 4-state stars, 18 pairs of priors, 4 strong modes.")

# Two visible chains of length four, four address chains of length two.
# Count hidden configurations by their exact power of t before evaluating.
addr = words(2)
w = (1, 2, 3, 1)
t = F(1, 2**40)
assert 2**14 * 4 * 5**4 * t < F(1, 2)
for i, v in enumerate(addr):
    poly = [0] * 19
    for h in words(14):
        chains = [(v[j],) + h[3*j:3*j+3] for j in range(2)]
        flags = [h[6+2*j:8+2*j] for j in range(4)]
        k = sum(x!=y for c in chains+flags for x,y in zip(c,c[1:]))
        k += sum(flags[j][l] * (chains[l][j]!=a[l]) for j,a in enumerate(addr) for l in (0,1))
        poly[k] += prod(w[j] for j in range(4) if flags[j][0])
    assert poly[0] == 1 + w[i]
    residual = sum(c * t**k for k,c in enumerate(poly) if k > 0)
    assert 0 < residual < F(1, 2)
    assert 2 < poly[0]+residual < 5
print("65,536 configurations on the degree-three graph. All four ideal coefficients and remainder bounds passed.")
