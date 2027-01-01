#!/usr/bin/env python3
"""Exact checks for cuts of a light ray in the JT diamond. Integers and fractions only."""
from fractions import Fraction as F
from itertools import permutations, product

# ------------------------------------------------------------- the strip
# An angle is given by the tangent t of its half, so that its sine and cosine are fractions.
def trig(t):
    return 2 * t / (1 + t * t), (1 - t * t) / (1 + t * t)  # sine, cosine


def inner(p, q):
    """Minus the embedding inner product of two points, each (sin tau, cos tau, sin sigma, cos sigma)."""
    return (p[1] * q[1] + p[0] * q[0] - p[2] * q[2]) / (p[3] * q[3])


halves = [F(1, 9), F(1, 5), F(1, 3), F(2, 5), F(1, 2), F(3, 5), F(3, 4)]
strip = 0
for tx, ta in product(halves, repeat=2):
    if tx > ta:
        continue
    (sx, cx), (sa, ca) = trig(tx), trig(ta)
    z, b = sx / cx, sa / ca  # affine distance of the point and affine length of the ray
    point = (sx * ca - cx * sa, cx * ca + sx * sa, sx, cx)  # tau = x - a, sigma = x
    tip = (-sa, ca, F(0), F(1))  # tau = -a, sigma = 0
    near, far = (F(0), F(1), sa, ca), (F(0), F(1), -sa, ca)
    foot = (point[0], point[1], F(0), F(1))  # same tau on the line through the tips
    upper = (sa, ca, F(0), F(1))  # the future tip, tau = a, sigma = 0
    assert inner(point, point) == 1 and inner(tip, tip) == 1
    assert inner(point, tip) == 1 and inner(point, near) == 1  # one light ray
    assert inner(point, foot) == 1 / cx  # cosh of the distance from the line
    assert inner(point, far) == 1 + 2 * z * b  # cosh of the distance from the far corner
    assert inner(near, far) == 1 + 2 * b * b  # cosh of the width
    assert inner(point, upper) == (1 - b * b + 2 * z * b) / (1 + b * b)  # cos of the time to the future tip
    # the same statements as lengths: e^(lambda) = tan + sec
    for tangent, cosine, cosh_value in ((z, cx, 1 / cx), (b, ca, None)):
        e = tangent + 1 / cosine
        assert (e - 1 / e) / 2 == tangent  # sinh(distance from the line) = affine distance
        if cosh_value is not None:
            assert (e + 1 / e) / 2 == cosh_value
    eb = b + 1 / ca  # e^(half width)
    assert (eb ** 2 + eb ** -2) / 2 == 1 + 2 * b * b  # cosh(width)
    strip += 1

# ----------------------------------------------- where each kind of cut sits
# Half width a with e^a = r^12, so that sinh(v a) is a fraction for v = k/12.
def sinh_pow(r, k):
    return (r ** k - r ** -k) / 2


def cosh_pow(r, k):
    return (r ** k + r ** -k) / 2


def mob(lam, q):
    return lam * q / (1 - q + lam * q)


bases = [F(101, 100), F(21, 20), F(11, 10), F(6, 5), F(3, 2), F(2), F(3)]
labels = 0
table = {}
for k in range(1, 12):
    v = F(k, 12)
    row = [sinh_pow(r, k) / sinh_pow(r, 12) for r in bases]  # affine fraction of the paper's label v
    assert all(0 < q < v for q in row)
    assert all(x > y for x, y in zip(row, row[1:]))  # moves toward the tip as the diamond widens
    table[v] = row
    labels += len(row)
assert table[F(1, 2)] == [1 / (2 * cosh_pow(r, 6)) for r in bases]  # closed form at the midpoint
assert all(sinh_pow(r, 0) == 0 and sinh_pow(r, 12) / sinh_pow(r, 12) == 1 for r in bases)
# for a small diamond the label is nearly the fraction
assert all(F(k, 12) - table[F(k, 12)][0] < F(1, 1000) for k in range(1, 12))

rigid = [F(5, 12) / sinh_pow(r, 12) for r in bases]  # sinh(distance from the line) = 5/12
corner = [F(25, 144) / sinh_pow(r, 12) ** 2 for r in bases]  # sinh^2(half the distance from the far corner)
paired = []
for r in bases:
    lam = 1 + sinh_pow(r, 12) ** 2
    q = F(1, 2) / (lam - lam * F(1, 2) + F(1, 2))  # half of the paired side from the opposite tip
    assert mob(lam, q) == F(1, 2)
    paired.append(q)
for row in (rigid, corner, paired):
    assert all(x > y for x, y in zip(row, row[1:]))
assert [x * sinh_pow(r, 12) for x, r in zip(rigid, bases)] == [F(5, 12)] * len(bases)

# ------------------------------------------ a still state on six sites
N = 6
pairs = {(0, 5): (F(3, 5), F(4, 5)), (1, 4): (F(5, 13), F(12, 13)), (2, 3): (F(8, 17), F(15, 17))}


def build(pairing):
    psi = {}
    for bits in product(range(2), repeat=N):
        amp = F(1)
        for (i, j), (c, s) in pairing.items():
            amp *= (c if bits[i] == 0 else s) if bits[i] == bits[j] else 0
        if amp:
            psi[bits] = amp
    return psi


def purity(psi, part):
    """Purity of the sites in `part` for the state psi."""
    part = sorted(part)
    rest = [i for i in range(N) if i not in part]
    rho = {}
    for b1, a1 in psi.items():
        for b2, a2 in psi.items():
            if all(b1[i] == b2[i] for i in rest):
                key = (tuple(b1[i] for i in part), tuple(b2[i] for i in part))
                rho[key] = rho.get(key, 0) + a1 * a2
    return sum(x * x for x in rho.values())


def move(psi, perm):
    """The state with the content of site i carried to site perm[i]."""
    out = {}
    for bits, amp in psi.items():
        new = [0] * N
        for i, b in enumerate(bits):
            new[perm[i]] = b
        out[tuple(new)] = amp
    return out


def rotate(psi, turns):
    """A rotation on each site separately. turns[i] = (c, s)."""
    out = dict(psi)
    for site, (c, s) in enumerate(turns):
        nxt = {}
        for bits, amp in out.items():
            for new, coeff in ((0, c if bits[site] == 0 else -s), (1, s if bits[site] == 0 else c)):
                if coeff:
                    key = bits[:site] + (new,) + bits[site + 1:]
                    nxt[key] = nxt.get(key, 0) + coeff * amp
        out = {k: x for k, x in nxt.items() if x}
    return out


still = build(pairs)
assert sum(a * a for a in still.values()) == 1
p1, p2, p3 = F(337, 625), F(21361, 28561), F(54721, 83521)
profile = [purity(still, range(m)) for m in range(N + 1)]
assert profile == [1, p1, p1 * p2, p1 * p2 * p3, p1 * p2, p1, 1]


def sites_below(q):
    return sum(1 for j in range(N) if F(2 * j + 1, 2 * N) < q)


where = {
    "affine fraction 1/2": [F(1, 2)] * len(bases),
    "the paper's label 1/2": table[F(1, 2)],
    "fixed distance from the line": rigid,
    "fixed distance from the far corner": corner,
}
# a cut at or beyond the corner divides nothing and is left out
seen = {name: [profile[sites_below(q)] if q < 1 else None for q in row] for name, row in where.items()}
assert len(set(seen["affine fraction 1/2"])) == 1
assert all(len({x for x in seen[name] if x is not None}) > 1
           for name in seen if name != "affine fraction 1/2")

# frames on single sites, different at every reading, respect every cut and change nothing
turn = [(F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (F(8, 17), F(15, 17)), (F(0), F(1)), (F(1), F(0))]
kept = 0
for shift in range(3):
    framed = rotate(still, [turn[(i + shift) % 5] for i in range(N)])
    assert [purity(framed, range(m)) for m in range(N + 1)] == profile
    kept += 1
# a relabelling that carries a site across the cut does not respect it
crossed = move(still, [0, 2, 1, 3, 4, 5])
assert purity(crossed, range(2)) == p1 * p3 != profile[2]
# the state and the parts moved by one rule: nothing changes; by two rules: the frame between them
joint = 0
for perm in list(permutations(range(N)))[::37]:
    back = [perm.index(i) for i in range(N)]
    for part in ([0], [0, 1], [0, 1, 2], [1, 3], [0, 2, 5]):
        image = [perm[i] for i in part]
        assert purity(move(still, perm), image) == purity(still, part)
        assert purity(still, image) == purity(move(still, back), part)
        joint += 1

# ------------------------------------------------- the dilaton along a ray
def peval(c, x):
    return sum(a * x ** i for i, a in enumerate(c))


def pder(c):
    return [i * a for i, a in enumerate(c)][1:] or [F(0)]


def pmul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def pint(c, lo, hi):
    return sum(a * (hi ** (i + 1) - lo ** (i + 1)) / (i + 1) for i, a in enumerate(c))


def dirichlet(tip, end, T, q):
    """Dilaton at affine fraction q from its end values and the stress at each fraction."""
    left = pint(pmul([F(0), 1 - q], T), 0, q)
    right = pint(pmul([q, -q], T), q, 1)
    return (1 - q) * tip + q * end + left + right


fractions = [F(0), F(1, 7), F(1, 3), F(1, 2), F(5, 8), F(1)]
# one spacetime, a ray cut off at different lengths: the dilaton and the stress stay where they are
P = [F(1), F(2), F(-1), F(0), F(-1, 20)]  # dilaton as a function of affine distance u
Tu = [-a for a in pder(pder(P))]
dP = pder(P)
turning = F(1)  # an extremum of the dilaton at this affine distance
assert F(9, 10) < turning and peval(dP, F(9, 10)) > 0 > peval(dP, F(11, 10))
gains, shapes = [], []
for U in (F(2), F(3), F(4)):
    Tq = [a * U ** (i + 2) for i, a in enumerate(Tu)]  # stress at fixed fraction
    values = [dirichlet(peval(P, 0), peval(P, U), Tq, q) for q in fractions]
    assert values == [peval(P, U * q) for q in fractions]  # the end values and the stress fix the profile
    gains.append(peval(P, U) - peval(P, 0))
    shapes.append(values)
assert len(set(gains)) == 3 and shapes[0] != shapes[1]  # the gain and the profile at fixed fraction change
assert [turning / U for U in (F(2), F(3), F(4))] == [F(1, 2), F(1, 3), F(1, 4)]  # so does the extremum

print(f"strip: {strip} pairs of points; distance from the line through the tips, from the far corner, "
      "from the future tip, and the width, all exact")
print(f"the paper's labels 1/12 .. 11/12 at {len(bases)} widths: {labels} affine fractions, "
      "each below its label and falling as the diamond widens")
print("the paper's midpoint at affine fraction " + ", ".join(str(round(float(q), 4)) for q in table[F(1, 2)]))
print("a cut at fixed distance from the line, from the far corner, or at half the paired side: "
      "each falls toward the tip")
print("six sites, one state that does not change: purity across the cut")
for name, values in seen.items():
    print(f"  {name}: " + ", ".join("outside" if x is None else str(round(float(x), 4)) for x in values))
print(f"frames on single sites: {kept} families, profile unchanged; a site carried across the cut changes it")
print(f"state and parts moved together or apart: {joint} cases agree with the two general statements")
print("dilaton: end values and stress at fixed fraction give the profile; "
      "one spacetime with a longer ray changes gain and profile")
