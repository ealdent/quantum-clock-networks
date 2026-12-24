#!/usr/bin/env python3
"""Exact checks of the cross ratios behind the field entanglement in the JT diamond.

Rational arithmetic only. Angles enter through rational tangents, widths
through rational values of e^{a}. The mutual information and the negativity
as functions of the cross ratio are the business of numerics.py, not of this
file. Section 7 checks the algebra the negativity calculation rests on.
"""
from fractions import Fraction as F
from itertools import product


def cr(a, b, c, d):
    """Cross ratio of the intervals (a, b) and (c, d)."""
    return (b - a) * (d - c) / ((c - a) * (d - b))


def odds(q):
    return q / (1 - q)


def mob(lam, q):
    return lam * q / (1 - q + lam * q)


def lf(m, z):
    al, be, ga, de = m
    return (al * z + be) / (ga * z + de)


# ---------------------------------------------------------------- 1. maps
quads = [(F(0), F(1, 3), F(2, 3), F(1)), (F(-2), F(-1, 2), F(1, 5), F(7, 3)),
         (F(1, 7), F(2, 7), F(3), F(11)), (F(-5), F(-4), F(-1, 9), F(1, 9))]
maps = [m for m in product(range(-2, 3), repeat=4) if m[0] * m[3] - m[1] * m[2] != 0]
cases = 0
for m in maps:
    for q in quads:
        if any(m[2] * z + m[3] == 0 for z in q):
            continue
        assert cr(*[lf(m, z) for z in q]) == cr(*q)
        x, y = q[0], q[2]
        det = m[0] * m[3] - m[1] * m[2]
        dx = F(det) / (m[2] * x + m[3]) ** 2
        dy = F(det) / (m[2] * y + m[3]) ** 2
        assert dx * dy / (lf(m, x) - lf(m, y)) ** 2 == 1 / (x - y) ** 2
        cases += 1
print(f"1. cross ratio and vacuum kernel unchanged by {cases} linear fractional maps")

# ------------------------------------------------------- 2. the strip ruler
def angle(h):
    """cos and sin of the angle whose half has tangent h."""
    return (1 - h * h) / (1 + h * h), 2 * h / (1 + h * h)


def xi(c1, s1, C1, S1, c2, s2, C2, S2):
    """Minus the embedding inner product. (c, s) are cos and sin of tau,
    (C, S) of sigma."""
    return (c1 * c2 + s1 * s2 - S1 * S2) / (C1 * C2)


halves = [F(1, 9), F(1, 5), F(1, 4), F(2, 7), F(1, 3), F(2, 5)]
refs = [(F(-1, 6), F(1, 8)), (F(1, 10), F(-1, 3)), (F(0), F(0)), (F(1, 7), F(2, 9))]
n_ruler = 0
for ha in (F(1, 4), F(1, 3), F(2, 5)):          # the size: tan(a / 2)
    ca, sa = angle(ha)
    for ht0, hs0 in refs:
        c0, s0 = angle(ht0)
        C0, S0 = angle(hs0)
        A = (ca * c0 - sa * s0) / C0             # cos(a + tau0) / cos(sigma0)
        B = ((sa * c0 + ca * s0) - S0) / C0      # (sin(a + tau0) - sin(sigma0)) / cos(sigma0)
        for hx in halves:
            cx, sx = angle(hx)
            ct, st = cx * ca + sx * sa, sx * ca - cx * sa   # tau = x - a
            assert xi(ct, st, cx, sx, c0, s0, C0, S0) == A + B * (sx / cx)
            n_ruler += 1
print(f"2. xi with a fixed point is affine in tan x: {n_ruler} cases")

levels = (F(3, 2), F(2), F(7, 2), F(6))
vals = set()
for A, B in ((F(1), F(2)), (F(-3, 7), F(1, 5)), (F(5, 4), F(-9, 2)), (F(0), F(13))):
    vals.add(cr(*[(x - A) / B for x in levels]))
assert vals == {cr(*levels)}
print(f"   four cuts at fixed xi from any reference point: cross ratio {cr(*levels)} always")

# xi between the rays, and the circle on which the current lives
n_rays = 0
for ha in (F(1, 4), F(1, 3), F(2, 5)):
    ca, sa = angle(ha)
    b = sa / ca
    assert cr(-ha, ha, 1 / ha, -1 / ha) == b * b / (1 + b * b) == sa * sa
    for hx, hy in product(halves[:4], repeat=2):
        cx, sx = angle(hx)
        cy, sy = angle(hy)
        if not (sx / cx < b and sy / cy < b):
            continue
        ctx, stx = cx * ca + sx * sa, sx * ca - cx * sa      # right ray: (x - a, x)
        cty, sty = cy * ca + sy * sa, sy * ca - cy * sa      # left ray: (y - a, -y)
        assert xi(ctx, stx, cx, sx, cty, sty, cy, -sy) == 1 + 2 * (sx / cx) * (sy / cy)
        n_rays += 1


def circle_right(u, t):
    """Circle coordinate tan(x+ / 2) of the right-ray point at affine distance u = tan x."""
    return (u - t) / (1 + u * t)


def circle_left(v, t):
    """The left-ray point at affine distance v = tan y sits half a turn further on."""
    z = (v - t) / (1 + v * t)       # tan(x- / 2)
    return -1 / z


n_circle = 0
for t in (F(1, 4), F(1, 3), F(2, 5)):
    b = 2 * t / (1 - t * t)
    back = (1, t, -t, 1)            # u = (z + t) / (1 - z t)
    for u1, u2, v1, v2 in ((F(1, 9), F(1, 3), F(1, 7), F(3, 8)), (F(1, 20), F(1, 2), F(2, 7), F(1, 2)),
                           (F(1, 6), F(1, 5), F(1, 50), F(2, 9))):
        assert max(u2, v2) <= b
        zs = [circle_left(v1, t), circle_left(v2, t), circle_right(u1, t), circle_right(u2, t)]
        want = (u2 - u1) * (v2 - v1) / ((1 + u1 * v1) * (1 + u2 * v2))
        assert cr(*zs) == want == cr(-1 / v1, -1 / v2, u1, u2)
        assert lf(back, zs[0]) == -1 / v1 and lf(back, zs[2]) == u1
        n_circle += 1
print(f"   xi between the rays is 1 + 2 u u': {n_rays} cases; pieces of the two rays: {n_circle} cross ratios")

# ------------------------------------------------------ 3. the reading
print("3. the two rays: eta = b^2 / (1 + b^2) with b = e^s")
prev = F(0)
for k in range(-6, 13, 3):
    b = F(3, 2) ** k
    eta = b * b / (1 + b * b)
    assert odds(eta) == b * b and 1 / (1 - eta) == 1 + b * b and prev < eta < 1
    prev = eta
    # a cut on the right ray with the whole left ray
    for q in (F(1, 4), F(1, 2), F(3, 4)):
        piece = q * b * b / (1 + q * b * b)
        assert cr(-10 ** 30, -1 / b, 0, q * b) - piece < F(1, 10 ** 20)
        assert odds(piece) == q * b * b
    print(f"   b = (3/2)^{k:<3d} eta = {float(eta):.6f}   odds = b^2 = {float(b * b):.4g}")
c = F(1, 50)
vals = set()
for k in range(0, 13, 3):
    b = F(3, 2) ** k
    q = c / (b * b)                 # the cut at a fixed distance from the far corner
    vals.add(odds(q * b * b / (1 + q * b * b)))
assert vals == {c}
print("   a cut at fixed distance from the far corner keeps its cross ratio with the left ray")

# --------------------------------------------------- 4. the buffer on one ray
def sinh_cosh(r):
    return (r - 1 / r) / 2, (r + 1 / r) / 2


print("4. one ray: cross ratio of (tip, p) and (q, corner) by the rule that places p and q")
rows = {"affine fractions": [], "opposite-tip fractions": [], "paper's labels 1/3, 2/3": [],
        "fixed distances from the centre line": [], "fixed distances from the far corner": [],
        "fixed proper times before the future tip": []}
ratio_to_exp = []
KS = (1, 2, 4, 8, 16, 32, 64)
for k in KS:
    r = F(11, 10) ** k                      # e^{a/3}
    sh1, ch1 = sinh_cosh(r)
    sh2, sh3 = sinh_cosh(r * r)[0], sinh_cosh(r ** 3)[0]
    b = sh3                                 # e^s = sinh a, a = w / 2L
    p, q = F(9, 20), F(11, 20)
    rows["affine fractions"].append(cr(0, p, q, 1))
    lam = 1 / (1 + b * b)
    assert cr(0, mob(lam, p), mob(lam, q), 1) == cr(0, p, q, 1)
    rows["opposite-tip fractions"].append(cr(0, mob(lam, p), mob(lam, q), 1))
    lab = cr(0, sh1, sh2, sh3)
    assert lab == odds(sh1 / sh3) / odds(sh2 / sh3)
    rows["paper's labels 1/3, 2/3"].append(lab)
    ratio_to_exp.append(lab * r)            # against e^{-(v+ - v-) a} = 1 / r
    um, up = F(3, 100), F(4, 100)
    assert up < b
    rows["fixed distances from the centre line"].append(cr(0, um, up, b))
    cm, cp = F(1, 1000), F(2, 1000)
    assert cp / b < b
    rows["fixed distances from the far corner"].append(cr(0, cm / b, cp / b, b))
    am, ap = F(1, 3), F(2, 3)               # cos^2(T / 2L)
    qm, qp = am - (1 - am) / (b * b), ap - (1 - ap) / (b * b)
    inside = 0 < qm < qp < 1
    rows["fixed proper times before the future tip"].append(cr(0, qm, qp, 1) if inside else None)
print("   e^{a/3} = (11/10)^k, k =                 " + "  ".join(f"{k:7d}" for k in KS))
for name, vals in rows.items():
    print(f"   {name:42s}" + "  ".join("outside" if v is None else f"{float(v):.5f}" for v in vals))
assert len(set(rows["affine fractions"])) == 1 and len(set(rows["opposite-tip fractions"])) == 1
lab = rows["paper's labels 1/3, 2/3"]
top = lab.index(max(lab))
assert 0 < top < len(lab) - 1 and lab[0] > F(1, 4)
assert all(x < y for x, y in zip(lab[:top], lab[1:top + 1]))
assert all(x > y for x, y in zip(lab[top:], lab[top + 1:])) and lab[-1] < F(1, 100)
assert F(99, 100) < ratio_to_exp[-1] < 1
for name, limit in (("fixed distances from the centre line", F(3, 4)),
                    ("fixed distances from the far corner", F(1, 2)),
                    ("fixed proper times before the future tip", odds(F(1, 3)) / odds(F(2, 3)))):
    v = [x for x in rows[name] if x is not None]
    assert all(x < y for x, y in zip(v, v[1:])) and 0 < limit - v[-1] < F(1, 10 ** 6)
print("   the two fraction rules are constant; the label rule rises a little, then falls")
print("   like e^{-(v+ - v-) a}; the three metric rules rise to a limit")

# four labels 0, 1/3, 2/3, 1: not a ruler
n_lab = 0
for r in (F(101, 100), F(11, 10), F(3, 2), F(2), F(3), F(5), F(40)):
    sh1, ch1 = sinh_cosh(r)
    val = cr(0, sh1, sinh_cosh(r * r)[0], sinh_cosh(r ** 3)[0])
    closed = (4 * ch1 ** 2 - 2 * ch1 - 1) / (4 * ch1 * (2 * ch1 ** 2 - 1))
    assert val == closed
    sign = 2 * ch1 ** 2 - 2 * ch1 - 1
    assert (val > F(1, 4)) == (sign < 0) and (val < F(1, 4)) == (sign > 0)
    n_lab += 1
print(f"   labels 0, 1/3, 2/3, 1: cross ratio above 1/4 for narrow diamonds, below for wide: {n_lab} widths")

# a single cut can be carried anywhere
for p, p2 in product((F(1, 10), F(1, 2), F(4, 5)), repeat=2):
    lam = odds(p2) / odds(p)
    assert lam > 0 and mob(lam, p) == p2 and mob(lam, 0) == 0 and mob(lam, 1) == 1
print("   the flow that fixes tip and corner carries any cut to any other")

# -------------------------------------------- 5. the modes used in numerics.py
def poly_mul(a, b):
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_int(a):
    """Integral over [-1, 1]."""
    return sum(2 * c / (k + 1) for k, c in enumerate(a) if k % 2 == 0)


def chebyshev(n):
    """Coefficients of T_0..T_n and U_0..U_n."""
    T = [[F(1)], [F(0), F(1)]]
    U = [[F(1)], [F(0), F(2)]]
    for seq in (T, U):
        while len(seq) <= n:
            a = [F(0)] + [2 * c for c in seq[-1]]
            b = seq[-2] + [F(0)] * (len(a) - len(seq[-2]))
            seq.append([x - y for x, y in zip(a, b)])
    return T, U


N = 14
T, U = chebyshev(N)
for m in range(1, N + 1):
    for n in range(1, N + 1):
        # f_m = -U_{m-1} sqrt(1 - x^2) / m and f_n' = T_n / sqrt(1 - x^2)
        val = F(1, 2) * poly_int(poly_mul([-c / m for c in U[m - 1]], T[n]))
        assert val == (F(1, n * n - m * m) if (m + n) % 2 else 0)
print(f"5. commutators of the Chebyshev modes are 1 / (n^2 - m^2) for m + n odd: {N * N} entries")

# ------------------------------------------ 6. the quoted small-eta series
log_series = [F(0), F(1, 6), F(1, 12), F(1, 18)]          # -(1/6) log(1 - eta)
u_series = [F(0), F(-1, 6), F(-1, 15), F(-13, 315)]       # U(eta) as quoted
total = [x + y for x, y in zip(log_series, u_series)]
assert total == [0, 0, F(1, 60), F(1, 70)]
print("6. the quoted series for U and for the mutual information agree: eta^2/60 + eta^3/70")


# --------------------------------------------------- 7. the partial transpose
def mat_mul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def transpose(a):
    return [list(col) for col in zip(*a)]


def kron(a, b):
    return [[a[i][k] * b[j][l] for k in range(len(a)) for l in range(len(b))]
            for i in range(len(a)) for j in range(len(b))]


def ptr(m, d=2):
    """Transpose on the second part of a d by d pair."""
    return [[m[i * d + l][k * d + j] for k in range(d) for l in range(d)]
            for i in range(d) for j in range(d)]


def charpoly(m):
    """Coefficients by the Faddeev-LeVerrier recursion, leading one first."""
    n = len(m)
    coeffs, aux = [F(1)], [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        aux = [[aux[i][j] + (coeffs[-1] if i == j else 0) for j in range(n)] for i in range(n)]
        aux = mat_mul(m, aux)
        coeffs.append(-sum(aux[i][i] for i in range(n)) / k)
    return coeffs


def det(m):
    m = [row[:] for row in m]
    n, out = len(m), F(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if m[r][c] != 0), None)
        if piv is None:
            return F(0)
        if piv != c:
            m[c], m[piv] = m[piv], m[c]
            out = -out
        out *= m[c][c]
        for r in range(c + 1, n):
            f = m[r][c] / m[c][c]
            m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return out


def rot(c, s):
    return [[F(c), F(-s)], [F(s), F(c)]]


states = [[[F((3 * i * j + i + j + 2 * (i == j)) % 7 - 2, 1 + (i + j) % 3) for j in range(4)]
           for i in range(4)],
          [[F(1, 1 + i + j) for j in range(4)] for i in range(4)]]
turns = [rot(F(3, 5), F(4, 5)), rot(F(5, 13), F(12, 13)), rot(F(-8, 17), F(15, 17)),
         [[F(0), F(1)], [F(1), F(0)]]]
frames = 0
for m in states:
    assert m == transpose(m)
    base = charpoly(ptr(m))
    for a in turns:
        for b in turns:
            u = kron(a, b)
            moved = mat_mul(mat_mul(u, m), transpose(u))
            assert charpoly(moved) == charpoly(m) and charpoly(ptr(moved)) == base
            frames += 1
    mix = [[F(3, 5), 0, 0, F(-4, 5)], [0, 1, 0, 0], [0, 0, 1, 0], [F(4, 5), 0, 0, F(3, 5)]]
    moved = mat_mul(mat_mul(mix, m), transpose(mix))
    assert charpoly(moved) == charpoly(m) and charpoly(ptr(moved)) != base
print(f"7. the spectrum of the partial transpose is the same in {frames} frames that respect the parts,")
print("   and changes under a rotation that mixes them")

psi = [F(3, 5), 0, 0, F(4, 5)]
rho = [[x * y for y in psi] for x in psi]
want = [F(1)]
for root in (F(9, 25), F(16, 25), F(12, 25), F(-12, 25)):
    want = [x - root * y for x, y in zip(want + [F(0)], [F(0)] + want)]
assert charpoly(ptr(rho)) == want and charpoly(rho) == [1, -1, 0, 0, 0]
assert F(9, 25) + F(16, 25) + 2 * F(12, 25) == F(7, 5) ** 2
print("   (3/5)|00> + (4/5)|11>: partial transpose has 9/25, 16/25, 12/25, -12/25; they sum in size to (7/5)^2")

N = 14
com = [[(F(1, n * n - m * m) if (m + n) % 2 else F(0)) for n in range(1, N + 1)] for m in range(1, N + 1)]
sign = [[(F((-1) ** m) if m == n else F(0)) for n in range(1, N + 1)] for m in range(1, N + 1)]
assert mat_mul(mat_mul(sign, com), sign) == [[-x for x in row] for row in com]
print("   mirroring a ray reverses the commutators of its modes")

c, sq = F(5, 8), F(3, 8)                       # c^2 - s^2 = 1/4: a pure state
cov = [[c, 0, sq, 0], [0, c, 0, -sq], [sq, 0, c, 0], [0, -sq, 0, c]]
true = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, 1], [0, 0, -1, 0]]
flip = [[0, 1, 0, 0], [-1, 0, 0, 0], [0, 0, 0, -1], [0, 0, 1, 0]]
mirror = [[F(int(i == j) * (-1 if i == 3 else 1)) for j in range(4)] for i in range(4)]
seen = mat_mul(mat_mul(mirror, cov), mirror)
for x in (F(0), F(1), F(-2), F(1, 3), F(5, 2), F(7)):
    def pencil(comm, g):
        return det([[F(comm[i][j]) - x * g[i][j] for j in range(4)] for i in range(4)])
    assert pencil(true, cov) == (1 + x * x / 4) ** 2              # values 1/2, 1/2
    assert pencil(flip, cov) == (1 + x * x / 16) * (1 + x * x)    # values 1/4, 1
    assert pencil(true, seen) == pencil(flip, cov)
print("   two squeezed modes with c = 5/8, s = 3/8: values 1/2, 1/2 become 1/4 and 1, by either route")

for k in range(1, N + 1):
    # x^k = 2^(1-k) sum over j of binom(k, (k - j)/2) T_j(x), half weight at j = 0
    acc = [F(0)] * (k + 1)
    for j in range(k % 2, k + 1, 2):
        w = (F(1, 2) if j == 0 else F(1)) * F(2, 2 ** k)
        binom = 1
        for i in range((k - j) // 2):
            binom = binom * (k - i) // (i + 1)
        for i, coef in enumerate(T[j]):
            acc[i] += w * binom * coef
    assert acc == [F(0)] * k + [F(1)]
for r in (F(1, 7), F(-2, 5), F(3, 4), F(-9, 10)):
    b = 2 * r / (1 + r * r)
    root = (1 - r * r) / (1 + r * r)
    assert root * root == 1 - b * b and r == b / (1 + root)
    for x in (F(-1), F(-1, 3), F(2, 7), F(1)):
        assert 1 + 2 * r * x + r * r == (1 + r * r) * (1 + b * x)
print("   powers in Chebyshev polynomials, and the generating function, behind the covariance of the rays")
print("PASS")
