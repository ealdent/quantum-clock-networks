#!/usr/bin/env python3
"""Exact checks for frames that respect a division into parts. Integers and fractions only."""
from fractions import Fraction as F
from itertools import product, permutations


# ---------------------------------------------------------------------- matrices
def mm(a, b):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) for j in range(len(b[0]))]
            for i in range(len(a))]


def tr(a):
    return [list(r) for r in zip(*a)]


def eye(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def trace(a):
    return sum(a[i][i] for i in range(len(a)))


def kron(a, b):
    n, m = len(a), len(b)
    return [[a[i][k] * b[j][l] for k in range(n) for l in range(m)]
            for i in range(n) for j in range(m)]


def charpoly(a):
    """Coefficients of det(x - a), highest power first (Faddeev-LeVerrier)."""
    n = len(a)
    coeffs, m = [F(1)], eye(n)
    for k in range(1, n + 1):
        am = mm(a, m)
        c = -trace(am) / k
        coeffs.append(c)
        m = [[am[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


def rank(a):
    a = [list(r) for r in a]
    r = 0
    for c in range(len(a[0])):
        piv = next((i for i in range(r, len(a)) if a[i][c] != 0), None)
        if piv is None:
            continue
        a[r], a[piv] = a[piv], a[r]
        for i in range(len(a)):
            if i != r and a[i][c] != 0:
                f = a[i][c] / a[r][c]
                a[i] = [x - f * y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def reflect(v):
    """Rational orthogonal matrix 1 - 2 v v^T / (v . v)."""
    n, s = len(v), sum(x * x for x in v)
    return [[F(int(i == j)) - F(2 * v[i] * v[j], s) for j in range(n)] for i in range(n)]


def rot(c, s):
    return [[F(c), F(-s)], [F(s), F(c)]]


def orthogonal(a):
    return mm(tr(a), a) == eye(len(a))


def reduced(x):
    return mm(x, tr(x))


def purity(x):
    r = reduced(x)
    return trace(mm(r, r))


def as_matrix(v, n, m):  # vector of the pair, first part's index first
    return [[v[i * m + j] for j in range(m)] for i in range(n)]


def as_vector(x):
    return [e for row in x for e in row]


def apply(u, v):
    return [sum(u[i][j] * v[j] for j in range(len(v))) for i in range(len(u))]


# ----------------------------------- frames on the parts keep the entanglement spectrum
O2 = [rot(F(3, 5), F(4, 5)), rot(F(5, 13), F(12, 13)), rot(F(-8, 17), F(15, 17)),
      reflect([1, 2]), reflect([3, -1]), [[F(0), F(1)], [F(1), F(0)]]]
O3 = [reflect([1, 2, 3]), reflect([2, -1, 1]), mm(reflect([1, 1, 1]), reflect([0, 2, -5])),
      mm(reflect([4, 1, 0]), reflect([1, -3, 2]))]
assert all(orthogonal(a) for a in O2 + O3)

states = {
    (2, 2): [[[F(1), F(2)], [F(-3), F(1, 2)]], [[F(3, 5), F(0)], [F(0), F(4, 5)]],
             [[F(1), F(0)], [F(0), F(0)]], [[F(2, 7), F(-1)], [F(5), F(1, 3)]]],
    (2, 3): [[[F(1), F(0), F(2)], [F(-1, 2), F(3), F(1)]], [[F(1), F(1), F(1)], [F(0), F(2), F(-7)]]],
    (3, 3): [[[F(1), F(2), F(0)], [F(0), F(1, 3), F(-1)], [F(4), F(0), F(1)]],
             [[F(2), F(0), F(0)], [F(0), F(1), F(0)], [F(0), F(0), F(1, 2)]]],
}
spectra = 0
for (n, m), xs in states.items():
    left, right = (O2 if n == 2 else O3), (O2 if m == 2 else O3)
    for x, a, b in product(xs, left, right):
        y = mm(mm(a, x), b)
        assert charpoly(reduced(y)) == charpoly(reduced(x))  # entanglement spectrum
        assert trace(reduced(y)) == trace(reduced(x))  # weight of the reading
        assert purity(y) == purity(x)
        # the same change written on the vector of the pair
        assert as_vector(y) == apply(kron(a, tr(b)), as_vector(x))
        spectra += 1

# ------------------------------------------- two two-level parts and a ticking dial
mix = [[F(3, 5), 0, 0, F(4, 5)], [0, 1, 0, 0], [0, 0, 1, 0], [F(-4, 5), 0, 0, F(3, 5)]]
mix = [[F(e) for e in row] for row in mix]
assert orthogonal(mix)
start = [F(1), F(0), F(0), F(0)]


def history(ticks, v):
    out = [v]
    for u in ticks:
        out.append(apply(u, out[-1]))
    return out


def realign(u):
    """Rows (i, k), columns (j, l) of an operator with rows (i, j) and columns (k, l)."""
    return [[u[2 * i + j][2 * k + l] for j in range(2) for l in range(2)]
            for i in range(2) for k in range(2)]


steps = 5
# ticks that act on each part separately: nothing invariant happens
local_ticks = [kron(O2[k % 6], O2[(2 * k + 1) % 6]) for k in range(steps)]
quiet = [purity(as_matrix(v, 2, 2)) for v in history(local_ticks, start)]
assert quiet == [F(1)] * (steps + 1)
# and such a law is stopped by frames on the parts
run = eye(4)
frames = [eye(4)]
for u in local_ticks:
    run = mm(u, run)
    frames.append(tr(run))
for k, u in enumerate(local_ticks):
    assert mm(mm(frames[k + 1], u), tr(frames[k])) == eye(4)
    assert rank(realign(frames[k + 1])) == 1  # each frame is a product

# a tick that correlates the parts
moving = history([mix] * steps, start)
loud = [purity(as_matrix(v, 2, 2)) for v in moving]
assert loud[:3] == [F(1), F(337, 625), F(334177, 390625)]
assert len(set(loud)) == steps + 1
# frames on the parts, different at every reading, change nothing in that list
seen = 0
for shift in range(6):
    g = [kron(O2[(k + shift) % 6], O2[(3 * k + shift * shift) % 6]) for k in range(steps + 1)]
    framed = [apply(g[k], moving[k]) for k in range(steps + 1)]
    assert [purity(as_matrix(v, 2, 2)) for v in framed] == loud
    assert [charpoly(reduced(as_matrix(v, 2, 2))) for v in framed] == \
        [charpoly(reduced(as_matrix(v, 2, 2))) for v in moving]
    # the framed history obeys the framed law
    for k in range(steps):
        law = mm(mm(g[k + 1], mix), tr(g[k]))
        assert apply(law, framed[k]) == framed[k + 1]
    seen += 1
# the frame that does stop it mixes the parts
power = eye(4)
for k in range(1, steps + 1):
    power = mm(mix, power)
    assert apply(tr(power), moving[k]) == start
    assert rank(realign(tr(power))) > 1
assert rank(realign(mix)) > 1

# ----------------------- what a law fixes and what one history fixes are different
swap = [[F(int((i, j) == (l, k))) for k in range(2) for l in range(2)]
        for i in range(2) for j in range(2)]
assert rank(realign(swap)) == 4  # not a product, so the law has no frame on the parts
flip = [[F(0), F(1)], [F(1), F(0)]]
exchanged = history([swap] * 4, [F(0), F(1), F(0), F(0)])  # first part down, second up
assert [purity(as_matrix(v, 2, 2)) for v in exchanged] == [F(1)] * 5
for k, v in enumerate(exchanged):  # this one history is stopped by flipping both parts on odd readings
    g = kron(flip, flip) if k % 2 else eye(4)
    assert apply(g, v) == exchanged[0]

# ------------------- interaction content of the accumulated relation is invariant
content = 0
for u in (mix, swap, mm(mix, swap), mm(mm(mix, kron(O2[0], O2[3])), mix)):
    r = realign(u)
    base = charpoly(mm(r, tr(r)))
    for a, b, c, d in product(O2[:3], O2[3:], O2[1:3], O2[:2]):
        r2 = realign(mm(mm(kron(a, b), u), kron(c, d)))
        assert charpoly(mm(r2, tr(r2))) == base
        content += 1

# ---------------------------------------- the controlled flip is not a product
cnot = [[int(p[0] == q[0] and p[1] == (q[1] + q[0]) % 2) for q in product(range(2), repeat=2)]
        for p in product(range(2), repeat=2)]
assert mm(cnot, cnot) == [[int(i == j) for j in range(4)] for i in range(4)]
assert rank([[F(e) for e in row] for row in realign(cnot)]) == 2
tried = 0
for p in (2, 3, 5):
    target = [[e % p for e in row] for row in cnot]
    for a in product(range(p), repeat=4):
        for b in product(range(p), repeat=4):
            k = [[(a[2 * i + k_] * b[2 * j + l]) % p for k_ in range(2) for l in range(2)]
                 for i in range(2) for j in range(2)]
            assert k != target
            tried += 1

# ------------------------------------ the two group statements, by exhaustion
S3 = list(permutations(range(3)))


def mul(p, q):
    return tuple(p[q[i]] for i in range(3))


def inv(p):
    out = [0] * 3
    for i, x in enumerate(p):
        out[x] = i
    return tuple(out)


E = (0, 1, 2)
subgroups = [[E], [E, (1, 0, 2)], [E, (1, 2, 0), (2, 0, 1)], S3]
laws = related = 0
for H in subgroups:
    for u in product(S3, repeat=3):
        stopped = any(all(mul(mul(g[k + 1], u[k]), inv(g[k])) == E for k in range(3))
                      for g in product(H, repeat=4))
        assert stopped == all(x in H for x in u)
        laws += 1
    for u, v in product(product(S3, repeat=2), repeat=2):
        by_frames = any(all(v[k] == mul(mul(g[k + 1], u[k]), inv(g[k])) for k in range(2))
                        for g in product(H, repeat=3))
        ru = [E, u[0], mul(u[1], u[0])]
        rv = [E, v[0], mul(v[1], v[0])]
        by_cosets = any(all(mul(mul(rv[n], h), inv(ru[n])) in H for n in range(3)) for h in H)
        assert by_frames == by_cosets
        related += 1

# --------------------------------------- each part in its own picture
pictures = 0
blocks = [[[F(1), F(2)], [F(0), F(1)]], [[F(2), F(1)], [F(1), F(1)]], [[F(1), F(0)], [F(3), F(1)]]]
inverses = [[[F(1), F(-2)], [F(0), F(1)]], [[F(1), F(-1)], [F(-1), F(2)]], [[F(1), F(0)], [F(-3), F(1)]]]
gens = [[[F(0), F(1)], [F(2), F(-1)]], [[F(1), F(1, 2)], [F(0), F(3)]]]
I2 = eye(2)


def add(a, b, sign=1):
    return [[x + sign * y for x, y in zip(r, s)] for r, s in zip(a, b)]


for (a, ai), (b, bi), d1, d2 in product(zip(blocks, inverses), zip(blocks, inverses), gens, gens):
    assert mm(a, ai) == I2 and mm(b, bi) == I2
    d = add(kron(d1, I2), kron(I2, d2))
    g1, g2 = kron(a, I2), kron(I2, b)
    s1 = kron(mm(ai, add(mm(d1, a), mm(a, d1), -1)), I2)  # what the first frame removes
    s2 = kron(I2, mm(bi, add(mm(d2, b), mm(b, d2), -1)))
    assert add(mm(d, g1), mm(g1, d), -1) == mm(g1, s1)
    assert add(mm(d, g2), mm(g2, d), -1) == mm(g2, s2)
    both = mm(g1, g2)
    assert mm(both, add(d, add(s1, s2))) == mm(d, both)
    # a term joining the parts is left over
    joint = kron(gens[0], gens[1])
    assert mm(both, add(d, add(add(s1, s2), joint))) != mm(d, both)
    pictures += 1

# ------------------------------------------- the two-qubit model of the JT clock
# Complex numbers as pairs of fractions. The reading s runs over multiples of a
# quarter turn, so every phase is a power of i.
def cmul(x, y):
    return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def ipow(n):
    return [(F(1), F(0)), (F(0), F(1)), (F(-1), F(0)), (F(0), F(-1))][n % 4]


def cpurity(v):
    """Purity of the first qubit for amplitudes v[2 i + j]."""
    rho = [[(F(0), F(0))] * 2 for _ in range(2)]
    for i, k in product(range(2), repeat=2):
        acc = (F(0), F(0))
        for j in range(2):
            a, b = v[2 * i + j], v[2 * k + j]
            term = cmul(a, (b[0], -b[1]))
            acc = (acc[0] + term[0], acc[1] + term[1])
        rho[i][k] = acc
    return sum(rho[i][k][0] ** 2 + rho[i][k][1] ** 2 for i, k in product(range(2), repeat=2))


still = [[(F(3, 5), F(0)), (F(0), F(0)), (F(0), F(0)), (F(0), F(4, 5))],
         [(F(1, 2), F(0)), (F(1, 2), F(0)), (F(1, 2), F(0)), (F(1, 2), F(0))],
         [(F(1, 3), F(2, 3)), (F(0), F(-1, 3)), (F(1, 3), F(0)), (F(2, 3), F(1, 3))]]
boost = {"sum": (0, 1, 1, 2), "joint": (0, 1, 1, 3)}  # level of the pair 00, 01, 10, 11
jt = {}
for name, levels in boost.items():
    # the frame at reading j is a product exactly when the levels add
    additive = levels[0] + levels[3] == levels[1] + levels[2]
    changes = 0
    for v in still:  # matter still at fixed fractions, seen at fixed affine distance
        seen_at = [cpurity([cmul(ipow(j * n), a) for n, a in zip(levels, v)]) for j in range(4)]
        changes += len(set(seen_at)) > 1
    jt[name] = (additive, changes)
assert jt["sum"] == (True, 0)  # the boost of the model: no reading differs from another
assert jt["joint"][0] is False and jt["joint"][1] > 0  # a boost that joined the qubits would show change

print(f"frames on the parts: {spectra} cases, entanglement spectrum, weight and purity unchanged")
print(f"ticks that act on each part: purity stays 1 over {steps} ticks and frames on the parts stop the law")
print("ticks that correlate the parts: purity 1, 337/625, 334177/390625, ... , "
      f"unchanged by {seen} families of frames on the parts")
print("the frame that stops that history is not a product at any reading")
print("exchange of the parts: the law has no frame on the parts, one of its histories has")
print(f"interaction content of four operators: unchanged in {content} cases")
print(f"controlled flip: no product of two matrices over the fields of 2, 3 and 5 elements, {tried} pairs")
print(f"permutations of three things, four subgroups: {laws} laws and {related} pairs of laws, "
      "both group statements hold")
print(f"each part in its own picture: {pictures} cases, the sum is removed and a joint term is not")
print("two-qubit JT model: with the boost a sum over the qubits their entanglement is the same at every "
      f"reading under both rules; with a joint level it would change for {jt['joint'][1]} of {len(still)} vectors")
