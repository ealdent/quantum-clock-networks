"""Exact arithmetic over the Gaussian rationals. No floating point.

Readings are shuffled and hidden behind random frames on the parts before a
rule is applied. The rule sees only how different two readings are.
"""
from fractions import Fraction as F
from itertools import combinations, permutations
from random import Random

rng = Random(20261225)
Z4 = range(4)


def mul(a, b):
    out = []
    for r in a:
        row = []
        for j in Z4:
            x = y = F(0)
            for (p, q), (u, v) in zip(r, (b[k][j] for k in Z4)):
                if p or q:
                    x += p * u - q * v
                    y += p * v + q * u
            row.append((x, y))
        out.append(row)
    return out


def dag(a):
    return [[(a[j][i][0], -a[j][i][1]) for j in Z4] for i in Z4]


def kron(a, b):
    def m(x, y):
        return x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0]
    return [[m(a[i // 2][j // 2], b[i % 2][j % 2]) for j in Z4] for i in Z4]


def real(rows):
    return [[(F(x), F(0)) for x in r] for r in rows]


ID, PX, PZ = real([[1, 0], [0, 1]]), real([[0, 1], [1, 0]]), real([[1, 0], [0, -1]])
PY = [[(F(0), F(0)), (F(0), F(-1))], [(F(0), F(1)), (F(0), F(0))]]
ONE = kron(ID, ID)
XX, YY, ZZ, ZI, IZ = kron(PX, PX), kron(PY, PY), kron(PZ, PZ), kron(PZ, ID), kron(ID, PZ)


def small(t):
    """cos and sin of the angle whose half has tangent t."""
    t = F(t)
    return (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)


def turn(P, t, k=1):
    """exp(-i k angle P) for P with square one."""
    c, s = small(t)
    if k < 0:
        s, k = -s, -k
    a, b = F(1), F(0)
    for _ in range(k):
        a, b = a * c - b * s, a * s + b * c
    # a - i b P
    return [[(a * ONE[i][j][0] + b * P[i][j][1], -b * P[i][j][0]) for j in Z4] for i in Z4]


def product(ms):
    out = ONE
    for m in ms:
        out = mul(out, m)
    return out


def content(u):
    """Twice (tr G)^2 - tr G^2, with G = R R^dag and R the realigned block."""
    r = [[u[i // 2 * 2 + j // 2][i % 2 * 2 + j % 2] for j in Z4] for i in Z4]
    g = mul(r, dag(r))
    t = sum(g[i][i][0] for i in Z4)
    return 2 * t * t - 2 * sum(g[i][j][0] ** 2 + g[i][j][1] ** 2 for i in Z4 for j in Z4)


def gap(v, w):
    return content(mul(v, dag(w)))


def local():
    """A random unitary that acts on each part separately."""
    def one():
        P = rng.choice((PX, PY, PZ))
        c, s = small(F(rng.randint(-9, 9), rng.randint(1, 9)))
        return [[(c * ID[i][j][0] + s * P[i][j][1], -s * P[i][j][0]) for j in (0, 1)] for i in (0, 1)]
    return kron(one(), one())


def hidden(world):
    """Shuffle the readings, hide each behind a frame, and change the basis
    of the space of solutions."""
    names = list(range(len(world)))
    rng.shuffle(names)
    w = product([local(), turn(XX, F(1, 3)), local()])
    return names, [product([local(), world[k], w]) for k in names]


def table(vs):
    d = [[F(0)] * len(vs) for _ in vs]
    for i, j in combinations(range(len(vs)), 2):
        d[i][j] = d[j][i] = gap(vs[i], vs[j])
    return d


def nearer(d, i, j, k):
    return d[i][j] < d[i][k] and d[j][k] < d[i][k]


def btw(t, i, j, k):
    return t[i] < t[j] < t[k] or t[k] < t[j] < t[i]


STEP = F(1, 60)

# 1. Three constraints, one interaction: ZZ, ZI, IZ. One number orders the readings.
triples = same = 0
for _ in range(3):
    ks = [(z, rng.randint(-9, 9), rng.randint(-9, 9)) for z in (0, 2, 3, 3, 7, 9)]
    world = [product([turn(ZZ, STEP, a), turn(ZI, STEP, b), turn(IZ, STEP, c)]) for a, b, c in ks]
    names, vs = hidden(world)
    d, t = table(vs), [ks[k][0] for k in names]
    for i, j, k in permutations(range(len(vs)), 3):
        assert nearer(d, i, j, k) == btw(t, i, j, k)
        triples += 1
    for i, j in combinations(range(len(vs)), 2):
        assert (d[i][j] == 0) == (t[i] == t[j])
        same += d[i][j] == 0
assert same == 3
print(f"one interaction among three constraints: {triples} triples in line, {same} pairs of readings alike")

# 2. Two interactions: XX and ZZ. One reading walks round another. All three
# readings differ at every step, and yet the middle one changes.
ROUND = [(0, 0), (0, 1), (0, 2), (1, 2), (2, 2), (2, 1), (2, 0)]


def walk(first, second, fine):
    """Middle of the three and least gap at each step, from left of z to right of z."""
    def at(p):
        return mul(turn(first, STEP / fine, p[0]), turn(second, STEP / fine, p[1]))
    y, z = at((-1, 0)), at((1, 0))
    out = []
    for p in ROUND:
        x = at(p)
        d = table([y, x, z])
        mids = [name for name, (i, j, k) in
                {"x": (0, 1, 2), "z": (0, 2, 1), "y": (1, 0, 2)}.items() if nearer(d, i, j, k)]
        out.append((mids, min(d[0][1], d[1][2], d[0][2])))
    return out


for fine in (1, 10, 100):
    w = walk(XX, ZZ, fine)
    assert w[0][0] == ["x"] and w[-1][0] == ["z"] and all(g > 0 for _, g in w)
    # the same walk with one interaction has to pass through the other reading
    v = walk(ZZ, ZI, fine)
    assert v[0][0] == ["x"] and v[-1][0] == ["z"] and any(g == 0 for _, g in v)
print("two interactions: the middle changes on a walk where all readings differ, at three scales;")
print("  with one interaction the same walk passes a reading that cannot be told from the other")

# 3. The law from the conditions. Sixteen steps of one law, with a part on
# each side as well. The names, the frames of the gap and the unit are hidden.
tick = product([turn(ZZ, F(1, 200)), turn(ZI, F(1, 90)), turn(IZ, F(1, 70))])
start = product([local(), turn(XX, F(1, 5)), local()])
line = [start]
for _ in range(16):
    line.append(mul(tick, line[-1]))
names = list(range(17))
rng.shuffle(names)
vs = [line[k] for k in names]
d = table(vs)


def change(vs, i, j):
    return mul(vs[j], dag(vs[i]))


halves = 0
for i, k in combinations(range(17), 2):
    for j in range(17):
        if d[i][j] == d[j][k]:
            assert change(vs, i, j) == change(vs, j, k)
            halves += 1
number = {}
a, b = max(combinations(range(17), 2), key=lambda p: d[p[0]][p[1]])
number[a], number[b] = F(0), F(1)
todo = [(a, b)]
while todo:
    i, k = todo.pop()
    mid = [j for j in range(17) if d[i][j] == d[j][k]]
    if mid:
        number[mid[0]] = (number[i] + number[k]) / 2
        todo += [(i, mid[0]), (mid[0], k)]
assert len(number) == 17
way = 1 if names[a] == 0 else -1
for i in range(17):
    assert number[i] * 16 == (names[i] if way == 1 else 16 - names[i])
powers = {0: ONE}
for k in range(1, 17):
    powers[k] = mul(powers[k - 1], tick)
    powers[-k] = dag(powers[k])
for i in range(17):
    for j in range(17):
        assert change(vs, i, j) == powers[way * int((number[j] - number[i]) * 16)]
print(f"the law: {halves} halves are equal changes, 17 numbers and 289 changes recovered from differences alone")

# 4. Control: in line without one law. Eight steps by XX and then eight by ZZ.
bent = [ONE]
for k in range(16):
    bent.append(mul(turn(XX if k < 8 else ZZ, F(1, 200)), bent[-1]))
d = table(bent)
assert all(nearer(d, i, j, k) == btw(list(range(17)), i, j, k) for i, j, k in permutations(range(17), 3))
assert d[0][8] == d[8][16] and change(bent, 0, 8) != change(bent, 8, 16)
print("control: a bent path is in line, and its two equal halves are different changes")

# 5. Control: no interaction. Nothing differs, so there is nothing to order.
still = [product([turn(ZI, F(1, 9), rng.randint(-9, 9)), turn(IZ, F(1, 7), rng.randint(-9, 9))])
         for _ in range(5)]
assert all(g == 0 for r in table(still) for g in r)
print("control: without interaction every difference is zero")

# 6. The three-axis example of the order study is three readings in a family
# with three interactions, XX, YY and ZZ. All three pairs tie.
axes = [turn(P, F(1, 2)) for P in (XX, YY, ZZ)]
d = table(axes)
assert d[0][1] == d[1][2] == d[0][2] > 0
print("control: the three axes tie")
print("PASS")
