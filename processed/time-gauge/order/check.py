"""Exact arithmetic over the Gaussian rationals. No floating point.

The readings are shuffled and every block is hidden behind frames on the
parts before any rule is applied, so the rules see names without meaning.
"""
from fractions import Fraction as F
from itertools import permutations
from random import Random

rng = Random(20261225)


class C:
    """A Gaussian rational."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=0):
        self.re, self.im = F(re), F(im)

    def __add__(self, o):
        return C(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return C(self.re - o.re, self.im - o.im)

    def __mul__(self, o):
        return C(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def __eq__(self, o):
        return self.re == o.re and self.im == o.im

    def conj(self):
        return C(self.re, -self.im)

    def size(self):
        return self.re ** 2 + self.im ** 2

    def over(self, o):
        d = o.size()
        w = self * o.conj()
        return C(w.re / d, w.im / d)


O, ONE, I = C(0), C(1), C(0, 1)


def mul(a, b):
    out = []
    for row in a:
        line = []
        for j in range(len(b[0])):
            s = O
            for x, r in zip(row, b):
                if x.re or x.im:
                    s = s + x * r[j]
            line.append(s)
        out.append(line)
    return out


def dag(a):
    return [[a[i][j].conj() for i in range(len(a))] for j in range(len(a[0]))]


def tr(a):
    s = O
    for i in range(len(a)):
        s = s + a[i][i]
    return s


def scale(z, a):
    return [[z * x for x in r] for r in a]


def plus(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def kron(a, b):
    return [[a[i][k] * b[j][l] for k in range(2) for l in range(2)]
            for i in range(2) for j in range(2)]


def eye(n):
    return [[ONE if i == j else O for j in range(n)] for i in range(n)]


PX = [[O, ONE], [ONE, O]]
PY = [[O, C(0, -1)], [I, O]]
PZ = [[ONE, O], [O, C(-1)]]
AXES = (PX, PY, PZ)
EPS = [[O, ONE], [C(-1), O]]
FORM = kron(EPS, EPS)


def angle(p, q):
    """cos and sin of the angle with tangent of its half equal to p/q."""
    d = F(p * p + q * q)
    return (q * q - p * p) / d, 2 * p * q / d


def add(u, v):
    return u[0] * v[0] - u[1] * v[1], u[1] * v[0] + u[0] * v[1]


def times(n, u):
    out = (F(1), F(0))
    for _ in range(abs(n)):
        out = add(out, u if n > 0 else (u[0], -u[1]))
    return out


def rot(axis, u):
    """cos - i sin P x P for one axis."""
    return plus(scale(C(u[0]), eye(4)), scale(C(0, -u[1]), kron(axis, axis)))


def law(n, angles):
    """n ticks. One tick turns by the given angle about each axis."""
    out = eye(4)
    for axis, u in zip(AXES, angles):
        out = mul(out, rot(axis, times(n, u)))
    return out


def one_part():
    """A random unitary on one part, with rational entries."""
    out = eye(2)
    for axis in rng.sample(AXES, 3):
        u = angle(rng.randint(1, 5), rng.randint(1, 5))
        out = mul(out, plus(scale(C(u[0]), eye(2)), scale(C(0, -u[1]), axis)))
    u = angle(rng.randint(1, 5), rng.randint(1, 5))
    return scale(C(*u), out)


def frame():
    return kron(one_part(), one_part())


def realign(u):
    return [[u[2 * i + j][2 * k + l] for j in range(2) for l in range(2)]
            for i in range(2) for k in range(2)]


def joint(r):
    """Sum of the squared sizes of the two-by-two minors, from its definition."""
    s = F(0)
    for a in r:
        for b in r:
            for k in range(len(a)):
                for l in range(len(a)):
                    s += (a[k] * b[l] - a[l] * b[k]).size()
    return s


def joint_trace(r):
    g = mul(r, dag(r))
    t = tr(g)
    v = C(2) * t * t - C(2) * tr(mul(g, g))
    assert v.im == 0
    return v.re


def content(u):
    return joint(realign(u))


def det(a):
    a = [r[:] for r in a]
    out = ONE
    for c in range(len(a)):
        p = next((r for r in range(c, len(a)) if a[r][c].size()), None)
        if p is None:
            return O
        if p != c:
            a[c], a[p] = a[p], a[c]
            out = C(-1) * out
        out = out * a[c][c]
        for r in range(c + 1, len(a)):
            f = a[r][c].over(a[c][c])
            a[r] = [x - f * y for x, y in zip(a[r], a[c])]
    return out


def sense(u):
    t = [list(r) for r in zip(*u)]
    tau = tr(mul(mul(mul(t, FORM), u), FORM))
    return -(tau * tau).over(det(u)).im


def hide(world):
    """Shuffle the names, then put a frame on the parts at every reading."""
    names = list(range(len(world)))
    rng.shuffle(names)
    return names, [mul(frame(), world[k]) for k in names]


def blocks(world):
    return [[mul(a, dag(b)) for b in world] for a in world]


def between(sep, i, j, k):
    return sep[i][j] < sep[i][k] and sep[j][k] < sep[i][k]


count = {}


def did(what, n=1):
    count[what] = count.get(what, 0) + n


# 1. The numbers do not change under frames on the parts.
SMALL = angle(1, 40)
for _ in range(12):
    u = law(rng.randint(1, 5), [angle(1, rng.randint(9, 20)) for _ in range(3)])
    v = mul(mul(frame(), u), frame())
    assert content(u) == content(v) == joint_trace(realign(u))
    assert sense(u) == sense(v)
    did("blocks behind frames on both sides, same content and sense")

# 2. Closed forms.
for n in range(1, 8):
    s = times(2 * n, SMALL)[1]
    for axis in range(3):
        a = [(F(1), F(0))] * 3
        a[axis] = SMALL
        assert content(law(n, a)) == 16 * s * s
        did("one strength: content is 16 sin(2ct)^2")
for _ in range(20):
    a = [angle(rng.choice((-1, 1)) * rng.randint(1, 3), rng.randint(7, 19)) for _ in range(3)]
    n = rng.choice((-2, -1, 1, 2))
    want = F(4)
    for u in a:
        want *= times(4 * n, u)[1]
    assert sense(law(n, a)) == want
    did("three strengths: sense is a product of three sines")

# 3. The constraint: every pair of readings joined with the same weight.
N = 5
world = [law(n, [SMALL] * 3) for n in (0, 1, 2, 3, 4)]
B = blocks(world)
P = [[C(F(1, N)) * B[l][k][i][j] for k in range(N) for j in range(4)]
     for l in range(N) for i in range(4)]
assert mul(P, P) == P == dag(P) and tr(P) == C(4)
for l in range(N):
    for k in range(N):
        assert mul(B[l][k], dag(B[l][k])) == eye(4)
        did("blocks of the constraint, each 1/N times a unitary")
plain = [mul(dag(v), v) for v in world]
assert all(b == eye(4) for r in blocks(plain) for b in r)
did("undivided system: one frame makes every block the identity", N * N)

# 4. The rule recovers the order from shuffled names behind frames.
TICKS = (0, 1, 3, 4, 7, 9)
for angles in ([(F(1), F(0)), (F(1), F(0)), SMALL], [SMALL, SMALL, (F(1), F(0))], [SMALL] * 3):
    for _ in range(3):
        names, seen = hide([law(n, angles) for n in TICKS])
        sep = [[content(b) for b in r] for r in blocks(seen)]
        R = range(len(TICKS))
        for i, j, k in permutations(R, 3):
            assert between(sep, i, j, k) == (names[i] < names[j] < names[k]
                                             or names[i] > names[j] > names[k])
            did("triples: which reading lies between, from content")
        gaps = {}
        for i in R:
            for j in R:
                gaps.setdefault(sep[i][j], set()).add(abs(TICKS[names[i]] - TICKS[names[j]]))
        assert all(len(g) == 1 for g in gaps.values())
        did("sets of pairs with equal content, all equally long", len(gaps))

# 5. No interaction: every renaming is a symmetry.
for _ in range(3):
    a, b = one_part(), one_part()
    tick = kron(a, b)
    w = [eye(4)]
    for _ in range(3):
        w.append(mul(tick, w[-1]))
    for s in permutations(range(4)):
        g = [mul(w[s[k]], dag(w[k])) for k in range(4)]
        assert all(content(x) == 0 for x in g)
        assert all(mul(g[k], w[k]) == w[s[k]] for k in range(4))
        did("no interaction: renamings that are symmetries")

# 6. Direction. Three strengths: read off. One zero: turned round by a frame.
for sign in (1, -1):
    up = [(SMALL[0], sign * SMALL[1]), SMALL, SMALL]
    names, seen = hide([law(n, up) for n in TICKS])
    for l in range(len(TICKS)):
        for k in range(len(TICKS)):
            s = sign * sense(mul(seen[k], dag(seen[l])))
            assert (s > 0) == (names[l] < names[k])
            did("pairs: which reading comes later, from sense")
for zero in range(3):
    a = [SMALL, angle(1, 23), angle(1, 17)]
    a[zero] = (F(1), F(0))
    f = kron(AXES[zero], eye(2))
    for n in range(1, 6):
        assert mul(mul(f, law(n, a)), dag(f)) == law(-n, a)
        assert sense(law(n, a)) == 0
        did("one strength zero: ticks reversed by a frame on one part")

# 7. Three axes: every pair interacts, all separations equal, turned round by a frame.
u = (F(3, 5), F(4, 5))
w = [rot(axis, u) for axis in AXES]
seps = {content(mul(a, dag(b))) for a in w for b in w if a is not b}
assert len(seps) == 1 and min(seps) > 0
h = F(1, 2)
cyc = [[C(h, -h), C(-h, -h)], [C(h, -h), C(h, h)]]
both = kron(cyc, cyc)
assert mul(both, dag(both)) == eye(4)
assert [mul(mul(both, x), dag(both)) for x in w] == [w[1], w[2], w[0]]
did("three axes: interacting readings that no rule orders")

# 8. Too long a range: the parts come back.
quarter = (F(0), F(1))
back = law(1, [(F(1), F(0)), (F(1), F(0)), quarter])
assert content(back) == 0
mid = angle(2, 5)          # past the turning point at a quarter of a half turn
late = add(quarter, (mid[0], -mid[1]))
assert content(rot(PZ, mid)) == content(rot(PZ, late)) and mid != late
did("one strength: content returns to zero after a quarter turn")

# 9. One solution. From 00 under XX the entanglement orders the readings.
start = [[ONE], [O], [O], [O]]
names, seen = hide([law(n, [SMALL, (F(1), F(0)), (F(1), F(0))]) for n in TICKS])
vals = []
for v, k in zip(seen, names):
    x = mul(v, start)
    t = joint([[x[0][0], x[1][0]], [x[2][0], x[3][0]]])
    assert t == times(2 * TICKS[k], SMALL)[1] ** 2
    vals.append(t)
for i in range(len(TICKS)):
    for j in range(len(TICKS)):
        assert (vals[i] < vals[j]) == (names[i] < names[j])
        did("pairs: order from the entanglement of one solution")

for what, n in count.items():
    print(f"{n:5d}  {what}")
print("PASS: exact arithmetic")
