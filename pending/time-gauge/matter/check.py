#!/usr/bin/env python3
"""Exact checks of the study of varying interactions and of matter that do not use the Lean proofs. Standard library only.

The expanding universe is treated here in the usual way, with one observer at rest and a frame that
does not turn, and not through clock readings. All numbers are exact fractions."""
from fractions import Fraction as F
from itertools import combinations
import random

random.seed(11)
E = [1, -1, -1, -1]
R4 = range(4)


class C:
    """A complex number with exact parts."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a, self.b = F(a), F(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, C) else C(x)

    def __add__(self, o):
        o = C.of(o)
        return C(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        o = C.of(o)
        return C(self.a - o.a, self.b - o.b)

    def __mul__(self, o):
        o = C.of(o)
        return C(self.a * o.a - self.b * o.b, self.a * o.b + self.b * o.a)

    __radd__, __rmul__ = __add__, __mul__

    def __neg__(self):
        return C(-self.a, -self.b)

    def __bool__(self):
        return bool(self.a or self.b)

    def __eq__(self, o):
        return not (self - o)

    def inv(self):
        n = self.a ** 2 + self.b ** 2
        return C(self.a / n, -self.b / n)

    def conj(self):
        return C(self.a, -self.b)

    def size(self):
        return self.a ** 2 + self.b ** 2


def rank(rows):
    m, row = [list(r) for r in rows], 0
    for c in range(len(m[0])):
        q = next((i for i in range(row, len(m)) if m[i][c]), None)
        if q is None:
            continue
        m[row], m[q] = m[q], m[row]
        f = m[row][c].inv()
        m[row] = [x * f if x else x for x in m[row]]
        for i in range(row + 1, len(m)):
            f = m[i][c]
            if f:
                m[i] = [x - f * y if y else x for x, y in zip(m[i], m[row])]
        row += 1
    return row


def mat(rows):
    return [[C.of(x) for x in r] for r in rows]


def mul(x, y):
    return [[sum((x[i][k] * y[k][j] for k in range(len(y))), C(0)) for j in range(len(y[0]))] for i in range(len(x))]


def add(*xs):
    return [[sum((x[i][j] for x in xs), C(0)) for j in range(len(xs[0][0]))] for i in range(len(xs[0]))]


def scale(c, x):
    return [[c * a for a in r] for r in x]


def dag(x):
    return [[x[i][j].conj() for i in range(len(x))] for j in range(len(x[0]))]


def block(a, b, c, d):
    return [r + s for r, s in zip(a, b)] + [r + s for r, s in zip(c, d)]


ONE, NIL = mat([[1, 0], [0, 1]]), mat([[0, 0], [0, 0]])
S = [ONE, mat([[0, 1], [1, 0]]), mat([[0, C(0, -1)], [C(0, 1), 0]]), mat([[1, 0], [0, -1]])]
BACK = [ONE] + [scale(-1, s) for s in S[1:]]   # the matrices of the second part


def rand(n=9):
    return F(random.randint(-n, n), random.randint(1, n))


def nonzero():
    x = rand()
    return x if x else nonzero()


def crand():
    return C(rand(), rand())


# 1. Which constraint can be added to the six idle ones. The unknowns are four matrices M(v) and one N.
boosts = [block(scale(F(1, 2), S[a]), NIL, NIL, scale(F(-1, 2), S[a])) for a in (1, 2, 3)]


def turned(a, v):
    """The boost along the axis a takes the direction v to this one."""
    return {0: a, a: 0}.get(v)


rows_m, rows_n = [], []
for a, g in zip((1, 2, 3), boosts):
    for i in R4:
        for j in R4:
            row = [C(0)] * 16
            for k in R4:
                row[4 * k + j] += g[i][k]
                row[4 * i + k] -= g[k][j]
            rows_n.append(row)
            for v in R4:
                big = [C(0)] * 64
                big[16 * v:16 * v + 16] = row
                w = turned(a, v)
                if w is not None:
                    big[16 * w + 4 * i + j] -= C(1)
                rows_m.append(big)
free_m, free_n = 64 - rank(rows_m), 16 - rank(rows_n)
assert (free_m, free_n) == (2, 2)
print("one more constraint: 2 free numbers with the shifts and 2 without. Together this is Dirac's equation")

# 2. The expanding universe. In the frame of an observer at rest the turn along e_i is the boost H.
#    Einstein's numbers are computed from it, and compared with those of matter.
for k in [F(3, 2), F(2), F(3)] + [abs(nonzero()) + F(1, 7) for _ in range(20)]:
    H = nonzero()
    G = [[[F(0)] * 4 for _ in R4] for _ in R4]
    for i in (1, 2, 3):
        G[i][i][0] = G[i][0][i] = H         # D_i e_0 = H e_i and D_i e_i = H e_0
    prod = lambda x, y: [[sum(x[a][c] * y[c][b] for c in R4) for b in R4] for a in R4]
    riem = {}
    for i, j in combinations(R4, 2):
        a, b = prod(G[i], G[j]), prod(G[j], G[i])
        # H changes as -k H² along e_0, and [e_0, e_i] = -H e_i
        extra = [[(-k * H + H) * G[j][x][y] if i == 0 else F(0) for y in R4] for x in R4]
        r = [[a[x][y] - b[x][y] + extra[x][y] for y in R4] for x in R4]
        riem[i, j], riem[j, i] = r, [[-x for x in q] for q in r]
    ric = [[sum(riem[a, j][a][b] for a in R4 if a != j) for j in R4] for b in R4]
    tot = sum(E[a] * ric[a][a] for a in R4)
    ein = [[ric[a][b] - (tot / 2 * E[a] if a == b else 0) for b in R4] for a in R4]
    u = (3 - k) / (2 * k) * H * H           # the energy of the matter at rest, and φ changes at the rate H
    energy, pressure = H * H / 2 + u, H * H / 2 - u
    want = [[0] * 4 for _ in R4]
    want[0][0] = 2 * k * energy
    for i in (1, 2, 3):
        want[i][i] = 2 * k * pressure
    assert ein == want                      # with this sign matter attracts
    assert 2 * k * energy == 3 * H * H > 0 and pressure == (2 * k - 3) / 3 * energy
    # the energy falls as the universe grows, and as the equation of motion says
    assert 2 * k * (-k * H) * energy == -3 * H * 2 * k * (energy + pressure) / 2
    u_slope = -2 * k * u                    # the change of u with φ
    assert -k * H * H + 3 * H * H + u_slope == 0
print("expanding universe: Einstein's equations hold, with energy above zero. k = 3/2 has no pressure, k = 2 a third")


# 3. States of the pair in this universe, at one reading. The frame turns the two parts by ±H/2.
def left(H, k, i, j):
    """What the curvature does to the first and to the second part."""
    if i == 0:
        c = (1 - k) * H * H / 2
        return scale(c, S[j]), scale(-c, S[j])
    c = add(mul(S[i], S[j]), scale(-1, mul(S[j], S[i])))
    return scale(H * H / 4, c), scale(H * H / 4, c)


def states(H, k, A, B, dA, dB):
    """How many states can obey all ten constraints. A and B are the strengths, dA and dB their change in time."""
    rows = []
    for i, j in combinations(R4, 2):
        x, y = left(H, k, i, j)
        ab = scale(-A * B, add(mul(S[j], BACK[i]), scale(-1, mul(S[i], BACK[j]))))
        ba = scale(-A * B, add(mul(BACK[j], S[i]), scale(-1, mul(BACK[i], S[j]))))
        up, down = (scale(-dA, S[j]), scale(-dB, BACK[j])) if i == 0 else (NIL, NIL)
        rows += block(add(x, ab), up, down, add(y, ba))
    return 4 - rank(rows)


for _ in range(30):
    H, k = nonzero(), abs(nonzero()) + F(1, 7)
    assert states(H, k, H / 2, H / 2, -k * H * H / 2, -k * H * H / 2) == 2
    s = nonzero()
    assert states(H, k, s * H / 2, H / (2 * s), -s * k * H * H / 2, -k * H * H / (2 * s)) == 2
    A, B = nonzero(), nonzero()
    if 4 * A * B != H * H:
        assert states(H, k, A, B, rand(), rand()) == 0
    if k != 1:
        assert states(H, k, A, B, F(0), F(0)) == 0
print("ten constraints: two states if the strengths follow the expansion, 4AB = H², and none otherwise")

# 4. The state that swings, with the hand of a clock at 3/5 and 4/5.
for _ in range(30):
    H, m = nonzero(), nonzero()
    c, s, thin = F(3, 5), F(4, 5), nonzero()
    chi = [[crand()], [crand()]]
    one, two = scale(thin * c, chi), scale(thin * s, chi)
    d_one = scale(thin * (m * s - F(3, 2) * H * c), chi)
    d_two = scale(thin * (-m * c - F(3, 2) * H * s), chi)
    rest_one = [scale(H / 2, mul(S[i], one)) for i in (1, 2, 3)]
    rest_two = [scale(-H / 2, mul(S[i], two)) for i in (1, 2, 3)]
    eq1 = add(d_one, *[scale(-1, mul(BACK[i], x)) for i, x in zip((1, 2, 3), rest_one)])
    eq2 = add(d_two, *[scale(-1, mul(S[i], x)) for i, x in zip((1, 2, 3), rest_two)])
    assert add(eq1, scale(-m, two)) == [[C(0)], [C(0)]] and add(eq2, scale(m, one)) == [[C(0)], [C(0)]]
    n = chi[0][0].size() + chi[1][0].size()
    # the weight in a volume that grows with the universe
    gain = 2 * thin ** 2 * n * (c * (m * s - F(3, 2) * H * c) + s * (-m * c - F(3, 2) * H * s)) + 3 * H * thin ** 2 * n
    assert gain == 0
print("one constraint: the state obeys Dirac's equation, and its whole weight stays the same")


# 5. The two flows together, and the directions in which the weight is positive.
def form(v, w):
    return sum(E[a] * v[a] * w[a] for a in R4)


def flow(w, mats):
    return [(mul(dag(w), mul(x, w))[0][0]).a for x in mats]


for _ in range(300):
    w, z = [[crand()], [crand()]], [[crand()], [crand()]]
    # the flow of each part, with its index raised
    a, b = [E[i] * x for i, x in enumerate(flow(w, BACK))], [E[i] * x for i, x in enumerate(flow(z, S))]
    assert form(a, a) == 0 == form(b, b)
    both = [x + y for x, y in zip(a, b)]
    assert form(both, both) == 4 * mul(dag(w), z)[0][0].size()
    v = [rand() for _ in R4]
    m = add(*[scale(v[i], BACK[i]) for i in R4])
    det = (m[0][0] * m[1][1] - m[0][1] * m[1][0]).a
    positive = m[0][0].a > 0 and det > 0
    assert positive == (v[0] > 0 and form(v, v) > 0)
print("weights: positive exactly along directions slower than light, and each part alone flows at the speed of light")
