#!/usr/bin/env python3
"""Exact checks of the study of broken symmetry that do not use the Lean proofs. Standard library only.

The curvature is computed here from the commutators of a frame, by solving for the turns of the
frame. The timeless states are found by solving linear equations. All numbers are exact fractions."""
from fractions import Fraction as F
from itertools import combinations, product
import random

random.seed(7)
E = [1, -1, -1, -1]
R4 = range(4)
PAIRS = list(combinations(R4, 2))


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


def inverse(x):
    return x.inv() if isinstance(x, C) else 1 / x


def kernel(rows, n):
    """A basis of the vectors with n entries that all rows send to zero."""
    m, pivots, row = [list(r) for r in rows], [], 0
    for c in range(n):
        q = next((i for i in range(row, len(m)) if m[i][c]), None)
        if q is None:
            continue
        m[row], m[q] = m[q], m[row]
        f = inverse(m[row][c])
        m[row] = [x * f for x in m[row]]
        for i in range(len(m)):
            if i != row and m[i][c]:
                f = m[i][c]
                m[i] = [x - f * y for x, y in zip(m[i], m[row])]
        pivots.append(c)
        row += 1
    out = []
    for free in (c for c in range(n) if c not in pivots):
        v = [F(0)] * n
        v[free] = F(1)
        for i, c in enumerate(pivots):
            v[c] = -m[i][free]
        out.append(v)
    return out


def rank(rows, n):
    return n - len(kernel(rows, n)) if rows else 0


def mul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), F(0)) for j in range(len(b[0]))] for i in range(len(a))]


def add(a, b, c=1):
    return [[x + c * y for x, y in zip(r, s)] for r, s in zip(a, b)]


def rot(i, j):
    """The motion y -> E_j y_j e_i - E_i y_i e_j."""
    m = [[F(0)] * 4 for _ in R4]
    m[i][j] += E[j]
    m[j][i] -= E[i]
    return m


# ---- the curvature of a frame with constant commutators c[a][b] = [e_a, e_b]

def curvature(c):
    """The turns w_a of the frame solve w_b e_a - w_a e_b = [e_a, e_b]; the curvature follows."""
    rows, known = [], []
    for a, b in PAIRS:
        for x in R4:
            row = []
            for d in R4:
                for i, j in PAIRS:
                    m = rot(i, j)
                    row.append((m[x][a] if d == b else 0) - (m[x][b] if d == a else 0))
            rows.append([F(v) for v in row])
            known.append(c[a][b][x])
    sol = kernel([r + [-k] for r, k in zip(rows, known)], 25)
    assert len(sol) == 1 and sol[0][24] == 1  # the choice of turns is unique
    w = []
    for a in R4:
        m = [[F(0)] * 4 for _ in R4]
        for n, (i, j) in enumerate(PAIRS):
            m = add(m, rot(i, j), sol[0][6 * a + n])
        w.append(m)
    big = {}
    for a, b in product(R4, R4):
        m = add(mul(w[b], w[a]), mul(w[a], w[b]), -1)
        for d in R4:
            m = add(m, w[d], -c[a][b][d])
        big[a, b] = m
    return w, big


def low(big):
    return {(i, j, a, b): E[a] * big[i, j][a][b] for i, j, a, b in product(R4, repeat=4)}


def ricci(r):
    return [[sum(E[i] * r[i, j, i, m] for i in R4) for m in R4] for j in R4]


def g(i, j):
    return E[i] if i == j else 0


def even(lam):
    return {(i, j, a, b): F(lam) * (g(i, a) * g(j, b) - g(i, b) * g(j, a)) for i, j, a, b in product(R4, repeat=4)}


def wave_frame(al, eps):
    """[e_x,e_k] = al e_k, [e_x,e_n] = (2-al) e_n + eps e_k, [e_x,e_y] = e_y, with light rays e_k and e_n."""
    k, n = [F(1, 2), 0, 0, F(1, 2)], [F(1, 2), 0, 0, F(-1, 2)]
    ak, an = [al * x for x in k], [(2 - al) * y + eps * x for x, y in zip(k, n)]
    c = [[[F(0)] * 4 for _ in R4] for _ in R4]
    for b, v in ((0, add([ak], [an])[0]), (3, add([ak], [an], -1)[0]), (2, [0, 0, F(1), 0])):
        c[1][b], c[b][1] = [F(x) for x in v], [-F(x) for x in v]
    return c


# ---- the pair of two-level systems

def gen(m):
    a, b, c, p, q, r = m[1][0], m[2][0], m[3][0], m[3][2], m[1][3], m[2][1]
    return [[C(c / 2, -r / 2), C((a - q) / 2, (-p - b) / 2)], [C((a + q) / 2, (b - p) / 2), C(-c / 2, r / 2)]]


def operator(lam, v, m):
    """The constraint of the pair for the shift v and the motion m."""
    t, x, y, z = map(F, v)
    s, f = gen(m), F(lam) / 4
    return [s[0] + [C(t + z), C(x, -y)], s[1] + [C(x, y), C(t - z)],
            [C(f * (t - z)), C(-f * x, f * y)] + [-s[0][0].conj(), -s[1][0].conj()],
            [C(-f * x, -f * y), C(f * (t + z))] + [-s[0][1].conj(), -s[1][1].conj()]]


def unit(a):
    return [F(int(a == b)) for b in R4]


NONE = [[F(0)] * 4 for _ in R4]


def leftovers(lam, big):
    return [operator(lam, [0] * 4, add(big[a, b], rot(a, b), -F(lam))) for a, b in PAIRS]


def states(lam, w, big):
    """The states of the pair that can obey all constraints everywhere: what is left over sends them
    to zero, and moving along the frame keeps them in the set."""
    steps = [operator(lam, unit(a), w[a]) for a in R4]
    rows = [r for m in leftovers(lam, big) for r in m]
    while True:
        more = rows + [r for m in steps for r in mul(rows_basis(rows), m)]
        if rank(more, 4) == rank(rows, 4):
            return kernel(rows, 4)
        rows = more


def rows_basis(rows):
    out = []
    for r in rows:
        if rank(out + [r], 4) > len(out):
            out.append(r)
    return out or [[C(0)] * 4]


def symmetric():
    w, big = curvature(wave_frame(F(1), F(0)))
    assert low(big) == even(-1)
    assert len(states(-1, w, big)) == 4
    print("no wave: curvature -1 everywhere, all 4 states of the pair survive")


def wave():
    for al, eps in ((F(5, 2), F(1)), (F(5, 2), F(-3)), (F(1), F(1)), (F(2), F(1)), (F(-1, 2), F(2)), (F(1, 3), F(2, 7))):
        w, big = curvature(wave_frame(al, eps))
        r, ray, side = low(big), [1, 0, 0, -1], [0, (2 - al) * eps, eps / 2, 0]

        def s(a, b):
            return side[a] if a == b else 0
        base = even(-1)
        for (i, j, a, b), v in r.items():
            bump = (ray[i] * ray[a] * s(j, b) - ray[i] * ray[b] * s(j, a) - ray[j] * ray[a] * s(i, b)
                    + ray[j] * ray[b] * s(i, a))
            assert v == base[i, j, a, b] + bump
        extra = (al - F(5, 2)) * eps
        assert ricci(r) == [[-3 * g(j, m) + extra * ray[j] * ray[m] for m in R4] for j in R4]
        found = states(-1, w, big)
        assert len(found) == 1
        first, second = found[0][:2], found[0][2:]
        assert any(first) and any(second)
        assert not sum((C.of(x).conj() * y for x, y in zip(second, first)), C(0))
        size = [sum((C.of(x) * C.of(x).conj()).a for x in part) for part in (first, second)]
        assert size[0] == 4 * size[1]
        # with another curvature in the constraints of the pair nothing survives
        assert not states(-2, w, big) and not states(0, w, big)
    print("wave: the curvature is as stated for 6 choices, Einstein's vacuum equations hold for alpha = 5/2,")
    print("      exactly 1 state of the pair survives, with weights 4:1 in the two parts")


# ---- curvature at one reading

def tensors():
    """All curvatures that the identities allow at one reading, as vectors with 21 entries."""
    index = {}
    for n, (x, y) in enumerate((x, y) for x in range(6) for y in range(x, 6)):
        index[x, y] = index[y, x] = n
    where = {}
    for n, (i, j) in enumerate(PAIRS):
        where[i, j], where[j, i] = (n, 1), (n, -1)

    def entry(v, i, j, a, b):
        if i == j or a == b:
            return F(0)
        (x, s), (y, t) = where[i, j], where[a, b]
        return s * t * v[index[x, y]]
    unit21 = [[F(int(x == y)) for x in range(21)] for y in range(21)]
    rows = [[entry(e, i, j, k, m) + entry(e, j, k, i, m) + entry(e, k, i, j, m) for e in unit21]
            for i, j, k, m in product(R4, repeat=4)]
    basis = kernel(rows, 21)
    assert len(basis) == 20
    return basis, entry


def motions(r):
    """The curvature as motions, from its numbers."""
    big = {}
    for i, j in product(R4, R4):
        big[i, j] = [[E[a] * r[i, j, a, b] for b in R4] for a in R4]
    return big


def turned(r, m):
    """The same curvature seen by another observer."""
    out = r
    for slot in range(4):
        new = {}
        for key in product(R4, repeat=4):
            new[key] = sum(m[key[slot]][x] * out[key[:slot] + (x,) + key[slot + 1:]] for x in R4 if m[key[slot]][x])
        out = new
    return out


def observer():
    """A random change of velocity and direction with exact numbers."""
    m = [unit(a) for a in R4]
    for _ in range(4):
        a, b = random.choice(PAIRS)
        t = F(random.randint(1, 5), random.randint(6, 9))
        s = E[a] * E[b]
        c, d = (1 - s * t * t) / (1 + s * t * t), 2 * t / (1 + s * t * t)
        k = [unit(x) for x in R4]
        k[a][a] = k[b][b] = c
        k[a][b], k[b][a] = d, -s * d
        m = mul(k, m)
    assert mul(mul(m, [[F(g(i, j)) for j in R4] for i in R4]), [list(x) for x in zip(*m)]) == \
        [[F(g(i, j)) for j in R4] for i in R4]
    return m


def generic(lam, r):
    """No sum of planes is multiplied by lam."""
    rows = [[E[k] * E[m] * r[i, j, k, m] - (F(lam) if (i, j) == (k, m) else 0) for k, m in PAIRS] for i, j in PAIRS]
    return not kernel(rows, 6)


def mass():
    """A mass, seen at rest at a distance: 2, -1, -1 in planes with the radius or time, for lam = 0."""
    rest = {(0, 1): F(2), (0, 2): F(-1), (0, 3): F(-1), (2, 3): F(2), (1, 2): F(-1), (1, 3): F(-1)}
    r = {}
    for i, j, a, b in product(R4, repeat=4):
        c = rest.get((min(i, j), max(i, j)), F(0))
        r[i, j, a, b] = c * (g(i, a) * g(j, b) - g(i, b) * g(j, a))
    assert ricci(r) == [[0] * 4 for _ in R4]  # empty space outside the mass
    for _ in range(6):
        s = turned(r, observer())
        assert ricci(s) == [[0] * 4 for _ in R4]
        assert generic(0, s)
        assert not kernel([x for m in leftovers(0, motions(s)) for x in m], 4)
    print("mass: the curvature is generic for 6 observers, and no state of the pair survives")


def random_breaking():
    basis, entry = tensors()
    for _ in range(12):
        coefficients = [F(random.randint(-3, 3)) for _ in basis]
        v = [sum(c * e[n] for c, e in zip(coefficients, basis)) for n in range(21)]
        r = {key: entry(v, *key) for key in product(R4, repeat=4)}
        lam = random.choice((-1, 0, 1))
        assert generic(lam, r)
        assert not kernel([x for m in leftovers(lam, motions(r)) for x in m], 4)
    print("random: 20 numbers describe the curvature at a reading, and for 12 random choices no state survives")


# ---- matter and the loss of idle constraints

def light_only():
    """Quadratic forms that vanish on all light rays."""
    rows = []
    for x, y, z, t in ((1, 0, 0, 1), (-1, 0, 0, 1), (0, 1, 0, 1), (0, -1, 0, 1), (0, 0, 1, 1), (0, 0, -1, 1),
                       (3, 4, 0, 5), (3, 0, 4, 5), (0, 3, 4, 5), (1, 2, 2, 3), (2, 3, 6, 7)):
        v = [t, x, y, z]
        rows.append([F(v[a] * v[b] * (1 if a == b else 2)) for a in R4 for b in range(a, 4)])
    found = kernel(rows, 10)
    assert len(found) == 1
    form = dict(zip([(a, b) for a in R4 for b in range(a, 4)], found[0]))
    assert all(form[a, b] * E[0] == form[0, 0] * g(a, b) for a, b in form)
    print("light: the interval is the only quadratic form that vanishes on all light rays")


def flat(m):
    return [x for r in m for x in r]


def closed(set_):
    n = rank([flat(m) for m in set_], 16)
    return n == rank([flat(m) for m in set_] + [flat(add(mul(a, b), mul(b, a), -1)) for a, b in combinations(set_, 2)], 16)


def mixes(motions_, amounts):
    """The motions with the given amounts of the given ones."""
    return [[[sum(v[n] * m[a][b] for n, m in enumerate(motions_)) for b in R4] for a in R4] for v in amounts]


def keep_ray(motions_):
    """The motions among these that send the light ray (1, 0, 0, 1) to a multiple of itself."""
    ray = [F(1), F(0), F(0), F(1)]
    rows = [[sum(m[a][b] * ray[b] for b in R4) for m in motions_] + [-ray[a]] for a in R4]
    return mixes(motions_, kernel(rows, len(motions_) + 1))


def lost():
    six = [rot(i, j) for i, j in PAIRS]
    assert closed(six)
    for _ in range(40):
        f = [F(random.randint(-2, 2)) for _ in range(6)]
        if any(f):
            assert not closed(mixes(six, kernel([f], 6)))
    four = keep_ray(six)
    assert len(four) == 4 and closed(four)
    # with two dimensions of space, two of the three constraints can hold
    two = keep_ray([rot(0, 1), rot(0, 3), rot(1, 3)])
    assert len(two) == 2 and closed(two)
    print("lost: 5 idle constraints never close in 40 tries, and the 4 that keep a light ray do")


if __name__ == "__main__":
    symmetric()
    wave()
    mass()
    random_breaking()
    light_only()
    lost()
    print("All checks passed.")
