"""What the matrix on the axis means, in exact arithmetic.

The waves are the geometry
  ds^2 = (exp(g) (-dt^2 + dr^2) + r^2 dphi^2) / f + f (dz + A dphi)^2 .
The numbers f and h (the twist, with A_r = r h_t / f^2) belong to the matrix M = [[1, h], [h, f^2 + h^2]] / f.
Values of f and h on the axis are chosen at random, the waves are continued away from the axis as power series, and
the Ricci tensor is computed in smooth coordinates around the axis.

1. The matrix M has determinant one and obeys the equation of the waves, d(r M^-1 dM) = 0.
2. With g_r = r tr((M^-1 M_t)^2 + (M^-1 M_r)^2) / 4 the Ricci tensor vanishes, order by order.
3. With the number 1/2 in the place of 1/4, as printed in the letter of 1997, it does not.
4. On the axis g = 0. A watch that rests there shows the time s with (ds/dt)^2 = 1/f, the first entry of M.
"""
from fractions import Fraction as F
from itertools import product
import random

random.seed(5)
N = 6


# power series: {exponents: coefficient}, with a weight for every variable, up to the total weight `top`
class S:
    __slots__ = ("p", "w", "top")

    def __init__(self, p, w, top):
        self.p, self.w, self.top = {k: v for k, v in p.items() if v and sum(a * b for a, b in zip(k, w)) <= top}, w, top

    def like(self, p, top=None):
        return S(p, self.w, self.top if top is None else top)

    def one(self, c=1):
        return self.like({(0,) * len(self.w): F(c)})

    def __add__(self, o):
        o = o if isinstance(o, S) else self.one(o)
        r = dict(self.p)
        for k, v in o.p.items():
            r[k] = r.get(k, 0) + v
        return self.like(r, min(self.top, o.top))

    __radd__ = __add__

    def __neg__(self):
        return self.like({k: -v for k, v in self.p.items()})

    def __sub__(self, o):
        return self + (-o)

    def __mul__(self, o):
        if not isinstance(o, S):
            return self.like({k: v * o for k, v in self.p.items()})
        r = {}
        for a, v in self.p.items():
            for b, u in o.p.items():
                k = tuple(i + j for i, j in zip(a, b))
                r[k] = r.get(k, 0) + v * u
        return self.like(r, min(self.top, o.top))

    __rmul__ = __mul__

    def d(self, i):
        return self.like({tuple(a - (j == i) for j, a in enumerate(k)): v * k[i] for k, v in self.p.items() if k[i]}, self.top - self.w[i])

    def inv(self):
        c = self.p[(0,) * len(self.w)]
        x, r = self * (-1 / c) + 1, self.one()
        for _ in range(self.top):
            r = r * x + 1
        return r * (1 / c)


# 1. waves as series in t (weight 1) and R = r^2 (weight 2)
def grow(q):
    """The integral over R from the axis."""
    return q.like({(i, j + 1): v / (j + 1) for (i, j), v in q.p.items()}, q.top + 2)


def waves(quarter):
    top = N + 2
    line = lambda c: {(i, 0): F(random.randint(-3, 3), random.randint(1, 3)) for i in range(1, top + 1)} | {(0, 0): F(c)}
    w = (1, 2)
    f, h = S(line(1), w, top), S(line(random.randint(-2, 2)), w, top)
    R = S({(0, 1): F(1)}, w, top)
    dot = lambda a, b: -(a.d(0) * b.d(0)) + 4 * (R * a.d(1) * b.d(1))
    f0, h0 = f, h
    for _ in range(top):  # 4 (R f_R)_R = right side
        i = f.inv()
        a = f.d(0).d(0) + (dot(f, f) - dot(h, h)) * i
        b = h.d(0).d(0) + 2 * (dot(f, h) * i)
        up = lambda q: q.like({(k, j + 1): v / (4 * (j + 1)**2) for (k, j), v in q.p.items()}, top)
        f, h = f0 + up(a), h0 + up(b)
    i = f.inv()
    M = [[i, h * i], [h * i, (f * f + h * h) * i]]
    assert (M[0][0] * M[1][1] - M[0][1] * M[1][0] - 1).p == {}
    V = [[M[1][1], -M[0][1]], [-M[1][0], M[0][0]]]  # the inverse
    prod = lambda X, Y: [[X[a][0] * Y[0][b] + X[a][1] * Y[1][b] for b in (0, 1)] for a in (0, 1)]
    D = lambda k: [[M[a][b].d(k) for b in (0, 1)] for a in (0, 1)]
    P, Q = prod(V, D(0)), prod(V, D(1))
    for a, b in product((0, 1), repeat=2):
        assert (4 * (R * Q[a][b]).d(1) - P[a][b].d(0)).p == {}
    tr = lambda X: (lambda Y: Y[0][0] + Y[1][1])(prod(X, X))
    g = grow((tr(P) + 4 * (R * tr(Q))) * (quarter / 2))  # g_r = 2 r g_R
    A = grow(h.d(0) * i * i * F(1, 2))
    return f, g, A, M


# 2. the geometry in the coordinates t, x, y, z
def lift(q, less=0):
    """A series in t and R, divided by R^less, as a series in t, x, y."""
    r = {}
    for (i, j), v in q.p.items():
        b = F(1)
        n = j - less
        for k in range(n + 1):
            key = (i, 2 * (n - k), 2 * k)
            r[key] = r.get(key, 0) + v * b
            b = b * (n - k) / (k + 1)
    return S(r, (1, 1, 1), N)


def geometry(quarter):
    f, g, A, M = waves(quarter)
    e, x = g.one(), g.one()
    for n in range(1, N + 3):
        x = x * g * F(1, n)
        e = e + x
    i, E, k, a = lift(f.inv()), lift(e), lift(e - e.one(), 1), lift(A, 1)
    f = lift(f)
    X, Y = S({(0, 1, 0): F(1)}, (1, 1, 1), N), S({(0, 0, 1): F(1)}, (1, 1, 1), N)
    u, v, zero = -(a * Y), a * X, f * 0  # A dphi = u dx + v dy
    G = [[-(E * i), zero, zero, zero],
         [zero, i * (k * X * X + 1) + f * u * u, i * k * X * Y + f * u * v, f * u],
         [zero, i * k * X * Y + f * u * v, i * (k * Y * Y + 1) + f * v * v, f * v],
         [zero, f * u, f * v, f]]
    return G, M


def ricci(G):
    n = range(4)
    sign = (-1, 1, 1, 1)
    one = lambda a, b: G[0][0].one(1 if a == b else 0)
    H = [[one(a, b) - sign[a] * G[a][b] for b in n] for a in n]  # the inverse as a series
    I = [[one(a, b) for b in n] for a in n]
    for _ in range(N):
        I = [[sum((H[a][c] * I[c][b] for c in n), one(a, b)) for b in n] for a in n]
    I = [[I[a][b] * sign[b] for b in n] for a in n]
    zero = G[0][0] * 0
    D = lambda q, i: q.d(i) if i < 3 else q.like({}, q.top - 1)
    low = {(a, b, c): (D(G[a][b], c) + D(G[a][c], b) - D(G[b][c], a)) * F(1, 2) for a, b, c in product(n, repeat=3)}
    C = {(a, b, c): sum((I[a][d] * low[d, b, c] for d in n), zero) for a, b, c in product(n, repeat=3)}
    out = []
    for b in n:
        for c in range(b, 4):
            r = zero
            for a in n:
                r = r + D(C[a, b, c], a) - D(C[a, b, a], c)
                for d in n:
                    r = r + C[a, a, d] * C[d, b, c] - C[a, c, d] * C[d, b, a]
            out.append(r)
    return out


for _ in range(3):
    G, M = geometry(F(1, 4))
    R = ricci(G)
    assert all(r.p == {} and r.top == N - 2 for r in R)
    # 4. on the axis
    axis = lambda q: {k[0]: v for k, v in q.p.items() if not any(k[1:]) and k[0] <= N}
    assert axis(-G[0][0]) == axis(M[0][0])
print(f"three pairs of random waves: Einstein's equations hold in every order up to {N - 2}")
print("the square of the rate of a watch on the axis is the first entry of the matrix")
G, M = geometry(F(1, 2))
assert any(r.p for r in ricci(G))
print("with the printed number 1/2 in the place of 1/4 they do not hold")
print("all checks passed")
