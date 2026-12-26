#!/usr/bin/env python3
"""Exact checks for the relativity study. No Lean result is used here."""
from fractions import Fraction as F
from itertools import combinations, product
import random

random.seed(20261226)


# --- linear algebra over the rationals -------------------------------------------------
def reduce(rows):
    """Row-reduced basis of the span."""
    M, out, c = [list(map(F, r)) for r in rows], [], 0
    width = len(M[0]) if M else 0
    while M and c < width:
        p = next((i for i, r in enumerate(M) if r[c]), None)
        if p is None:
            c += 1
            continue
        lead = M.pop(p)
        lead = [x / lead[c] for x in lead]
        M = [[a - r[c] * b for a, b in zip(r, lead)] if r[c] else r for r in M]
        out = [[a - r[c] * b for a, b in zip(r, lead)] if r[c] else r for r in out] + [lead]
        M = [r for r in M if any(r)]
        c += 1
    return out


def generated(rows, bracket):
    """The smallest closed set that contains the rows."""
    B = reduce(rows)
    while True:
        C = reduce(B + [bracket(a, b) for a, b in combinations(B, 2)])
        if len(C) == len(B):
            return B
        B = C


# --- 1. flat space and time ------------------------------------------------------------
def cross(a, b):
    return [a[1]*b[2] - a[2]*b[1], a[2]*b[0] - a[0]*b[2], a[0]*b[1] - a[1]*b[0]]


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def matrix(v, eps):
    """The constraint v = (energy, p, j, k) as a 5 x 5 matrix acting on (t, x, y, z, 1)."""
    h, p, j, k = v[0], v[1:4], v[4:7], v[7:]
    return [[0, eps*k[0], eps*k[1], eps*k[2], h],
            [k[0], 0, -j[2], j[1], p[0]],
            [k[1], j[2], 0, -j[0], p[1]],
            [k[2], -j[1], j[0], 0, p[2]],
            [0, 0, 0, 0, 0]]


def mul(A, B):
    return [[sum(a*b for a, b in zip(r, c)) for c in zip(*B)] for r in A]


def flat(eps):
    """Commutators as matrix commutators, read back in the coordinates of v."""
    def bracket(v, w):
        A, B = matrix(v, eps), matrix(w, eps)
        C = [[a - b for a, b in zip(r, s)] for r, s in zip(mul(A, B), mul(B, A))]
        return [C[0][4], C[1][4], C[2][4], C[3][4], C[3][2], C[1][3], C[2][1], C[1][0], C[2][0], C[3][0]]
    return bracket


def formula(eps):
    """The commutators in Flat.lean."""
    def bracket(v, w):
        h, p, j, k, H, P, J, K = v[0], v[1:4], v[4:7], v[7:], w[0], w[1:4], w[4:7], w[7:]
        return ([eps*(dot(k, P) - dot(K, p))]
                + [a - b + H*c - h*d for a, b, c, d in zip(cross(j, P), cross(J, p), k, K)]
                + [a - eps*b for a, b in zip(cross(j, J), cross(k, K))]
                + [a - b for a, b in zip(cross(j, K), cross(J, k))])
    return bracket


unit = [[F(int(i == t)) for t in range(10)] for i in range(10)]
H, P1, P2, P3, J1, J2, J3, K1, K2, K3 = unit
neg = lambda v: [-a for a in v]
add = lambda *v: [sum(c) for c in zip(*v)]

# Up to the convention for the order of two moves, the matrices obey the formula.
for eps in (F(1), F(1, 9), F(0), F(-1)):
    f, g = flat(eps), formula(eps)
    for v, w in product(unit, unit):
        assert f(v, w) == g(v, w), (eps, v, w)
print("flat: the commutators in Flat.lean are those of 5 x 5 matrices acting on (t, x, y, z, 1)")

pool = unit + [add(K1, J2), add(K1, neg(J2)), add(K2, J1), add(K2, neg(J1)), add(H, P3), add(H, neg(P3)),
               add(P1, J1), add(K3, J3), add(H, J3), add(H, K1)]
missing = {}
for eps, name in ((F(1), "c = 1"), (F(1, 9), "c = 3"), (F(0), "c infinite")):
    seen, energy = {}, {}
    for size in (1, 2, 3, 4, 5):
        picks = list(combinations(pool, size))
        for pick in picks if len(picks) <= 600 else random.sample(picks, 600):
            B = generated(pick, formula(eps))
            gap = 10 - len(B)
            seen[gap] = seen.get(gap, 0) + 1
            if len(reduce(B + [H])) > len(B):
                energy[gap] = energy.get(gap, 0) + 1
    missing[name] = set(seen), set(energy)
    print(f"flat, {name}: numbers of missing constraints found {sorted(seen)}; "
          f"with the energy missing {sorted(energy)}")
assert 1 not in missing["c = 1"][0] and 1 not in missing["c = 3"][0]
assert min(missing["c = 1"][1]) == 3
newton = generated([P1, P2, P3, J1, J2, J3, K1, K2, K3], formula(F(0)))
assert len(newton) == 9
assert len(generated([P1, P2, P3, J1, J2, J3, K1, K2, K3], formula(F(1)))) == 10
print("flat: momentum, rotation and velocity are closed for c infinite, and generate the energy for c finite")
# Dirac's forms: what keeps a plane of light, a moment of one observer, and a point.
front = [add(H, neg(P3)), P1, P2, J3, K3, add(K1, J2), add(K2, neg(J1))]
for name, free, size in (("front", front, 7), ("instant", [P1, P2, P3, J1, J2, J3], 6), ("point", [J1, J2, J3, K1, K2, K3], 6)):
    closed = generated(free, formula(F(1)))
    assert len(closed) == size and len(reduce(closed + [H])) == size + 1, name
print("flat: Dirac's front, instant and point forms have 7, 6 and 6 of the ten free of interaction")

# With one direction of space there are no rotations, and one missing constraint is possible.
line_of_light = generated([add(H, P1), K1], formula(F(1)))
assert len(line_of_light) == 2 and len(generated([H, P1, K1], formula(F(1)))) == 3
assert len(reduce(line_of_light + [H])) == 3
print("flat: with one direction of space, energy + momentum and velocity are closed: one of three is missing")

# --- 2. half-turns and time --------------------------------------------------------------
I5 = [[F(int(i == j)) for j in range(5)] for i in range(5)]


def shift(t, x, y, z):
    M = [r[:] for r in I5]
    for i, a in enumerate((t, x, y, z)):
        M[i][4] = F(a)
    return M


def boost(eps, u, g):
    """u is the velocity times g, and g*g = 1 + eps*u*u."""
    assert g*g == 1 + eps*u*u
    M = [r[:] for r in I5]
    M[0][0], M[0][1], M[1][0], M[1][1] = F(g), eps*u, F(u), F(g)
    return M


def turn(axis):
    M = [r[:] for r in I5]
    for i in {1, 2, 3} - {axis}:
        M[i][i] = F(-1)
    return M


def word(*Ms):
    out = I5
    for M in Ms:
        out = mul(out, M)
    return out


Tz = turn(3)
for eps, u, g in ((F(1), F(3, 4), F(5, 4)), (F(1, 9), F(9, 4), F(5, 4)), (F(0), F(3, 4), F(1))):
    B, Bi = boost(eps, u, g), boost(eps, -u, g)
    assert word(B, Bi) == I5
    half = lambda a: word(shift(0, a, 0, 0), Tz, shift(0, -a, 0, 0))   # a half-turn about another axis
    assert word(half(F(2)), half(F(2))) == I5
    move = word(half(F(2)), Tz)                                         # two half-turns
    assert move == shift(0, 4, 0, 0)
    seen_moving = word(B, move, Bi)                                     # the same two, for a moving observer
    back = word(half(F(-2)*g), Tz)
    net = word(seen_moving, back)                                       # four half-turns in all
    assert net == shift(eps*u*4, 0, 0, 0)
    print(f"half-turns: with 1/c^2 = {eps}, four of them make a shift in time by {eps*u*4}")

# With c infinite no product of half-turns, whatever the axes and the observers, shifts time.
for _ in range(400):
    M = I5
    for _ in range(6):
        u, a = F(random.randint(-5, 5), 3), [F(random.randint(-9, 9), 2) for _ in range(4)]
        g = word(shift(*a), boost(F(0), u, F(1)))
        gi = word(boost(F(0), -u, F(1)), shift(*[-x for x in a]))
        assert word(g, gi) == I5
        M = word(M, g, turn(random.choice((1, 2, 3))), gi)
    assert M[0] == I5[0]
print("half-turns: with c infinite, 400 random products of six of them leave the time alone")


# Two events too far apart for light are exchanged by a move. For 3 units of time and 5 of distance:
at = lambda M, v: [sum(a*b for a, b in zip(r, v)) for r in M]
here, there = [F(0)]*4 + [F(1)], [F(3), F(5), F(0), F(0), F(1)]
swap2 = word(boost(F(1), F(3, 4), F(5, 4)), shift(0, 4, 0, 0), Tz, boost(F(1), F(-3, 4), F(5, 4)))
assert at(swap2, here) == there and at(swap2, there) == here
# For 5 units of time and 3 of distance no move does this: later stays later.
near = [F(5), F(3), F(0), F(0), F(1)]
rational = [(F(n*n - m*m, 2*n*m), F(n*n + m*m, 2*n*m)) for n, m in ((2, 1), (1, 2), (3, 1), (1, 3), (3, 2), (2, 3))]
for _ in range(400):
    M = I5
    for _ in range(5):
        u, g = random.choice(rational)
        M = word(M, shift(*[F(random.randint(-9, 9), 2) for _ in range(4)]), turn(random.choice((1, 2, 3))),
                 boost(F(1), u, g))
    p, q_ = at(M, here), at(M, near)
    assert q_[0] > p[0]
    assert (q_[0] - p[0])**2 - sum((a - b)**2 for a, b in zip(q_[1:4], p[1:4])) == 16
print("events: 3 apart in time and 5 in space can be exchanged; 5 and 3 stay in order under 400 random moves")


# --- 3. polynomials: spacetime and the constraints on a slice -----------------------------
class Poly(dict):
    """Polynomials in three variables, as {exponents: coefficient}."""
    def __add__(s, o):
        r = Poly(s)
        for m, c in o.items():
            r[m] = r.get(m, 0) + c
        return Poly({m: c for m, c in r.items() if c})

    def __mul__(s, o):
        if not isinstance(o, dict):
            return Poly({m: c*o for m, c in s.items() if o})
        r = Poly()
        for (m, c), (k, d) in product(s.items(), o.items()):
            e = tuple(a + b for a, b in zip(m, k))
            r[e] = r.get(e, 0) + c*d
        return Poly({m: c for m, c in r.items() if c})

    def __sub__(s, o):
        return s + o*F(-1)

    def d(s, i):
        return Poly({m[:i] + (m[i]-1,) + m[i+1:]: c*m[i] for m, c in s.items() if m[i]})

    def at(s, p):
        t = F(0)
        for m, c in s.items():
            for a, e in zip(p, m):
                c = c*F(a)**e
            t += c
        return t


N = 3
X = [Poly({tuple(int(i == j) for j in range(N)): F(1)}) for i in range(N)]


def rand(deg=2, terms=4):
    r = Poly()
    for _ in range(terms):
        m = [0]*N
        for _ in range(random.randint(0, deg)):
            m[random.randrange(N)] += 1
        r = r + Poly({tuple(m): F(random.randint(-4, 4))})
    return r


def along(V, f):
    r = Poly()
    for i in range(N):
        r = r + V[i]*f.d(i)
    return r


def comm(V, W):
    return [along(V, W[i]) - along(W, V[i]) for i in range(N)]


vf = lambda: [rand() for _ in range(N)]
scale = lambda f, V: [f*v for v in V]
plus = lambda V, W: [a + b for a, b in zip(V, W)]
minus = lambda V, W: [a - b for a, b in zip(V, W)]

for _ in range(25):
    V, W, f, g = vf(), vf(), rand(), rand()
    # commutator of vector fields is the commutator of derivatives
    assert along(comm(V, W), f) == along(V, along(W, f)) - along(W, along(V, f))
    # the identity behind the theorem: [V, gfW] - [fV, gW] = g W(f) V + g V(f) W
    left = minus(comm(V, scale(g*f, W)), comm(scale(f, V), scale(g, W)))
    assert left == plus(scale(g*along(W, f), V), scale(g*along(V, f), W))
print("spacetime: the identity behind the bound holds for 25 random choices of polynomial fields")


# The commutator of two constraints on a slice, found again from spacetime. A constraint (xi, N) is
# extended off the slice t = 0 of a flat space, with inverse metric q, so that the slices stay level:
# the time part is N and the space part changes with t at the rate sign * q grad N.
def dirac(q, a, b):
    (V, M), (W, L) = a, b
    r = comm(V, W)
    for i in range(N):
        for j in range(N):
            r[i] = r[i] + (M*L.d(j) - L*M.d(j))*q[i][j]
    return r, along(V, L) - along(W, M)


for _ in range(20):
    q = [[F(0)]*N for _ in range(N)]
    for i in range(N):
        for j in range(i, N):
            q[i][j] = q[j][i] = F(random.randint(-3, 3))
    a, b = (vf(), rand()), (vf(), rand())

    def rate(c):      # d/dt of the space part of the extended field, at t = 0
        g = [c[1].d(j) for j in range(N)]
        return [sum((g[j]*q[i][j] for j in range(N)), Poly()) for i in range(N)]
    ra, rb = rate(a), rate(b)
    space = [along(a[0], b[0][i]) + a[1]*rb[i] - along(b[0], a[0][i]) - b[1]*ra[i] for i in range(N)]
    time = along(a[0], b[1]) - along(b[0], a[1])
    assert (space, time) == dirac(q, a, b)
print("slice: Dirac's commutator is that of fields on spacetime, for 20 random choices")

# The constraints that keep a point are closed on a slice, and one that moves it breaks this.
p = [F(1), F(-2), F(3)]
keep = lambda f: f - Poly({(0,)*N: f.at(p)})
q = [[F(int(i == j)) for j in range(N)] for i in range(N)]
for _ in range(10):
    a, b = ([keep(f) for f in vf()], keep(rand())), ([keep(f) for f in vf()], keep(rand()))
    V, M = dirac(q, a, b)
    assert not any(f.at(p) for f in V) and not M.at(p)
one, y = Poly({(0,)*N: F(1)}), X[0] - Poly({(0,)*N: p[0]})
still = [Poly()]*N
V, M = dirac(q, (still, one), (still, y))
assert [f.at(p) for f in V] == [1, 0, 0]
print("slice: pushing by 1 and by a coordinate that is zero at the point moves the point within the slice")


# --- 4. two qubits with constraints that do not commute -----------------------------------
def kron(A, B):
    return [[a*b for a in r for b in s] for r in A for s in B]


class C:
    """Complex numbers with rational parts."""
    __slots__ = "re", "im"

    def __init__(s, re, im=0):
        s.re, s.im = F(re), F(im)

    def __add__(s, o):
        return C(s.re + o.re, s.im + o.im) if isinstance(o, C) else C(s.re + o, s.im)
    __radd__ = __add__

    def __mul__(s, o):
        return C(s.re*o.re - s.im*o.im, s.re*o.im + s.im*o.re) if isinstance(o, C) else C(s.re*o, s.im*o)
    __rmul__ = __mul__

    def __sub__(s, o):
        return s + o*-1

    def conj(s):
        return C(s.re, -s.im)

    def n2(s):
        return s.re*s.re + s.im*s.im

    def __eq__(s, o):
        return s.re == o.re and s.im == o.im


o, l, i_ = C(0), C(1), C(0, 1)
Id = [[l, o], [o, l]]
sx, sy, sz = [[o, l], [l, o]], [[o, i_*-1], [i_, o]], [[l, o], [o, l*-1]]


def content(U):
    """Sum of the squared two-by-two minors of the realigned matrix."""
    R = [[U[2*i+j][2*k+m] for j in (0, 1) for m in (0, 1)] for i in (0, 1) for k in (0, 1)]
    return sum((R[i][k]*R[j][m] - R[i][m]*R[j][k]).n2() for i in range(4) for j in range(4)
               for k in range(4) for m in range(4))


def rot(G, a, b):
    """a - i b G for G*G = 1 and a*a + b*b = 1: the change made by the constraint G."""
    assert a*a + b*b == 1
    return [[(C(a) if r == s else o) + G[r][s]*C(0, -b) for s in range(4)] for r in range(4)]


def dag(U):
    return [[U[s][r].conj() for s in range(4)] for r in range(4)]


def times(*Us):
    out = Us[0]
    for U in Us[1:]:
        out = [[sum((a*b for a, b in zip(r, c)), o) for c in zip(*U)] for r in out]
    return out


angle = lambda t: ((1 - t*t)/(1 + t*t), 2*t/(1 + t*t))
dif = lambda U, V: content(times(U, dag(V)))

# One interaction: the exchange of the two qubits, with the three rotations of both together. The
# rotations do not commute with each other, and the four constraints contain their commutators.
swap = [[(kron(sx, sx)[r][s] + kron(sy, sy)[r][s] + kron(sz, sz)[r][s] + (l if r == s else o))*F(1, 2)
         for s in range(4)] for r in range(4)]           # exchanges the qubits; its square is 1
assert times(swap, swap) == kron(Id, Id)
readings = []
for n in range(9):
    # the same rotation of both qubits
    a = [angle(F(random.randint(-9, 9), 7)) for _ in range(3)]
    both = times(*[times(rot(kron(g, Id), *t), rot(kron(Id, g), *t)) for g, t in zip((sx, sy, sz), a)])
    readings.append((n, times(rot(swap, *angle(F(n, 60))), both)))
line = 0
for (a, U), (b, V), (c, W) in combinations(readings, 3):
    x, y_, z = dif(U, V), dif(V, W), dif(U, W)
    assert z > x > 0 and z > y_ > 0
    line += 1
print(f"qubits: exchange and joint rotations, four constraints with one interaction: "
      f"{line} triples of readings in line")

# Two interactions from constraints that do not commute: XX, YX and Z on the first qubit.
XX, YX, ZI = kron(sx, sx), kron(sy, sx), kron(sz, Id)
assert times(XX, YX) != times(YX, XX)
walk = []
for r in (F(1, 40), F(1, 400), F(1, 4000)):
    centre = times(rot(ZI, *angle(F(1, 5))))
    ring = []
    for t in [F(k, 4) for k in range(-4, 5)] + [None]:
        c_, s_ = angle(t) if t is not None else (F(-1), F(0))
        G = [[XX[a][b]*c_ + YX[a][b]*s_ for b in range(4)] for a in range(4)]
        ring.append(times(rot(G, *angle(r)), rot(ZI, *angle(F(1, 3))), centre))
    first, ends = ring[0], set()
    base = times(centre)
    for k, U in enumerate(ring[1:]):
        d0, d1, d2 = dif(first, base), dif(base, U), dif(first, U)
        assert d0 > 0 and d1 > 0 and d2 > 0
        ends.add("middle" if d2 > max(d0, d1) else "end")
    assert ends == {"middle", "end"}
    walk.append(str(r))
print(f"qubits: XX, YX and Z do not commute and have two interactions; walking round a reading at sizes "
      f"{', '.join(walk)} takes it from the middle to an end while all readings differ")
print("PASS")
