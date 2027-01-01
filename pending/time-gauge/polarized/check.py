"""Cylindrical gravitational waves with both polarizations, in exact arithmetic.

A letter (z, a, b) stands for the operator T+^{ab} at the point w = i z. The rule of Korotkin and Samtleben moves an
operator T-^{ab}(y) through a letter. With s = y + z and the factor that makes the determinant one, it is
  T-^{ab} T+^{cd} = [s (s-1) T+^{cd} T-^{ab} + s T+^{ad} T-^{cb} + d_{bd} sum_m ((s-1) T+^{cm} T-^{am} + T+^{am} T-^{cm})] / (s^2 - 1).
The formula in the 1997 preprint of their letter has s^2 in the place of s^2 - 1.

1. For large s the commutator is the classical bracket of the letter.
2. The order of two letters, the determinant and the symmetry of the matrix hold as overlaps with other states.
3. No combination of the tested states with points to the right of 1/2 has a negative length.
4. With the preprint formula (printed=True), a combination of six states with two letters has a negative length.
5. With the right formula and a point to the left of 1/2, one letter has a negative length. So 1/2 is the bound.
6. The metric on the axis has real, symmetric and positive definite mean values. For flat space plus one quantum of
   the second polarization, its off-diagonal part is (x-1)/((x-1)^2+w^2) + (x+1)/((x+1)^2+w^2).
7. The two polarizations do not commute. One overlap of a wave with itself at two instants gives the time between them.
8. In empty space no entry of the metric is sharp: its overlap with one wave has a positive real part at every instant.
9. The metric behind a haze of the width e > 1/2, applied to empty space, is one wave at the point e - i w. Its spread
   is 1/(2e-1) for the rate of a watch and 2e/(4e^2-1) for the twist.
10. Products of the first entry of the metric at several instants, applied to empty space, are waves of the first kind
   at these instants with a number in front. What other waves see of them is a product of simple factors.
11. How the metric passes a wave: M^{ab} T+^{cd} = s/(s^2-1) [(s-1) T+^{cd} M^{ab} + T+^{ad} M^{cb} + T+^{bd} M^{ac}],
   with s = z + i w. So a product at several instants sees waves by one rule for each instant. The rule turned over
   to the other side of the plane, z to -z, is the rule for the opposite order.
12. Products of the metric at two instants, with a damping after each, between states with waves. Their matrix
   elements follow from the mean values in empty space and from the rule of 11, if the waves on the left are carried
   through the product and appear on the other side of the plane.
13. Behind a haze e > 1/2 every product of the metric at two or three instants, applied to empty space, is a state with
   its waves at the points e - i w. Its overlaps with waves are what the rule of 11 gives if their points are moved by
   e, its length is positive or zero, and the mean values follow from the rule alone. They also give those of the
   damped products of 12. For the opposite order they are the complex conjugates.
14. If all instants are stretched by a factor, the overlaps of these states go over into the values for flat space, and
   the difference falls like one over the factor.
15. Many waves of the first kind: the mean metric is a product with one factor for each wave, and at large scales it is
   the pulse. The operator T-^{21} gets small on this state.
16. The squared length of this state is a product over all pairs of waves. So its energy goes over into the energy of the
   classical pulse. A word of two operators acts as a number up to a rest that gets smaller.
"""
from fractions import Fraction as F
from itertools import product
import math
import random

random.seed(11)
B = (0, 1)


class C:
    """Complex numbers with rational parts."""
    __slots__ = ("r", "i")

    def __init__(self, r, i=0):
        self.r, self.i = F(r), F(i)

    def __add__(self, o):
        o = c(o)
        return C(self.r + o.r, self.i + o.i)

    __radd__ = __add__

    def __neg__(self):
        return C(-self.r, -self.i)

    def __sub__(self, o):
        return self + (-c(o))

    def __mul__(self, o):
        o = c(o)
        return C(self.r * o.r - self.i * o.i, self.r * o.i + self.i * o.r)

    __rmul__ = __mul__

    def inv(self):
        n = self.r**2 + self.i**2
        return C(self.r / n, -self.i / n)

    def bar(self):
        return C(self.r, -self.i)

    def __eq__(self, o):
        o = c(o)
        return self.r == o.r and self.i == o.i

    def __hash__(self):
        return hash((self.r, self.i))

    def __bool__(self):
        return bool(self.r or self.i)


def c(x):
    return x if isinstance(x, C) else C(x)


def rule(s, a, b, p, q, printed=False):
    """T-^{ab} T+^{pq} as a list of (coefficient, letter of T+, letter of T-)."""
    k = (s * s if printed else s * s - 1).inv()
    out = [(k * s * (s - 1), (p, q), (a, b)), (k * s, (a, q), (p, b))]
    if b == q:
        for m in B:
            out += [(k * (s - 1), (p, m), (a, m)), (k, (a, m), (p, m))]
    return out


def wipe(a, b, y, state, printed=False):
    """T-^{ab}(y) on a combination {word: coefficient}."""
    out = {}
    for word, v in state.items():
        parts = [((), (a, b), v)]
        for z, p, q in word:
            parts = [(done + ((z, *up),), down, k * u) for done, (e, f), u in parts for k, up, down in rule(y + z, e, f, p, q, printed) if k]
        for done, (e, f), u in parts:
            if e == f:
                out[done] = out.get(done, C(0)) + u
    return {w: v for w, v in out.items() if v}


def close(state):
    return sum((v for w, v in state.items() if all(p == q for _, p, q in w)), C(0))


def meet(u, state, printed=False):
    """The overlap of a word u, not reflected, with a combination."""
    for y, a, b in u:
        state = wipe(a, b, y, state, printed)
    return close(state)


def inner(x, y, printed=False):
    """The scalar product: points of x are reflected."""
    return sum((v.bar() * meet(tuple((z.bar(), a, b) for z, a, b in w), y, printed) for w, v in x.items()), C(0))


def put(z, a, b, state):
    return {((z, a, b),) + w: v for w, v in state.items()}


def plus(*terms):
    out = {}
    for k, state in terms:
        for w, v in state.items():
            out[w] = out.get(w, C(0)) + c(k) * v
    return {w: v for w, v in out.items() if v}


def least(G):
    """True if a hermitian matrix has no negative eigenvalue, by exact elimination."""
    G, n = [row[:] for row in G], len(G)
    left = set(range(n))
    while left:
        i = max(left, key=lambda j: G[j][j].r)
        d = G[i][i]
        assert d.i == 0
        if d.r < 0:
            return False
        if d.r == 0:
            return all(not G[i][j] for i in left for j in left)
        left.remove(i)
        k = d.inv()
        for a in left:
            f = G[a][i] * k
            if f:
                for b in left:
                    G[a][b] = G[a][b] - f * G[i][b]
    return True


empty = {(): C(1)}
point = lambda low=F(1, 2): C(low + F(random.randint(1, 30), 10), F(random.randint(-20, 20), 10))

# 1. classical limit
big = C(10**6)
for a, b, p, q in product(B, repeat=4):
    got = {}
    for k, up, down in rule(big, a, b, p, q):
        got[up, down] = got.get((up, down), C(0)) + k
    want = {((p, q), (a, b)): C(big.r - 1)}
    want[(a, q), (p, b)] = want.get(((a, q), (p, b)), C(0)) + 1
    if b == q:
        for m in B:
            want[(p, m), (a, m)] = want.get(((p, m), (a, m)), C(0)) + 1
    for key in set(got) | set(want):
        d = got.get(key, C(0)) * big - want.get(key, C(0))
        assert d.i == 0 and abs(d.r) < F(1, 10**5)
print("classical limit: the first order of the commutator is the bracket (13) of the letter, 16 cases")

# 2. order, determinant, symmetry
tests = [()] + [((point(), a, b),) for a, b in product(B, repeat=2)] + [((point(), *random.choices(B, k=2)), (point(), *random.choices(B, k=2))) for _ in range(6)]
n = 0
for _ in range(3):
    z, x, s0 = point(), point(), {((point(), *random.choices(B, k=2)),): C(1)}
    for a, b, p, q in product(B, repeat=4):
        d = plus((z - x, put(z, a, b, put(x, p, q, s0))), (1, put(z, p, b, put(x, a, q, s0))), (x - z, put(x, p, q, put(z, a, b, s0))), (-1, put(x, p, b, put(z, a, q, s0))))
        assert all(not meet(t, d) for t in tests)
        n += 1
    d = plus((1, put(z + 1, 0, 0, put(z, 1, 1, s0))), (-1, put(z + 1, 0, 1, put(z, 1, 0, s0))), (-1, s0))
    assert all(not meet(t, d) for t in tests)
    d = plus((1, put(z, 0, 1, empty)), (-1, put(z, 1, 0, empty)))
    assert all(not meet(t, d) for t in tests)
print(f"order of two letters: {n} cases; determinant one and symmetry on the empty state: 3 cases each, {len(tests)} test states")

# 3. no negative lengths
for trial in range(3):
    near = [C(F(1, 2) + F(random.randint(1, 12), 20), F(random.randint(-4, 4), 10)) for _ in range(5)]
    words = [()] + [((z, a, b),) for z in near[:2] for a, b in product(B, repeat=2)]
    words += [((near[i], a, b), (near[j], p, q)) for i, j in ((0, 1), (2, 3), (4, 4)) for a, b, p, q in product(B, repeat=4)]
    G = [[inner({u: C(1)}, {w: C(1)}) for w in words] for u in words]
    assert all(G[i][j] == G[j][i].bar() for i in range(len(words)) for j in range(i))
    assert least(G)
print(f"no negative length: 3 matrices of {len(words)} states with up to two letters")

# 4. the printed formula
one, eight = C(1), C(8)
pair = lambda z, a, b, p, q: {((z, a, b), (z, p, q)): C(1)}
bad = plus((1, pair(one, 0, 0, 1, 1)), (-1, pair(one, 0, 1, 1, 0)), (-1, pair(one, 1, 0, 0, 1)), (1, pair(one, 1, 1, 0, 0)), (-1, pair(eight, 0, 0, 1, 1)), (-1, pair(eight, 1, 1, 0, 0)))
length = inner(bad, bad, printed=True)
assert length == F(-230253019, 107495424) and inner(bad, bad).r > 0 and inner(bad, bad).i == 0
print(f"printed formula of 1997: a state with six terms has the squared length {length.r}; with the factor it has {float(inner(bad, bad).r):.4f}")

# 5. the bound for the points
low = {((C(F(1, 4)), 0, 0),): C(1)}
assert inner(low, low) == -1
print("a letter at 1/4, left of 1/2: squared length", inner(low, low).r)


# 6. the metric on the axis
def metric(w, a, b, u, v):
    y = C(0, w)
    return sum((inner(wipe(a, m, y, u), wipe(b, m, y, v)) for m in B), C(0))


for x, w in ((F(3, 2), F(0)), (F(2), F(1)), (F(5), F(-7, 2)), (F(11, 10), F(1, 3))):
    u = plus((1, empty), (1, {((C(x), 0, 1),): C(1)}))
    M = [[metric(w, a, b, u, u) for b in B] for a in B]
    assert M[0][1] == M[1][0] == (x - 1) / ((x - 1)**2 + w**2) + (x + 1) / ((x + 1)**2 + w**2)
    assert inner(u, u) == 1 + 2 * x / (4 * x**2 - 1)
print("the metric of a passing wave: 4 instants")
for _ in range(6):
    deep = lambda: point(F(3, 2))
    u = plus((1, empty), (C(random.randint(-3, 3), random.randint(-3, 3)), {((deep(), *random.choices(B, k=2)),): C(1)}),
             (C(random.randint(-3, 3), 1), {((deep(), *random.choices(B, k=2)), (deep(), *random.choices(B, k=2))): C(1)}))
    w = F(random.randint(-30, 30), 10)
    M = [[metric(w, a, b, u, u) for b in B] for a in B]
    assert all(M[a][b].i == 0 for a in B for b in B) and M[0][1] == M[1][0]
    assert M[0][0].r > 0 and M[0][0].r * M[1][1].r > M[0][1].r**2
print("real, symmetric and positive definite mean values: 6 states")

# 7. interaction and time
y, z, x = point(), point(), point()
s, t = y.bar() + z, y.bar() + x
probe = {((y, 0, 1),): C(1)}
d = plus((1, put(z, 0, 0, put(x, 0, 1, empty))), (-1, put(x, 0, 1, put(z, 0, 0, empty))))
assert inner(probe, d) == -(s * t * ((s * s - 1) * (t * t - 1)).inv())
for t1, t2 in ((F(1), F(4)), (F(5, 2), F(-1, 3))):
    n12 = inner({((z + C(0, t1), 0, 0),): C(1)}, {((z + C(0, t2), 0, 0),): C(1)})
    assert (n12 - 1).inv().i == t2 - t1
print("the two polarizations do not commute; one overlap gives the time between two instants, with its sign")

# 8. empty space
for a, b in product(B, B):
    for x, w in ((F(3, 2), F(0)), (F(2), F(5, 3)), (F(7), F(-9, 4))):
        ripple = plus((1, {((C(x), a, b),): C(1)}), (-1 if a == b else 0, empty))
        s = C(x, w)
        seen = metric(w, a, b, ripple, empty)
        assert inner(ripple, empty) == 0 and seen.r > 0
        assert seen == ((s - 1).inv() if a == b else s * (s * s - 1).inv()).bar()
print("empty space: no entry of the metric is sharp, 12 cases")

# 9. behind a haze
for a, b in product(B, B):
    for e, w in ((F(3, 5), F(0)), (F(1), F(5, 3)), (F(4), F(-9, 4))):
        seen = {((C(e, -w), a, b),): C(1)}
        mean = inner(empty, seen)
        assert mean == (1 if a == b else 0)
        assert inner(seen, seen).r - mean.r**2 == (1 / (2 * e - 1) if a == b else 2 * e / (4 * e * e - 1))
print("behind a haze: the spread of the metric in empty space, 12 cases")


# 10. several instants
def act(w, a, b, state):
    out = {}
    for m in B:
        for word, v in wipe(b, m, C(0, -w), state).items():
            key = ((C(0, w), a, m),) + word
            out[key] = out.get(key, C(0)) + v
    return out


for _ in range(4):
    ts = [F(random.randint(-30, 30), 7) + F(i, 11) for i in range(3)]
    state, front = empty, C(1)
    for t in reversed(ts):
        state = act(t, 0, 0, state)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        front = front * C(0, ts[j] - ts[i]) * C(-1, ts[j] - ts[i]).inv()
    line = tuple((C(0, t), 0, 0) for t in ts)
    for _ in range(4):
        word = tuple((point(F(3, 2)), *random.choices(B, k=2)) for _ in range(2))
        assert meet(word, state) == front * meet(word, {line: C(1)})
    zs = [point(F(3, 2)) for _ in range(3)]
    for a, b in product(B, B):
        want = C(1)
        for t in ts:
            for z, d in ((zs[0], -1), (zs[1], -1), (zs[2], 1)):
                want = want * (z + C(0, t)) * (z + C(d, t)).inv()
        assert meet(((zs[0], 0, a), (zs[1], 0, b), (zs[2], 1, 1)), {line: C(1)}) == (want if a == b == 0 else 0)
print("the watch at three instants: 4 cases")


# 11. how the metric passes a wave
def words(k):
    return tuple((point(F(2)), *random.choices(B, k=2)) for _ in range(k))


for _ in range(30):
    v, u = {words(random.randint(0, 2)): C(1)}, {words(random.randint(0, 1)): C(1)}
    (z, p, q), w, a, b = words(1)[0], F(random.randint(-9, 9), 4), random.choice(B), random.choice(B)
    s = z + C(0, w)
    k = s * (s * s - 1).inv()

    def moved(e, f, g, h):
        return metric(w, g, h, wipe(e, f, z.bar(), v), u)

    assert metric(w, a, b, v, put(z, p, q, u)) == k * ((s - 1) * moved(p, q, a, b) + moved(a, q, p, b) + moved(b, q, a, p))


def rows(n):
    return list(product(product(B, B), repeat=n))


def site(j, s, p, q, V):
    k, out = s * (s * s - 1).inv(), {}
    for r in V:
        (a, b), value = r[j], (s - 1) * V[r] if p == q else C(0)
        if a == q:
            value = value + V[r[:j] + ((p, b),) + r[j + 1:]]
        if b == q:
            value = value + V[r[:j] + ((a, p),) + r[j + 1:]]
        out[r] = k * value
    return out


def chain(order, z, clock, p, q, V):
    if not order:
        return V if p == q else {r: C(0) for r in V}
    parts = [site(order[0], z + clock[order[0]], p, m, chain(order[1:], z, clock, m, q, V)) for m in B]
    return {r: parts[0][r] + parts[1][r] for r in V}


def look(order, clock, V, script):
    if not script:
        return V
    (z, p, q), rest = script[0], script[1:]
    return chain(order, z, clock, p, q, look(order, clock, V, rest))


def sign(*directions):
    return (-1) ** sum(directions)


for n, k, cases in ((1, 3, 6), (2, 2, 6), (3, 1, 2)):
    for _ in range(cases):
        clock = [C(0, F(random.randint(-9, 9), 4)) for _ in range(n)]
        V = {r: C(random.randint(-3, 3), random.randint(-3, 3)) for r in rows(n)}
        script, order = words(k), random.sample(range(n), n)
        over = tuple((-z.bar(), 1 - q, 1 - p) for z, p, q in script)
        here, there = look(order, clock, V, script), look(order[::-1], clock, {r: V[r].bar() for r in V}, over)
        assert all(here[r] == sign(*(d for l in script for d in l[1:])) * there[r].bar() for r in V)
print("how the metric passes waves: 30 cases; the mirror: 14 cases")


# 12. damped products between waves
def shift(r, state):
    return {tuple((z + r, a, b) for z, a, b in w): v for w, v in state.items()}


def runs(dampings, ts, row, state):
    for r, t, (a, b) in zip(dampings, ts, row):
        state = shift(r, act(-t, a, b, state))
    return state


def element(f, v, state):
    if not v:
        return sum((k * f(w) for w, k in state.items()), C(0))
    (y, p, q), rest = v[0], v[1:]
    return sum((sign(p, m) * element(lambda w, m=m: f(((-y.bar(), 1 - m, 1 - p),) + w), rest, wipe(m, q, y.bar(), state)) for m in B), C(0))


for left, right in ((0, 1), (1, 0), (1, 1), (1, 1), (2, 1)):
    dampings, ts = [F(random.randint(8, 20), 7) for _ in range(2)], [F(random.randint(-9, 9), 4) for _ in range(2)]
    clock = [C(0, ts[0]), C(dampings[0], ts[1])]
    V = {r: inner(empty, runs(dampings, ts, r, empty)) for r in rows(2)}
    v, u = words(left), words(right)
    for row in random.sample(rows(2), 4):
        direct = inner({v: C(1)}, runs(dampings, ts, row, {u: C(1)}))
        carried = tuple((z + sum(dampings), a, b) for z, a, b in v)
        assert direct == element(lambda w: look([0, 1], clock, V, w)[row], carried, {u: C(1)})
print("products of the metric between waves: 20 cases")


# 13. states behind a haze wider than half a unit
def strike(y, a, b, state):
    return plus(*((1, put(y, b, e, wipe(a, e, -y, state))) for e in B))


def mean(order, clock, n):
    if not order:
        return {r: C(1) for r in rows(n)}
    j, rest = order[0], order[1:]
    V, seen = mean(rest, clock, n), [t - clock[j] for t in clock]
    parts = {x: chain(rest, C(0), seen, *x, V) for x in product(B, B)}
    return {r: parts[r[j]][r] for r in V}


cases = 0
for n, many in ((2, 8), (3, 6)):
    for _ in range(many):
        e, ts = F(random.randint(8, 20), 14), [F(random.randint(-9, 9), 4) for _ in range(n)]
        order, clock = random.sample(range(n), n), [C(0, t) for t in ts]
        V = mean(order, clock, n)
        back = mean(order[::-1], clock, n)
        assert all(V[r] == back[r].bar() for r in V)
        script = words(1)
        seen = look(order, clock, V, tuple((z + e, a, b) for z, a, b in script))
        for row in random.sample(rows(n), 4):
            state = empty
            for j in reversed(order):
                state = strike(C(e, ts[j]), *row[j], state)
            state = {tuple((z.bar(), a, b) for z, a, b in w): v.bar() for w, v in state.items()}
            length = inner(state, state)
            assert inner(state, {script: C(1)}) == seen[row] and length.i == 0 and length.r >= 0
            cases += 1
for _ in range(6):
    dampings, ts = [F(random.randint(8, 20), 7) for _ in range(3)], [F(random.randint(-9, 9), 4) for _ in range(3)]
    V = mean([0, 1, 2], [C(sum(dampings[:j]), ts[j]) for j in range(3)], 3)
    for row in random.sample(rows(3), 6):
        assert inner(empty, runs(dampings, ts, row, empty)) == V[row]
print(f"products behind a haze wider than half a unit: {cases} states; mean values of damped products: 36 cases")


# 14. large scales
def wake(e, order, ts, row):
    state = empty
    for j in reversed(order):
        state = strike(C(e, ts[j]), *row[j], state)
    return {tuple((z.bar(), a, b) for z, a, b in w): v.bar() for w, v in state.items()}


worst = 0
for _ in range(12):
    e, places = F(random.randint(8, 20), 14), random.sample(range(-9, 10), 4)
    row, other = random.choice(rows(2)), random.choice(rows(2))
    goal, off = int(all(a == b for a, b in row + other)), []
    for factor in (100, 1000):
        ts, us = [F(factor * t) for t in places[:2]], [F(factor * t) for t in places[2:]]
        d = inner(wake(e, [0, 1], ts, row), wake(e, [0, 1], us, other)) - goal
        off.append(float(d.r**2 + d.i**2) ** 0.5)
    assert off[1] < off[0] / 9 or off[0] == 0
    worst = max(worst, off[1])
print(f"large scales: 12 overlaps, at most {worst:.4f} away from flat space for the factor 1000")

# 15. many waves together
def crowd(zs):
    state = empty
    for z in reversed(zs):
        state = put(z, 0, 0, state)
    return state


def gain(y, zs):
    out = C(1)
    for z in zs:
        out = out * (y + z) * (y + z - 1).inv()
    return out


def square(z):
    return z * z.bar()


for n in range(4):
    zs = [C(F(random.randint(16, 40), 10), F(random.randint(-9, 9), 4)) for _ in range(n)]
    state, w = crowd(zs), F(random.randint(-9, 9), 4)
    size, m = inner(state, state), square(gain(C(0, w), zs))
    assert metric(w, 0, 0, state, state) == m * size and metric(w, 0, 1, state, state) == 0
    z = C(F(random.randint(8, 30), 10), F(random.randint(-9, 9), 4))
    more, lift = crowd([z] + zs), square(gain(z.bar(), zs)) * size
    assert inner(more, more) == lift * (2 * z.r / (2 * z.r - 1))
    assert inner(state, more) == gain(z.bar(), zs).bar() * size
sizes = []
for n in range(1, 5):
    scale = 4 * n
    zs, y = [C(scale)] * n, C(F(scale, 4), F(3 * scale, 10))
    state = crowd(zs)
    left = wipe(1, 0, y, state)
    sizes.append(float(inner(left, left).r / inner(state, state).r) * scale)
assert all(0.06 < x < 0.075 for x in sizes) and sizes == sorted(sizes, reverse=True)
far = 0
for tau in (-3, -0.4, 0, 1, 5):
    for scale in (1000, 10000):
        point = scale * complex(1, 0.4) + 1j * scale * tau
        off = abs((point / (point - 1)) ** (3 * scale // 2)) ** 2 / math.exp(3 / (1 + (tau + 0.4) ** 2)) - 1
        assert abs(off) < 5 / scale
    far = max(far, abs(off))
print(f"many waves together: the mean metric is the product, and the pulse is reached up to {far:.5f} for the factor 10000")

# 16. the energy of many waves, and words of several operators on them
def length(points, shift):
    # the logarithm of the squared length, from the product over all pairs
    out = 0
    for p, n in points:
        for q, m in points:
            s = p + q.conjugate() + 2 * shift
            out += n * m * math.log(abs(s / (s - 1)))
    return out


for n in range(1, 4):
    zs = [C(F(random.randint(16, 40), 10), F(random.randint(-9, 9), 4)) for _ in range(n)]
    state = crowd(zs)
    direct = math.log(inner(state, state).r)
    assert abs(direct - length([(complex(float(z.r), float(z.i)), 1) for z in zs], 0)) < 1e-12
kinds, off = [(complex(1, 0.4), 1.5), (complex(0.7, -1.0), 0.6)], []
energy = sum(v * u * ((z + w.conjugate()) ** -2).real for z, v in kinds for w, u in kinds)
for scale in (1000, 10000):
    points = [(scale * z, int(v * scale)) for z, v in kinds]
    off.append(abs((length(points, 0) - length(points, 2.5)) / (2 * 2.5) - energy))
assert off[1] < off[0] / 5 and off[1] < 1e-3
steps = 200000
slope = sum((2 * 1.5 * x / (1 + x * x) ** 1.5) ** 2 * x * 40 / steps for x in (40 * (k + 0.5) / steps for k in range(steps)))
assert abs(slope / 4 - 1.5 ** 2 / 4) < 1e-3
rests = []
for n in (1, 2, 3):
    zs = [C(4 * n)] * n
    state = crowd(zs)
    size, two = inner(state, state).r, []
    for a, b in ((0, 1), (0, 0), (1, 0)):
        left = wipe(a, b, C(1, F(4 * n, 8)), wipe(1, 0, C(F(3, 2), -n), state))
        two.append(inner(left, left).r / size)
    rests.append(float(max(two)))
assert rests == sorted(rests, reverse=True) and 0 < rests[2] < 0.6 * rests[0]
print(f"the energy of many waves agrees with the classical one up to {off[1]:.6f}, and the rest of words of two operators goes down from {rests[0]:.4f} to {rests[2]:.4f}")
print("all checks passed")
