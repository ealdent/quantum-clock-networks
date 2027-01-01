#!/usr/bin/env python3
"""Exact checks for the loop test applied to the JT clock. Integers and fractions only."""
from fractions import Fraction as F
from itertools import product

# ------------------------------------------------------------------ polynomials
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


def pneg(c):
    return [-a for a in c]


# ------------------------------------------------ three clock energies on one ray
# Dilaton P along a ray, stress T = -P''. Sizes b and several profiles.
profiles = [
    [F(3), F(-1, 2), F(2), F(-1, 3), F(1, 7)],
    [F(0), F(5), F(-4), F(0), F(0), F(2, 9)],
    [F(1), F(1), F(1), F(1), F(1), F(1), F(1)],
]
identities = 0
for P in profiles:
    D = pder(P)
    T = pneg(pder(D))
    for b in (F(1, 3), F(1), F(5, 2)):
        gain = peval(P, b) - peval(P, 0)
        slope = b * peval(D, b)
        boost = pint(pmul([F(0), F(1)], T), 0, b)
        assert gain == slope + boost  # gain = corner slope + boost weight
        identities += 1
    # the weight that keeps both ends of the ray in place
    mid = pint(pmul([F(0), F(1), F(-1)], T), 0, 1)
    assert mid == 2 * pint(P, 0, 1) - peval(P, 0) - peval(P, 1)
    identities += 1
    # any weight W: stress term = end terms of the dilaton minus an integral of the dilaton
    for W in ([F(0), F(1), F(0), F(-1)], [F(2), F(-3), F(1, 2)], [F(0), F(1), F(-2), F(1)]):
        V, A = pder(W), pder(pder(W))
        lhs = pint(pmul(W, T), 0, 1)
        rhs = (-(peval(W, 1) * peval(D, 1) - peval(W, 0) * peval(D, 0))
               + (peval(V, 1) * peval(P, 1) - peval(V, 0) * peval(P, 0)) - pint(pmul(A, P), 0, 1))
        assert lhs == rhs
        identities += 1
    # the solution with given end values used in the observer study
    tip, corner = peval(P, 0), peval(P, 1)
    for q in (F(1, 4), F(1, 2), F(4, 5)):
        left = pint(pmul([F(0), 1 - q], T), 0, q)  # x (1 - q) T for x < q
        right = pint(pmul([q, -q], T), q, 1)  # q (1 - x) T for x > q
        assert peval(P, q) == (1 - q) * tip + q * corner + left + right
        identities += 1

# -------------------------------------------------------------------- two rulers
def mob(lam, q):
    return lam * q / (1 - q + lam * q)


rulers = 0
for b, q in product((F(1, 4), F(2, 3), F(1), F(7, 2)), (F(0), F(1, 5), F(1, 2), F(9, 10), F(1))):
    t = b * q  # tangent of the half angle at fraction q from the lower tip
    far = (b - t) / (1 + b * t)  # tangent subtraction, measured from the upper tip
    v = 1 - far / b
    lam = 1 + b * b
    assert v == mob(lam, q)
    if q != 1:
        assert v / (1 - v) == lam * q / (1 - q)
    for mu in (F(1, 3), F(2), F(5)):
        assert mob(lam, mob(mu, q)) == mob(lam * mu, q)
    assert mob(1 / lam, mob(lam, q)) == q
    rulers += 1
assert mob(F(7), F(0)) == 0 and mob(F(7), F(1)) == 1  # both ends stay in place

# ------------------------------------------------------- matrices modulo a prime
def mm(a, b, p):
    return [[sum(a[i][k] * b[k][j] for k in range(len(b))) % p for j in range(len(b[0]))]
            for i in range(len(a))]


def inv2(a, p):
    di = pow((a[0][0] * a[1][1] - a[0][1] * a[1][0]) % p, -1, p)
    return [[a[1][1] * di % p, -a[0][1] * di % p], [-a[1][0] * di % p, a[0][0] * di % p]]


def scalar(a, p):
    return a[0][1] % p == 0 and a[1][0] % p == 0 and (a[0][0] - a[1][1]) % p == 0


def units(p):
    return [[[a, b], [c, d]] for a, b, c, d in product(range(p), repeat=4) if (a * d - b * c) % p]


I2 = [[1, 0], [0, 1]]

# ------------------------------------------------------ a line of readings is flat
# Five readings. Any invertible blocks up the line, numbers times their inverses
# down the line. Every closed walk by single steps gives a number.
p = 5
G5 = units(p)
ups = [G5[17], G5[101], G5[333], G5[250]]
nums = [2, 3, 1, 4]
frames = [I2]
for a in ups:
    frames.append(mm(frames[-1], inv2(a, p), p))
for k, a in enumerate(ups):
    assert mm(inv2(frames[k + 1], p), frames[k], p) == a


def step(l, k):
    """Block from reading k to reading l."""
    if l == k + 1:
        return ups[k]
    return [[nums[l] * x % p for x in row] for row in inv2(ups[l], p)]


walks = 0


def extend(start, here, prod_so_far, left):
    global walks
    if left == 0:
        if here == start:
            assert scalar(prod_so_far, p)
            walks += 1
        return
    for nxt in (here - 1, here + 1):
        if 0 <= nxt <= 4:
            extend(start, nxt, mm(step(nxt, here), prod_so_far, p), left - 1)


for start in range(5):
    for length in (2, 4, 6, 8):
        extend(start, start, I2, length)

# ------------------------------------------- the complete test on a finite dial
def freed_blockwise(g, blocks, N, p):
    """Loop condition and site condition for frames g, as in `freed_iff`."""
    gi = [inv2(x, p) for x in g]
    for l in range(N):
        for k in range(N):
            if l != k and not scalar(mm(mm(g[l], blocks[l][k], p), gi[k], p), p):
                return False
    d0 = mm(mm(g[0], blocks[0][0], p), gi[0], p)
    for k in range(1, N):
        dk = mm(mm(g[k], blocks[k][k], p), gi[k], p)
        if not scalar([[dk[i][j] - d0[i][j] for j in range(2)] for i in range(2)], p):
            return False
    return True


def assemble(blocks, N):
    out = [[0] * (2 * N) for _ in range(2 * N)]
    for l, k, i, j in product(range(N), range(N), range(2), range(2)):
        out[2 * l + i][2 * k + j] = blocks[l][k][i][j]
    return out


def freed_whole(g, blocks, N, p):
    """The same question asked of the whole matrix."""
    gi = [inv2(x, p) for x in g]
    zero = [[0, 0], [0, 0]]
    W = assemble([[g[l] if l == k else zero for k in range(N)] for l in range(N)], N)
    Wi = assemble([[gi[l] if l == k else zero for k in range(N)] for l in range(N)], N)
    M = mm(mm(W, assemble(blocks, N), p), Wi, p)
    blk = [[[[M[2 * l + i][2 * k + j] for j in range(2)] for i in range(2)] for k in range(N)]
           for l in range(N)]
    return freed_blockwise([I2] * N, blk, N, p)


p = 3
G3 = units(p)
Z = [[1, 0], [0, p - 1]]
O = [[0, 0], [0, 0]]
# Two readings, system matrix Z present at one reading only.
switched = [[O, I2], [I2, Z]]
assert scalar(mm(switched[0][1], switched[1][0], p), p)  # the only closed walk: a number
tried = 0
for g0, g1 in product(G3, repeat=2):
    a = freed_blockwise([g0, g1], switched, 2, p)
    assert a == freed_whole([g0, g1], switched, 2, p)
    assert not a
    tried += 1
assert tried == 48 * 48

# Three readings on a line, the same generator at different rates 0, 1, 2.
p = 5
Z = [[1, 0], [0, p - 1]]
rates = [[O, I2, O], [I2, Z, I2], [O, I2, [[2, 0], [0, p - 2]]]]
triples = 0
for g0, g1, g2 in product([I2], G5, G5):  # the frame at reading 0 can be fixed
    assert not freed_blockwise([g0, g1, g2], rates, 3, p)
    triples += 1

# The same generator at every reading is free, and so is the still constraint
# seen through frames that turn with the reading. The two are different constraints.
K = [[0, 0], [0, 1]]
U = [[1, 0], [0, 2]]  # one tick of the frame, of order four modulo 5
moving = [[K, I2, O], [I2, K, I2], [O, I2, K]]
still = [[O, I2, O], [I2, O, I2], [O, I2, O]]
turn = [I2, U, mm(U, U, p)]
seen = [[mm(mm(turn[l], still[l][k], p), inv2(turn[k], p), p) for k in range(3)] for l in range(3)]
assert freed_blockwise([I2] * 3, moving, 3, p)
assert freed_blockwise([inv2(x, p) for x in turn], seen, 3, p)
assert not freed_blockwise([I2] * 3, seen, 3, p)  # in the turned labels it has an interaction
assert seen != moving

# --------------------------------------- band edge for the two-level boost model
# Matter levels 0, 1, 1, 2: a marker and a report bit with equal splitting. Gain
# levels 0 .. N-1 in units of that splitting. The frame raises the gain level by
# the matter level.
levels = (0, 1, 1, 2)
edge = []
for N in range(3, 9):
    differ = same_kernel = 0
    for j in range(N):
        for n in levels:
            seen_through = (j - n) % N  # still constraint in the turned labels
            free_moving = j - n  # clock level minus matter level
            assert seen_through == free_moving + (N if j < n else 0)
            differ += seen_through != free_moving
            assert (seen_through == 0) == (free_moving == 0)
            same_kernel += seen_through == 0
    assert differ == 4 and same_kernel == 4
    edge.append(differ)

print(f"dilaton identities on polynomial profiles: {identities} exact, "
      "gain = corner slope + boost weight among them")
print(f"two rulers: {rulers} cases of the tangent rule, odds multiplied by 1 + b^2, flow law exact")
print(f"line of five readings: {walks} closed walks, every block product a number")
print(f"switched generator on two readings: loop test passed, {tried} frame pairs, none frees the clock")
print(f"one generator at rates 0, 1, 2 on three readings: {triples} frame pairs, none frees the clock")
print("constant generator: free; the still constraint in turned labels: free in the still labels, not in the turned ones")
print(f"two-level boost model, N = 3..8: the two constraints differ on {edge[0]} states at the band edge "
      "and have the same physical vectors")
