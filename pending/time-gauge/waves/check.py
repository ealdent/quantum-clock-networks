#!/usr/bin/env python3
"""Independent check of the constraint with gravitational waves, with exact fractions.

Nothing here is taken from the Lean files. The curvatures are computed from their definitions."""
import random
from fractions import Fraction as Q
from itertools import permutations, product

random.seed(12)


def rnd(n=9): return Q(random.randint(-n, n), random.randint(1, n))


def scalar_curvature(g, dg, ddg):
    """The curvature at one point from the metric, its first and its second derivatives there: dg[k][i][j], ddg[l][k][i][j].
    The metric is diagonal at the point."""
    N = range(len(g))
    inv = [[(1 / g[i][i] if i == j else Q(0)) for j in N] for i in N]
    dinv = [[[-inv[i][i] * dg[k][i][j] * inv[j][j] for j in N] for i in N] for k in N]
    low = [[[(dg[j][m][k] + dg[k][m][j] - dg[m][j][k]) / 2 for k in N] for j in N] for m in N]
    dlow = [[[[(ddg[l][j][m][k] + ddg[l][k][m][j] - ddg[l][m][j][k]) / 2 for k in N] for j in N] for m in N] for l in N]
    G = [[[inv[i][i] * low[i][j][k] for k in N] for j in N] for i in N]
    dG = [[[[sum(dinv[l][i][m] * low[m][j][k] + inv[i][m] * dlow[l][m][j][k] for m in N) for k in N] for j in N] for i in N] for l in N]
    ricci = lambda j, k: sum(dG[i][i][j][k] - dG[k][i][j][i] + sum(G[i][i][m] * G[m][j][k] - G[i][k][m] * G[m][j][i] for m in N) for i in N)
    return sum(inv[j][j] * ricci(j, j) for j in N)


def constants():
    """From general relativity to the constraint, in d dimensions of space.

    The metric a^2 exp(2 b_i) dx_i^2 with sum b_i = 0 has the energy of motion (K_ij K_ij - K^2) a^d/(16 pi G). With s = a^(d/2) and
    the b_i made of orthonormal amplitudes, scaled so that sum b_i^2 = n sum x^2, the constraint gets the term c s^(-2) of the study."""
    for d in range(2, 8):
        for _ in range(20):
            H, b = rnd(), [rnd() for _ in range(d - 1)]
            b.append(-sum(b))
            K = [H + x for x in b]
            assert sum(x * x for x in K) - sum(K) ** 2 == sum(x * x for x in b) - d * (d - 1) * H ** 2
        # L = u (s^2 B^2 - d(d-1) (2/d)^2 (ds/dt)^2) with u = 1/(16 pi G) and B^2 = n (dx/dt)^2.
        # A term u m v^2 in L gives p^2/(4 u m) in the energy, so the ratio of the two terms is as follows.
        size, wave = Q(4 * (d - 1), d), lambda n: Q(n)
        c = lambda n: size / wave(n)
        if d == 3:
            assert c(1) == Q(8, 3) and c(6) == Q(4, 9)  # n = 6 is the common choice b = (x + sqrt3 y, x - sqrt3 y, -2x)
            assert 1 / (4 * size) == Q(3, 32)  # times 16 pi G this is 3 pi G/2, the unit of the study
    x, y = rnd(), rnd()  # sum b_i^2 = 6 (x^2 + y^2), with sqrt3 y written as z
    z2 = 3 * y * y
    assert 2 * x * x + 2 * z2 + 4 * x * x == 6 * (x * x + y * y)
    print("In 3 dimensions the motion of the waves enters with 4/9 s^(-2), if the unit is 3 pi G hbar^2/2.")


def plane_waves():
    """The metric e^(2b) dx^2 + e^(-2b) dy^2 + dz^2 with b = b(z) has the curvature -2 b'^2, exactly."""
    zero = lambda: [[Q(0)] * 3 for _ in range(3)]
    for _ in range(50):
        b1, b2, scale = rnd(), rnd(), abs(rnd()) + 1  # scale stands for exp(2b) at the point
        g, dg, ddg = zero(), [zero() for _ in range(3)], [[zero() for _ in range(3)] for _ in range(3)]
        g[0][0], g[1][1], g[2][2] = scale, 1 / scale, Q(1)
        dg[2][0][0], dg[2][1][1] = 2 * b1 * scale, -2 * b1 / scale
        ddg[2][2][0][0], ddg[2][2][1][1] = (4 * b1 ** 2 + 2 * b2) * scale, (4 * b1 ** 2 - 2 * b2) / scale
        assert scalar_curvature(g, dg, ddg) == -2 * b1 ** 2
    print("The energy of a wave with the amplitude b and the wave number kappa is that of an oscillator, because the curvature is -2 b'^2.")


def homogeneous(lam):
    """The curvature of a space that looks the same everywhere, from [e1,e2] = lam3 e3 and so on, for an orthonormal frame."""
    N = range(3)
    c = [[[Q(0)] * 3 for _ in N] for _ in N]
    for i, j, k in ((0, 1, 2), (1, 2, 0), (2, 0, 1)): c[i][j][k], c[j][i][k] = lam[k], -lam[k]
    for i, j, k, l in product(N, repeat=4):  # Jacobi: the frame exists
        assert sum(c[i][j][m] * c[m][k][l] + c[j][k][m] * c[m][i][l] + c[k][i][m] * c[m][j][l] for m in N) == 0
    D = [[[(c[i][j][k] - c[j][k][i] + c[k][i][j]) / 2 for k in N] for j in N] for i in N]  # D_i e_j
    for i, j, k in product(N, repeat=3):
        assert D[i][j][k] == -D[i][k][j] and D[i][j][k] - D[j][i][k] == c[i][j][k]
    return sum(sum(D[j][j][m] * D[i][m][i] - D[i][j][m] * D[j][m][i] - c[i][j][m] * D[m][j][i] for m in N) for i in N for j in N)


def bent(n, g):
    x = [a * b for a, b in zip(n, g)]
    return (sum(v * v for v in x) - 2 * (x[0] * x[1] + x[1] * x[2] + x[2] * x[0])) / 2


KINDS = {"I": (0, 0, 0), "II": (1, 0, 0), "VI": (1, -1, 0), "VII": (1, 1, 0), "VIII": (1, 1, -1), "IX": (1, 1, 1)}


def exact_waves():
    """Minus the curvature is the energy used in the Lean file, for the six kinds of space, and it is bounded from below."""
    lowest = {}
    for name, n in KINDS.items():
        for _ in range(400):
            u, v = Q(random.randint(1, 60), random.randint(1, 60)), Q(random.randint(1, 60), random.randint(1, 60))
            g = (u, v, 1 / (u * v))  # g = exp(2b), with the product one. Then lam_i = n_i g_i.
            energy = bent(n, g)
            assert homogeneous([a * b for a, b in zip(n, g)]) == -energy
            assert energy >= (Q(-3, 2) if name == "IX" else 0)
            lowest[name] = min(energy, lowest.get(name, energy))
        assert name != "IX" or bent(n, (Q(1),) * 3) == Q(-3, 2)
        for p in permutations(range(3)):
            assert bent([n[i] for i in p], [Q(i + 2) for i in p]) == bent(n, [Q(i + 2) for i in range(3)])
    # Kind VII for small amplitudes: 1/2 (e^(2b) - e^(-2b))^2 = 8 b^2 + ..., and a wave that turns once in 2 pi has the wave number 2,
    # so that 2 b'^2 = 2 (2b)^2 is the same 8 b^2.
    b = Q(1, 10 ** 6)
    e = 1 + 2 * b + 2 * b * b
    assert abs(bent(KINDS["VII"], (e, 1 / e, Q(1))) / (8 * b * b) - 1) < Q(1, 10 ** 4)
    print("The curvature of the six kinds of homogeneous space agrees with the energy of the waves. Only the closed space goes below zero, to -3/2.")


CONTENTS = {"matter at rest": Q(0), "light and short waves": Q(2, 3), "frozen waves and curvature": Q(-2, 3), "longest waves": Q(2)}


def law():
    """Two contents that thin out like s^(-a) and s^(-b) share a time if 3q + a + b > 1."""
    # The mixed term of sqrt(1 + x + y) is -xy/4.
    for _ in range(50):
        x, y = rnd(), rnd()
        square = {}
        root = {(0, 0): Q(1), (1, 0): x / 2, (0, 1): y / 2, (2, 0): -x * x / 8, (0, 2): -y * y / 8, (1, 1): -x * y / 4}
        for (i, j), u in root.items():
            for (k, l), v in root.items():
                if i + j + k + l <= 2: square[i + k, j + l] = square.get((i + k, j + l), 0) + u * v
        assert {k: v for k, v in square.items() if v} == {k: v for k, v in {(0, 0): Q(1), (1, 0): x, (0, 1): y}.items() if v}
    edge = lambda a, b: (1 - a - b) / 3
    rows = {(p, r): edge(CONTENTS[p], CONTENTS[r]) for p in CONTENTS for r in CONTENTS}
    m, l, f, z = CONTENTS
    assert (rows[m, m], rows[m, l], rows[l, l], rows[m, f], rows[f, f], rows[m, z]) == (Q(1, 3), Q(1, 9), Q(-1, 9), Q(5, 9), Q(7, 9), Q(-1, 3))
    assert all(v < 1 for v in rows.values())  # empty space with positive energy, q = 1, satisfies all of them
    assert rows[l, l] < 0 < rows[m, l]  # with matter as the background, q = 0, light alone shares a time, and with rest mass it does not
    print("Two contents share a time from these q on: " + ", ".join(f"{p} with {r} {rows[p, r]}" for p, r in ((m, m), (m, l), (l, l), (m, f), (f, f), (m, z))) + ".")


def dimensions():
    """In d dimensions of space a = s^(2/d). Waves freeze if q > 1 - 2/d, which is also where the expansion speeds up."""
    same, joint, both = [], [], []
    for d in range(2, 12):
        l = Q(2, d)
        # distance in the amplitude: ds/s^(q + l) is finite from q + l > 1 on. The speed of a length grows like s^(q + l - 1).
        freezes = 1 - l
        frozen = -(2 - 2 * l)  # curvature a^(d-2) = s^(2 - 2l)
        if freezes == Q(1, 3): same.append(d)
        if 3 * 1 + 2 * frozen > 1: joint.append(d)
        # matter at rest has an exact time for q > 1/3, and light keeps turning for q + l <= 1
        if Q(1, 3) < 1 - l:
            both.append(d)
            assert 3 * (1 - l) + l > 1  # and there the two share it
        assert 3 * 1 + frozen > 1  # with q = 1 matter and frozen waves share a time in every dimension
    assert same == [3] and joint == [2, 3] and both == list(range(4, 12))
    print("The edge for matter at rest is q = 1/3 in every dimension. It is the edge of acceleration in 3 dimensions only.")
    print("An exact time for matter at rest and light that never stops exclude each other in 2 and 3 dimensions, and not in 4 to 11.")
    print("With empty space as the background the phases of frozen waves settle in 2 and 3 dimensions of space, and not in 4 to 11.")


if __name__ == "__main__":
    constants()
    plane_waves()
    exact_waves()
    law()
    dimensions()
    print("PASS: exact calculations.")
