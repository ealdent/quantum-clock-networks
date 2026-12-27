"""Exact checks of the reciprocal action test in README.md. Python 3, no dependencies."""
from fractions import Fraction as F
from itertools import permutations, product

labels = range(4)


def transform(n, entry):
    return tuple(tuple(entry(i, j) for j in range(n)) for i in range(n))


def pauli(a):
    x, z = divmod(a, 2)
    return transform(2, lambda i, j: (-1)**(z*j) if i == j ^ x else 0)


def pair(j, k):
    p, q = pauli(j), pauli(k)
    return transform(4, lambda i, r: p[i//2][r//2] * q[i%2][r%2])


def mul(a, b):
    return transform(4, lambda i, j: sum(a[i][h]*b[h][j] for h in labels))


def dot(a, b):
    # The coefficient matrices have been multiplied by 2.
    return F(sum(a[i][j]*b[i][j] for i, j in product(labels, repeat=2)), 4)


def align(a, b):
    return abs(dot(a, b)) == 1


def matrices():
    w = [pair(a, a) for a in labels]
    for j, k, d in product(labels, repeat=3):
        assert mul(w[j], w[k]) == w[j ^ k]
        assert align(mul(w[d], pair(j, k)), pair(j ^ d, k ^ d))
        # Act on reference B or A, whose indices are column indices.
        assert align(mul(pair(j, k), pair(0, d)), pair(j, k ^ d))
        assert align(mul(pair(j, k), pair(d, 0)), pair(j ^ d, k))
        assert (j ^ (k ^ d)) ^ d == j ^ k
    for j, k, r, s in product(labels, repeat=4):
        assert dot(pair(j, k), pair(r, s)) == int(j == r and k == s)
    gates = w + [transform(4, lambda i, j: int(i == p[j])) for p in permutations(labels)]
    for q, a, gate in product(labels, labels, gates):
        left, right = pair(q, q ^ a), pair(q ^ a, q)
        output = mul(gate, left)
        assert abs(dot(right, output)) == abs(dot(w[a], gate))
        assert align(output, right) == align(gate, w[a])
    print("Checked all Bell labels, free reference symmetries, and 448 template overlaps.")


def support():
    def sign(a):
        return -1 if a == 3 else 1

    for q, b, reverse_s, reverse_t in product(labels, labels, range(2), range(2)):
        def flipped(j, k):
            original = pair(j, k)
            return transform(4, lambda i, r: original[
                ((r if reverse_s else i) & 2) + ((r if reverse_t else i) & 1)
            ][((i if reverse_s else r) & 2) + ((i if reverse_t else r) & 1)])

        l, r = flipped(q, q ^ b), flipped(q ^ b, q)
        cross = mul(transform(4, lambda i, j: l[j][i]), r)
        assert align(cross, pair(b, b))
        if not (reverse_s or reverse_t):
            assert dot(cross, pair(b, b)) == sign(b)
    for q, b, d in product(labels, repeat=3):
        new = b ^ d
        left = pair(q, q ^ b)
        right = mul(pair(b, b), left)
        assert dot(right, pair(q ^ b, q)) == sign(b)
        left_goal = pair(q, q ^ new)
        right_goal = mul(pair(new, new), left_goal)
        phase_l = dot(mul(pair(0, d), left), left_goal)
        phase_r = sign(new) * sign(b) * dot(mul(pair(d, 0), right), right_goal)
        assert phase_l == phase_r and abs(phase_l) == 1
        phase_back = dot(mul(pair(0, d), left_goal), left)
        assert phase_l * phase_back == sign(d)
        # Basis vectors g and (phase times) Ug produce a two-ray
        # matrix with equal off-diagonal signs after the phase choice.
        assert sign(d) * phase_back == phase_l
        if d:
            assert dot(left, left_goal) == 0 and dot(right, right_goal) == 0
    print("Checked 64 changes of perfect records without accessing tag or fault.")


def energies(a, b, u, v, offset):
    s = b ^ u ^ v ^ offset
    cost = 2 * (s != a)
    small, large = [(0, 4), (1, 6), (3, 7)][(u != 0) + (v != 0)]
    d, e = 2 + 3 * (u != 0), 2 + 3 * (v != 0)
    assert (small + large, small * large) == (d + e, d * e - 4)
    return small + cost, large + cost


def spectrum():
    t = F(1, 64)
    A, B = 1 + t**4, t + t**6
    C = t**3 * A
    Z, good, bad = A + 6*B + 9*C, A + 3*C, 2*B + 2*C
    assert good + 3*bad == Z
    assert good - bad == (1-t)**4*(1 + 2*t + 2*t**2 + t**3)
    exact = F(18015018159190406, 19718299464275099)
    assert (good + 3*t**2*bad) / (Z*(1+3*t**2)) == exact
    for x, f in product(labels, repeat=2):
        b = x ^ f
        pooled = [F(0)]*4
        for offset in labels:
            weights = []
            for a in labels:
                spectrum = [e for u, v in product(labels, repeat=2)
                            for e in energies(a, b, u, v, offset)]
                assert len(spectrum) == 32
                assert min(spectrum) == int(a != b ^ offset)
                assert spectrum.count(0) == int(a == b ^ offset)
                if a == b ^ offset:
                    assert min(e for e in spectrum if e > 0) == 3
                weights.append(sum(t**e for e in spectrum))
                pooled[a] += weights[-1]
            assert sum(weights) == Z*(1+3*t**2)
            assert weights[b ^ offset] / sum(weights) == exact
        assert all(w / sum(pooled) == F(1, 4) for w in pooled)
    print("Checked 64 spectra of 128 levels each. Every incorrect report costs at least 1.")
    print(f"Shared calibration: {exact} = {float(exact):.10f}. Independent tags: 1/4.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    matrices()
    support()
    spectrum()
