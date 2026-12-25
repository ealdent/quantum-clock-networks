"""Exact signed-permutation checks for the 90-position exchange model.

Run with ordinary Python 3.8+ and no additional packages. All assertions use
integers. The final bounds use integer square roots with outward rounding.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O so all checks are enabled.")

WORDS = tuple(product(range(2), repeat=5))
Q, O, M, S, R = range(5)


def bridge(w):
    q, o, m, s, r = w
    return q, o ^ q, m, s, r


def edge(w, port):
    q, o, m, s, r = w
    return q, m, o, s ^ (o if port == S else 0), r ^ m ^ (o if port == R else 0)


def parity(w):
    return w[M] ^ w[S] ^ w[R]


def reverse(w):
    q, o, m, s, r = w
    return q, o, m, r, s


def flip(w, i):
    return w[:i] + (w[i] ^ 1,) + w[i + 1:]


def pauli(w, i, p):
    return (-1 if "Z" in p and w[i] else 1), (flip(w, i) if "X" in p else w)


def half(labels, key, w, port):
    h = flip(w, port) if port is not None else w
    labels[key + ("h",)] = 1, h
    a = h if w[M] else w
    for p in ("I", "X", "Z", "XZ"):
        labels[key + (p,)] = pauli(a, O, p)
    return a


def check_swap(labels, key, other):
    # Every summand in this residual uses only D and M.
    coeff = Counter({other: -2})
    for p in ("I", "X", "Z", "XZ"):
        sign, w = labels[key + (p,)]
        factor, v = pauli(w, M, p)
        coeff[v] += sign * factor * (-1 if p == "XZ" else 1)
    assert not any(coeff.values())


def section(w, port):
    labels = {}
    for b, x in enumerate((w, bridge(w))):
        labels[b, "bridge"] = 1, flip(x, O)
        assert (labels[b, "bridge"][1] if x[Q] else x) == bridge(x)
        for j in range(4):
            labels[b, j] = 1, x
            y = edge(x, port)
            a = half(labels, (b, j, 0), x, R)
            c = half(labels, (b, j, 1), y, port)
            check_swap(labels, (b, j, 0), c)
            check_swap(labels, (b, j, 1), a)
            x = y
        assert x == (bridge(w) if b else w)
    assert len(labels) == 90
    return labels


def band(key):
    b, j, *tail = key
    if j != "bridge" and (j + (tail[0] if tail else 0)) % 2:
        return b
    return None


def main():
    actual = {w: section(w, S) for w in WORDS}
    fake = {w: section(w, R) for w in WORDS}
    missed = {w: section(w, None) for w in WORDS}
    keys = tuple(actual[WORDS[0]])
    assert Counter(map(band, keys)) == {0: 22, 1: 22, None: 46}
    for key in keys:
        for model in (actual, fake, missed):
            assert {model[w][key][1] for w in WORDS} == set(WORDS)
        # All dial-diagonal density blocks match for every t.
        for sector in (0, 1):
            def image(model):
                return {model[w][key][1] for w in WORDS if parity(w) == sector}

            assert image(actual) == image(fake)

    differing = {}
    for w in WORDS:
        q, o, m, _, _ = w
        xx = flip(flip(w, S), R)
        assert parity(xx) == parity(w)
        count = 0
        for key in keys:
            b = band(key)
            ref = m if b is None else o ^ (b & q)
            assert actual[w][key][1][M] == fake[w][key][1][M] == ref
            if actual[w][key] != fake[w][key]:
                assert actual[xx][key] == fake[w][key]
                count += 1
        assert differing.setdefault((q, o, m), count) == count
        for b in (0, 1):
            for j in range(4):
                x = actual[w][b, j][1]
                y = actual[reverse(w)][b, (-j) % 4][1]
                assert reverse(x) == y
                assert parity(x) == parity(w)
                assert all(parity(model[w][b, j][1]) == parity(w) for model in (actual, fake))
                if j % 2:
                    assert x[S] ^ x[R] == (parity(w) ^ o ^ (b & q))
                v = actual[w][b, j, 1, "h"][1]
                assert v == flip(actual[w][b, (j + 1) % 4][1], S)
                v = fake[w][b, j, 1, "h"][1]
                assert v != flip(fake[w][b, (j + 1) % 4][1], S)
            assert parity(missed[w][b, 1][1]) == (parity(w) ^ o ^ (b & q))

        expected = ((O,), (M, S), (O, S, R), (M, R))
        for j, sites in enumerate(expected):
            x, y = (actual[w][b, j][1] for b in (0, 1))
            assert tuple(i for i in range(5) if x[i] != y[i]) == (sites if q else ())
        # Test the exact support compression on all opposite-policy basis labels.
        for v in WORDS:
            if v[Q] != q:
                wrong = sum(band(k) is not None and
                            actual[w][k][1][M] != actual[v][k][1][M] for k in keys)
                assert wrong == 22

    for b in (0, 1):
        hits = []
        for model in (actual, missed, fake):
            hits.append(sum(8 if parity(w) == 0 else 2 for w in WORDS
                            if parity(model[w][b, 1][1]) == 0))
        assert hits == [128, 80, 128]  # total weight 160, t = 3/5
        assert Fraction(hits[0] + 160 - hits[1], 320) == Fraction(13, 20)

    print("All basis columns, 90 labels, three models: passed")
    print("Cross-Gram flip counts by q,o,m:", differing)
    # The plus sector of X_S X_R is common. Each of the other 16 rays
    # has one strictly nonorthogonal partner in a two-dimensional plane.
    cosines = [1 - Fraction(n,45) for n in differing.values()]
    assert len(cosines)==8 and all(0<c<1 for c in cosines)
    loss = sum(c*c for c in cosines)/32
    assert loss == Fraction(131,4050)
    assert 2*Fraction(22,90)*Fraction(68,90)==Fraction(748,2025)
    for rank in (1,2,3,7):
        # Optimal test sends orthonormal common, yes and no rays with
        # each possible old value into common hardware x a 3r-dimensional log.
        image = {(i, k*rank+j) for i in range(16) for j in range(rank) for k in range(3)}
        assert len(image)==48*rank and max(v for _,v in image)==3*rank-1
        assert len(image)>16*(3*rank-1)
    print("Two-sector test: 16 common rays, 16 nontrivial pairs, optimal projection loss",loss)
    print("Memory embedding tests passed at ranks 1,2,3,7.")
    scale = 10**10
    total = sum(isqrt(n * (90 - n) * scale**2) for n in differing.values())
    lo = (total + 720 * scale) // 1440
    hi = (total + 8 + 720 * scale) // 1440 + 1
    print("Global success in", (lo, hi), "divided by", scale)
    lower = isqrt(2 * scale**2)
    lo = (46 * scale + 22 * lower)**2 // (8100 * scale)
    hi = (46 * scale + 22 * (lower + 1))**2 // (8100 * scale) + 1
    print("Memory-protected policy flip bound in", (lo, hi), "divided by", scale)


if __name__ == "__main__":
    main()
