"""Independent finite checks for the undated notebook.

At n=3 enumerate all 2^18 basis words, including incorrect marks.
At n=4,6 evaluate simultaneous one-cell measurements as matrices in
parity coordinates. Trace the hidden labels by summing probabilities,
not amplitudes. The two pad banks drop out after the parity transform.
"""
from math import sqrt
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

if not __debug__:
    raise RuntimeError("Enable Python assertions for these checks")


def bonds(a, n):
    # Bit 0 is the first cell to the right of the marked bond.
    left = ((a << 1) & ((1 << n) - 1)) | ((a >> (n-1)) ^ 1)
    return a ^ left


def eligible(a, n):
    b = bonds(a, n)
    return b ^ ((b >> 1) | ((b & 1) << (n-1)))


def answer(a, x, y, substitute):
    if not substitute:
        return a & x
    swap = (a << 1) ^ (a >> 1)  # no switch across the marked seam
    return a & (x ^ (swap & (x ^ y)))


def count(x):
    return int(x).bit_count()


def ordinary(n):
    good = [a for a in range(1 << n) if count(bonds(a, n)) == 1]
    assert len(good) == 2*n
    assert {a ^ bonds(a, n) for a in good} == set(good)
    gains = sum(count(a) < count(a ^ bonds(a, n)) for a in good)
    assert gains == n
    for d in range(1, n//2 + 1):
        assert sum(d <= count(a) <= n-d for a in good) == 2*(n-2*d+1)
    for a in good:
        linked = {a ^ (1 << i) for i in range(n) if eligible(a, n) >> i & 1}
        assert len(linked) == 2
        assert linked == {b for b in good if count(a ^ b) == 1}
        if 0 < count(a) < n:
            assert sorted(map(count, linked)) == [count(a)-1, count(a)+1]
        for i in range(n):
            assert (eligible(a ^ (1 << i), n) ^ eligible(a, n)) & (1 << i) == 0
    return good


def physical(substitute):
    n = 3
    z = np.arange(1 << (6*n))
    a, x, y, l, r, mark = tuple((z >> (i*n)) & 7 for i in range(6))
    wanted = answer(a, x, y, substitute) ^ l ^ r
    bits = np.array(list(map(count, range(8))))
    cost = bits[bonds(a, n)] - 1 + bits[mark ^ wanted]
    ok = np.flatnonzero(cost == 0)
    assert cost.min() == 0 and len(ok) == 2*n*2**(4*n)
    # A term is implemented directly by flipping the local data
    # and correcting the changed mark constraints, even on bad rows.
    def on_flags(target):
        diff = wanted ^ l ^ r ^ answer(target, x, y, substitute)
        return z ^ a ^ target ^ (diff << (5*n))

    right = on_flags(a ^ bonds(a, n))
    assert len(np.unique(right)) == len(z)
    assert np.array_equal(cost[right], cost)
    edges = []
    for bank in range(5):
        terms = []
        for i in range(n):
            bit = 1 << i
            if bank == 0:
                to = on_flags(a ^ (bit & eligible(a, n)))
            else:
                dx = x ^ (bit if bank == 1 else 0)
                dy = y ^ (bit if bank == 2 else 0)
                diff = wanted ^ l ^ r ^ answer(a, dx, dy, substitute)
                if bank in (3, 4):
                    diff ^= bit
                to = z ^ (bit << (bank*n)) ^ (diff << (5*n))
            assert np.array_equal(to[to], z)
            assert np.array_equal(cost[to], cost)
            terms.append(to)
            edges.append(np.searchsorted(ok, to[ok]))
        for j, to in enumerate(terms):
            other = terms[(j+1) % n] if bank == 0 else to
            assert np.array_equal(right[to], other[right])
    # The comparison graph on zero-cost words must have one component.
    source = np.tile(np.arange(len(ok)), len(edges))
    graph = csr_matrix((np.ones_like(source), (source, np.concatenate(edges))),
                       shape=(len(ok), len(ok)))
    assert (graph != graph.T).nnz == 0
    assert connected_components(graph, directed=False, return_labels=False) == 1
    return len(ok)


def receipt(n):
    """Use explicit complete label pairs, including all pad assignments."""
    mask = (1 << n) - 1
    choices = ordinary(n)

    def word(a, x, l, r):
        return a, l, r, l ^ r ^ (a & x)

    def history(old, new):
        return {(word(new, x, l, r), x, word(old, x, l, r))
                for x in range(mask+1) for l in range(mask+1) for r in range(mask+1)}

    # The independent spare bank factors out. Transport the first notebook
    # clockwise with a frozen log. Compare the entire positive support with
    # that of a static equation for the log at each destination.
    first = set()
    static = set()
    for a in choices:
        first.update(history(a, a ^ bonds(a, n)))
        other = a ^ ((a >> 1) | (((a & 1) ^ 1) << (n-1)))
        assert count(other) == 1
        static.update(history(a ^ other, a))
    assert first == static and len(first) == len(choices)*2**(3*n)

    # Equip the two alternatives with marker vectors (cos t,sin t)
    # and (sin t,cos t). Read the marker in the ordinary basis, or
    # measure the notebook detector leaving this marker untouched.
    H = np.array([[1., 1.], [1., -1.]])/sqrt(2)
    O = np.kron(np.array([[0., 1.], [1., 0.]]), H)
    for theta in np.linspace(0, np.pi/4, 17):
        tag = np.array([np.cos(theta), np.sin(theta)])
        for lamp in (0, 1):
            joint = np.zeros((4, 2))
            joint[0] = tag/sqrt(2)
            joint[2+lamp] = tag[::-1]/sqrt(2)
            hit = joint[0, 0]**2 + joint[2+lamp, 1]**2
            plus = np.sum(((np.eye(4)+O) @ joint / 2)**2)
            assert abs(2*(2*plus-1)**2 + (2*hit-1)**2 - 1) < 1e-12


def readout(n, substitute, phase=1.):
    size = 1 << n
    good = ordinary(n)
    candidates = sum(1 << i for i in range(0, n, 2))
    # Matrix coordinates are (flag, parity), with output zero for plus.
    X = np.array([[0., 1.], [1., 0.]])
    Z = np.diag([1., -1.])
    O = np.kron(X, (Z+X)/sqrt(2))
    R = (np.kron(Z, np.eye(2)) + O)/sqrt(2)
    np.testing.assert_allclose(R.T @ R, np.eye(4), atol=1e-14)
    np.testing.assert_allclose(R.T @ np.kron(Z, np.eye(2)) @ R, O, atol=1e-14)
    # Include only one copy of each pair when checking apparent memories.
    v = np.arange(size*size)
    x, y = v // size, v % size
    parity = {}
    for a in good:
        i = eligible(a, n) & candidates
        assert count(i) == 1 and a ^ i in good
        p = parity[a] = answer(a, x, y, substitute)
        assert np.array_equal(np.bincount(p, minlength=size),
                              np.bincount(a & x, minlength=size))
    for a in good:
        for i in range(n):
            bit = 1 << i
            if a & bit or not eligible(a, n) & bit:
                continue
            errors = parity[a] ^ (parity[a | bit] & a)
            assert np.count_nonzero(errors) == (len(v)//2 if substitute and a else 0)
            if np.any(errors):
                wrong = np.bitwise_or.reduce(errors)
                assert count(wrong) == 1
                high = parity[a | bit]
                old = (parity[a] & wrong) != 0
                assert np.array_equal(np.bincount(high[old], minlength=size),
                                      np.bincount(high[~old], minlength=size))
    # Full Born calculation. Keep the odd flags fixed, use identical
    # 4x4 matrices on all even cells, and look for the eligible flag.
    indices = np.arange(size*size)
    flags = indices // size
    test = eligible(flags, n) & candidates
    ok = np.array([count(t) == 1 for t in test])
    plus = ok & ((flags & test) == 0)
    quartets = []
    for j in range(0, n, 2):
        b = 1 << j
        u = indices[(indices & (b*size+b)) == 0]
        quartets.append(u[:, None] + np.array([0, b, size*b, size*b+b]))
    # In the same setting read X on every intervening parity. Its sign
    # equals X on the mark. The selected neighbour depends only on the
    # intervening flags, never on these signs or any hidden lamp.
    right = test << 1
    near = np.where((test == 1) | ((flags & right) != 0), right, test >> 1)
    side = (indices & near) == 0
    pairs = []
    for j in range(1, n, 2):
        b = 1 << j
        u = indices[(indices & b) == 0]
        pairs.append(u[:, None] + np.array([0, b]))
    H = np.array([[1., 1.], [1., -1.]])/sqrt(2)
    table = np.zeros((2, 2))
    for rows in np.array_split(v, max(1, len(v)//64)):
        psi = np.zeros((len(rows), size*size), dtype=np.result_type(phase, float))
        for a in good:
            psi[np.arange(len(rows)), a*size + parity[a][rows]] = phase**count(a)
        for block in quartets:
            psi[:, block] = psi[:, block] @ R.T
        for pair in pairs:
            psi[:, pair] = psi[:, pair] @ H.T
        assert not np.any(psi[:, ~ok])
        prob = np.sum(np.abs(psi)**2, axis=0)
        for a in (0, 1):
            for b in (0, 1):
                table[a, b] += prob[(plus == bool(a)) & (side == bool(b))].sum()
    np.testing.assert_allclose(table.sum(), len(v)*2*n, rtol=1e-12)
    table /= table.sum()
    hit = (n+1)/(2*n) if substitute else 1.
    for a in (0, 1):
        for b in (0, 1):
            # W alone is fair, O detects agreement, O*W disagreement.
            corr = (hit + (2*b-1)*(1-hit))*phase.real/sqrt(2)
            assert abs(table[a, b] - (1 + (2*a-1)*corr)/4) < 1e-12
    # Every dephased row gives half in the selected flag, independently
    # of the other gates. With a copied flag the cross term is zero too.
    np.testing.assert_allclose(np.sum(R[:2]**2, axis=0), .5, atol=1e-14)
    return table[1].sum(), table.trace()


if __name__ == "__main__":
    for length in range(3, 13):
        ordinary(length)
    print("n=3..12   legal masks, neighbours, both arms and depth counts agree")
    assert physical(False) == physical(True) == 24576
    print("n=3       both laws on 262144 physical words, 24576 connected minima each")
    receipt(4)
    print("n=4       frozen and stationary receipt amplitudes agree, 17 marker strengths saturate the bound")
    for length in (4, 6):
        fixed, null = readout(length, False)
        swapped, error = readout(length, True)
        d = (length+1)/(2*length)
        same, shifted = readout(length, False, complex(d, sqrt(1-d*d)))
        np.testing.assert_allclose([same, shifted, null], [swapped, .5, .5], atol=1e-12, rtol=0)
        print(f"n={length}       fixed {fixed:.9f}   substitution {swapped:.9f}   archive 0.500000000")
        print(f"          equal first {same:.9f}   product plus: phase {shifted:.9f}, substitution {error:.9f}")
