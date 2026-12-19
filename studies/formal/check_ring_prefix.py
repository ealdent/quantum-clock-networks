"""Exercise the full-input tests of the lower bound on mixed prefix effects.

This calculation uses actual endpoint occupations and the unpadded local
spaces. The comparisons include inputs outside the sensing subspace.
"""
from itertools import product

import numpy as np


def columns(n):
    # Clockwise order P A Q C on the square, P A C Q B on the pentagon.
    # One layout uses a,b,c,d and the other a,b,t,y with a repeated y.
    assignments = list(product((0, 1), repeat=4))
    if n == 4:
        edges = [(a, b, d, c) for a, b, c, d in assignments]
        pairs, satellites, reference = [(1, 3)], {0, 2}, 5
    else:
        edges = [(a, t, b, y, y) for a, b, t, y in assignments]
        pairs, satellites, reference = [(1, 4), (2, 4)], {0, 3}, 2
    aux = list(product((0, 1), repeat=len(pairs)))
    code, dims = [], []
    for i in range(n):
        incident = [k for k, pair in enumerate(pairs) if i in pair]
        dims.append(4 * 2**len(incident))
        slot = np.empty((16, len(aux)), dtype=int)
        for s, word in enumerate(edges):
            for f, bits in enumerate(aux):
                value = 2 * word[i] + 1 - word[i-1]
                for k in incident:
                    value = 2 * value + bits[k]
                slot[s, f] = value
        code.append(slot)
    return code, dims, satellites, reference


def test_table(code, effects, satellites):
    # Compute <z,w;Bell|tensor_i M_i|z,w;Bell> using two Bell indices.
    # z gives all nonsatellite registers and w gives both satellites.
    b = code[0].shape[1]
    terms = np.ones((16, 16, b, b), dtype=complex)
    for i, (labels, m) in enumerate(zip(code, effects, strict=True)):
        slots = labels[None, :] if i in satellites else labels[:, None]
        terms *= m[slots[..., :, None], slots[..., None, :]]
    table = terms.sum(axis=(-1, -2)) / b
    np.testing.assert_allclose(table.imag, 0, atol=1e-15)
    return table.real


def verify(table, ref):
    assert table.min() >= -1e-15 and table.max() <= 1 + 1e-15
    p = table.diagonal()
    np.testing.assert_allclose(table * table.T, np.outer(p, p), atol=1e-25, rtol=1e-11)
    assert min(table[0, ref], table[-1, ref]) >= p[0] * p[-1] - 1e-25


def gram(x):
    m = x.conj().T @ x
    return m / m.trace().real


def check(n, rng):
    code, dims, satellites, ref = columns(n)
    root = test_table(code, [np.eye(d) / d for d in dims], satellites)
    np.testing.assert_allclose(root, 1 / np.prod(dims), rtol=1e-12, atol=0)
    bad = 0
    for _ in range(12):
        matrices = [rng.normal(size=(d+1, d)) + 1j*rng.normal(size=(d+1, d)) for d in dims]
        parent = [gram(a) for a in matrices]
        base = test_table(code, parent, satellites)
        verify(base, ref)
        # A terminal row can be contracted before squaring. This also
        # tests the coherent cross terms that a classical mixture loses.
        rows = [a[0] / np.linalg.norm(a[0]) for a in matrices]
        pure = test_table(code, [np.outer(r.conj(), r) for r in rows], satellites)
        waves = np.prod([r[labels] for r, labels in zip(rows, code, strict=True)], axis=0)
        np.testing.assert_allclose(pure.diagonal(), abs(waves.sum(axis=1))**2 / waves.shape[1],
                                   rtol=1e-11, atol=1e-20)
        verify(pure, ref)
        for i, a in enumerate(matrices):
            # The last child has zero trace and contributes zero.
            parts = (a[:2], a[2:], a[:0])
            average = np.zeros_like(base)
            for part in parts:
                weight = np.linalg.norm(part)**2 / np.linalg.norm(a)**2
                if weight == 0:
                    assert not part.size
                    continue
                child = parent.copy()
                child[i] = gram(part)
                end = test_table(code, child, satellites)
                average += weight * end
                verify(end, ref)
                for t in (0.2, 0.51, 0.875):
                    mid = parent.copy()
                    mid[i] = (1-t) * parent[i] + t * child[i]
                    table = test_table(code, mid, satellites)
                    verify(table, ref)
                    np.testing.assert_allclose(table, (1-t) * base + t * end, atol=1e-20, rtol=1e-11)
            np.testing.assert_allclose(average, base, atol=1e-20, rtol=1e-11)
        # Negative control. Mix two records that changed a satellite AND
        # a nonsatellite. Such a segment generally loses the swap identity.
        other = parent.copy()
        for i in (0, 1):
            other[i] = gram(matrices[i][:2])
        mixed = (base + test_table(code, other, satellites)) / 2
        if not np.allclose(mixed * mixed.T, np.outer(mixed.diagonal(), mixed.diagonal()),
                           atol=1e-25, rtol=1e-7):
            bad += 1
    assert bad == 12
    print(f"N={n}  tests per table=256  one-site splits={12*n}  "
          f"interpolations={12*n*2*3}  two-site controls rejected={bad}/12")


if __name__ == "__main__":
    rng = np.random.default_rng(20261219)
    check(4, rng)
    check(5, rng)
    print("Passed mixed-prefix, terminal, off-code swap, corner and interpolation checks.")
