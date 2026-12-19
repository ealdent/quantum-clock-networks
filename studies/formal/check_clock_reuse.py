"""Internal program registers and simultaneous tests across trials.

The three-site calculation keeps every record, including unintelligible
ones. The six-site test counts self-consistent answers for all ordered
pairs of sampled diagrams before taking any probability average.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, prod, sqrt

import numpy as np
from scipy.sparse import block_diag, coo_matrix

from check_clock_graph import OFF, ring
from check_clock_token import arcs, rates, raw, tag


def fields(n, choices):
    """Build the local projectors independently of the policy Hamiltonians."""
    programs = list(product((0, 1), repeat=n))
    masks = [[15 if p[0] else 0, 14 if p[1] else 8, 6 if p[2] else 14] for p in programs]
    blocks, valid = [], []
    for table in masks:
        basis, op, _, _, locations = raw(n, table, (0, 1))
        blocks.append(op)
        valid.append(locations)
    dim = len(basis)*n
    free = [np.tile([x[i] is OFF for x in basis], n) for i in range(n)]
    base = block_diag(blocks, format="csr")
    for kind, vectors in choices.items():
        v = np.array(vectors, dtype=complex)
        v /= np.linalg.norm(v, axis=1)[:, None]
        pin = [np.eye(2)-np.outer(z, z.conj()) for z in v]
        rows, cols, coeff = [], [], []
        psi = np.zeros(len(programs)*dim, complex)
        sector, prior = [], []
        for a, p in enumerate(programs):
            amp = prod(v[i, b] for i, b in enumerate(p))
            indices = a*dim + np.asarray(list(valid[a].values()))
            psi[indices] = amp/sqrt(len(indices))
            prior.append(abs(amp)**2)
            sector.extend(indices)
            for i, b in enumerate(p):
                mask = np.flatnonzero(free[i])
                for k in range(2):
                    c = programs.index((*p[:i], k, *p[i+1:]))
                    # Activated records cannot be altered by the input terms.
                    rows.append(a*dim+mask)
                    cols.append(c*dim+mask)
                    coeff.append(np.full(len(mask), pin[i][b, k]))
        f = coo_matrix((np.concatenate(coeff), (np.concatenate(rows), np.concatenate(cols))),
                       shape=base.shape).tocsr()
        h = base+f
        assert np.max(abs(h-h.conj().T)) < 2e-12
        assert np.linalg.norm(h @ psi) < 2e-12
        assert abs(np.vdot(psi, psi)-1) < 2e-12
        # Every state orthogonal to the clean block pays at least one
        # diagonal fault. Check that no zero-energy direction was missed.
        live = h[sector][:, sector]
        assert h[sector, :].nnz == live.nnz
        spec = np.linalg.eigvalsh(live.toarray())
        assert abs(spec[0]) < 1e-11 and spec[1] > 1e-6
        for z in valid[0]:
            observed = [abs(psi[a*dim+valid[a][z]])**2 for a in range(len(programs))]
            assert np.allclose(observed, np.array(prior)/len(valid[0]), atol=1e-12, rtol=0)
        print(f"n=3 {kind} input fields raw={h.shape[0]} valid={len(sector)} "
              f"separation on valid block={spec[1]:.8f}")


def adjacency(z):
    n = len(z)
    return tuple(sum(1 << j for j, digit in enumerate(z) if digit != "0"
                     and i in ring(n)[j] and (int(digit)-1) & (1 << ring(n)[j].index(i)))
                 for i in range(n))


def closure(edges):
    rows = list(edges)
    for k, row in enumerate(rows):
        for i, r in enumerate(rows):
            if r & (1 << k):
                rows[i] |= row
    return rows


def solutions(edges):
    """OR on all inputs, broadcast to both outputs, as a truth table."""
    return sum(bits == tuple(int(any(b and row >> j & 1 for row, b in zip(edges, bits)))
                             for j in range(len(edges)))
               for bits in product((0, 1), repeat=len(edges)))


def trial_sets(n):
    return [adjacency(tag(n, *z)) for z in arcs(n)]


def paired(n):
    trials = trial_sets(n)
    assert len(trials) == n*(1+comb(n, 2))
    assert all(solutions(a) == 1 for a in set(trials))
    routes = [closure(a) for a in trials]
    d = n//2
    for k in range(1, n):
        assert sum(row[0] >> k & 1 for row in routes)/len(routes) == rates(n, k)[0]
    count = Counter(trials)
    hist = Counter()
    cache = {}
    for a, b in product(count, repeat=2):
        union = tuple(x | y for x, y in zip(a, b))
        if union not in cache:
            r = closure(union)
            cyclic = any(bits >> j & 1 for j, bits in enumerate(r))
            size = solutions(union)
            assert size >= 1 and (size != 1) == cyclic
            cache[union] = size
        hist[cache[union]] += count[a]*count[b]
    joint = len(trials)**2
    assert sum(hist.values()) == joint
    forward = [r[0] >> d & 1 for r in routes]
    reverse = [r[d] & 1 for r in routes]
    opposed = sum(forward)*sum(reverse)
    assert sum(p*q for p, q in zip(forward, reverse)) == 0
    assert joint-hist[1] >= 2*opposed
    score = sum(k*v for k, v in hist.items())
    assert score >= joint+2*opposed
    print(f"n={n} independent pairs={joint} one opposed test={opposed} "
          f"cyclic unions={joint-hist[1]} OR weight={Fraction(score,joint)} "
          f"shared OR weight=1")
    return hist


def joint_programs(n):
    """All 96 shared diagrams and random adaptive two-bit tables at each lab.

    The computation at active sites builds the readings in both orders
    of the two arms. A separate exhaustive fixed-point enumeration sees
    every incoming bit and the absences. Dormant lab outputs are latent.
    """
    rng = np.random.default_rng(4011)
    masks = np.array(list(product(range(4), repeat=n)))
    def address(vals, z, j):
        # Missing input has address 0, each two-bit message has address 1..4.
        code = 0
        for k, i in enumerate(ring(n)[j]):
            if z[j] != "0" and (int(z[j])-1) >> k & 1:
                code += (vals[..., i]+1)*5**k
        return code
    sets = arcs(n)
    # Exercise non-separable choices at every site, including blanks and
    # records for which the two messages disagree.
    for t, a, b in sets:
        table = rng.integers(4, size=(n, 25))
        z = tag(n, t, a, b)
        valid = np.ones(len(masks), dtype=bool)
        for j in range(n):
            valid &= masks[:, j] == table[j, address(masks, z, j)]
        assert sum(valid) == 1
        root = [t] if a >= 0 else []
        plus = [(t+r) % n for r in range(1, a+1)]
        minus = [(t-r) % n for r in range(1, b+1)]
        for order in (root+plus+minus, root+minus+plus):
            result = np.zeros(n, dtype=int)
            for j in order:
                result[j] = table[j, address(result, z, j)]
            assert np.array_equal(result[order], masks[valid][0, order])
    print(f"n={n} held-out upper and lower arm orders agree for {len(sets)} "
          f"two-stream control settings, {len(masks)} candidate replies each")


if __name__ == "__main__":
    fields(3, {"pinned": [(1, 0), (0, 1), (1, 0)],
               "complex": [(1, 1j), (1+1j, -2j), (0, 1)]})
    for size in (3, 4, 5, 6):
        paired(size)
    joint_programs(6)
