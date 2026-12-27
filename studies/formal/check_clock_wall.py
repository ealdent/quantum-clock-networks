"""Frustration test and blind recovery of arrows on a stationary ring.

The first test works directly on bond colors and all local clock words.
No interval parameterization or ban on loops is used to find the minimum.
The second works with the proven ground law, discards everything except
the input and emitted bits, and tries every explanation of each observation.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import comb, gcd, lcm, pi, sin

import numpy as np
from scipy.sparse.csgraph import connected_components

from check_clock_graph import OFF, code, reachable, ring, upward, words
from check_clock_token import arcs, laplacian, local_defects, tag


def broken(paint, q):
    return tuple(i for i, a in enumerate(paint)
                 if paint[(i+1) % len(paint)] != (a+1) % q)


def visible_tests(n, q, h, labels, data):
    """Diagonalize the legal block and trace the actual complex waves.

    The omitted configurations have diagonal excess >= 1. This block
    is invariant and its first positive eigenvalue is below one.
    Each visible label contains t plus the entire input and row word.
    """
    g, period, volume = gcd(n, q), lcm(n, q), 1+comb(n, 2)
    rate = 4*sin(pi/period)**2
    high = rate/volume
    low = high/(1+n*rate)
    eigen = np.linalg.eigvalsh(h.toarray())
    assert max(abs(eigen[:g])) < 2e-12
    assert low-2e-12 <= eigen[g] <= high+2e-12 < 1
    times = {(k % n, (s+k) % q): k for s in range(g) for k in range(period)}
    assert len(times) == n*q
    phase = np.array([np.exp(2j*pi*times[t, c]/period) for t, c, _, _ in data])
    trial = phase/np.sqrt(len(phase))
    assert abs(np.vdot(trial, h @ trial)-high) < 2e-12
    # Keep t as a classical outcome. Trace the color within that outcome.
    # No measurement basis for the remaining words is fixed in this test.
    columns = {key: i for i, key in enumerate(sorted(set(d[2] for d in data)))}
    index = tuple(np.array(a) for a in zip(*[(t, c, columns[x]) for t, c, x, _ in data]))
    assert len(set(zip(*index))) == len(data)

    def partial(u, v):
        a = np.zeros((n, q, len(columns)), dtype=complex)
        b = np.zeros_like(a)
        a[index] = u
        b[index] = v
        return np.einsum('tci,tcj->tij', a, b.conj())

    null = [np.asarray(labels == k, float)*np.sqrt(g/len(labels)) for k in range(g)]
    ref = partial(null[0], null[0])
    for i, u in enumerate(null):
        assert np.max(abs(h @ u)) < 2e-12
        assert abs(np.vdot(u, trial)) < 2e-12
        for j, v in enumerate(null):
            assert np.max(abs(partial(u, v) - (ref if i == j else 0))) < 2e-12
    assert np.max(abs(partial(trial, trial)-ref)) < 2e-12
    if g > 1:
        superposition = (null[0]+2j*null[1])/np.sqrt(5)
        assert np.max(abs(partial(superposition, superposition)-ref)) < 2e-12
    result = f"  period={period} gap={eigen[g]:.9f} bounds=[{low:.9f},{high:.9f}]"
    if n == 6:
        # A second profile biases the position distribution. Read the
        # marked OR relay on each actual diagram, including the blank ones.
        t = index[0]
        tilt = np.minimum(t, n-t).astype(float)
        tilt /= np.linalg.norm(tilt)
        assert abs(tilt @ (h @ tilt)-3/152) < 2e-12
        hit = [3 in reachable(z, 0) for _, _, _, z in data]
        assert abs(np.sum(abs(trial[hit])**2)-1/12) < 2e-12
        assert abs(np.sum(tilt[hit]**2)-1/152) < 2e-12
        distance = sum(np.sum(abs(np.linalg.eigvalsh(d))) for d in partial(tilt, tilt)-ref)/2
        assert 1/12-1/152 <= distance <= np.sqrt(volume*(n+1)*3/152)
        result += f" tilt_distance={distance:.9f}"
    print(result)


def colors(n, q, binary=False):
    """Group the full space by diagonal wall count, a conserved quantity."""
    g = ring(n)
    paints = list(product(range(q), repeat=n))
    defects = {p: broken(p, q) for p in paints}
    # Check every possible forward slide, even on multi-defect states.
    slides = defaultdict(list)
    for p, wrong in defects.items():
        for i in wrong:
            j = (i+1) % n
            if j not in wrong:
                r = p[:j]+((p[i]+1) % q,)+p[j+1:]
                assert set(defects[r]) == (set(wrong)-{i}) | {j}
                slides[p].append((i, j, r))

    # Positivity rules out larger counts once the bound is attained.
    floor = min(map(len, defects.values()))
    assert floor == int(n % q != 0)
    keep = [p for p in paints if len(defects[p]) == floor]
    assert len(keep) == (n*q if floor else q)
    inputs = list(product((0, 1) if binary else (0,), repeat=n))
    basis = words(g, (0, 1) if binary else (0,))
    rank = {x: k for k, x in enumerate(basis)}
    size = len(basis)*len(inputs)
    start = {(p, a): l*size+k*len(basis)
             for l, p in enumerate(keep) for k, a in enumerate(inputs)}
    penalty = np.empty(len(keep)*size)
    links, fields = [], []
    for a in inputs:
        # program XOR (incoming left OR incoming right)
        table = tuple(1 if b else 14 for b in a) if binary else (0,)*n
        steps = [(k, i, rank[y], sum(v is not OFF for v in y[i][0]))
                 for k, x in enumerate(basis) for i, y in upward(g, x, table)]
        for p in keep:
            wall, = defects[p] or (-1,)
            lo = start[p, a]
            penalty[lo:lo+len(basis)] = [local_defects(g, x, table, wall) for x in basis]
            links.extend((lo+k, lo+h) for k, i, h, m in steps if m == int(i != wall))
            for i, j, r in slides[p]:
                links.extend((lo+k, start[r, a]+k) for k, x in enumerate(basis)
                             if x[i] is OFF and x[j] is OFF)
            if binary:
                for i, b in enumerate(a):
                    if b == 0:
                        other = start[p, a[:i]+(1,)+a[i+1:]]
                        fields.extend((lo+k, other+k) for k, x in enumerate(basis) if x[i] is OFF)
    # For a fair field the input-flip Laplacian edges have weight 1/2.
    h = laplacian(len(penalty), links, penalty)
    if fields:
        h += laplacian(len(penalty), fields, np.zeros_like(penalty))/2
    ground = np.flatnonzero(penalty == 0)
    assert np.max(abs(h @ (penalty == 0).astype(float))) == 0
    count, labels = connected_components(h[ground][:, ground], directed=False)
    if floor == 0:
        assert not binary
        assert count == len(ground) == 3*q
        assert {code(basis[k % len(basis)]) for k in ground} == {"0"*n, "2"*n, "3"*n}
    else:
        assert count == gcd(n, q)
        assert len(ground) == n*q*(1+comb(n, 2))*len(inputs)
        expected = {(t, tag(n, t, l, r), a) for t, l, r in arcs(n) for a in inputs}
        for c in range(count):
            found = Counter()
            for k in ground[labels == c]:
                s, u = divmod(k, size)
                a, x = divmod(u, len(basis))
                t, = defects[keep[s]]
                found[t, code(basis[x]), inputs[a]] += 1
            assert set(found) == expected and set(found.values()) == {q//count}
    print(f"n={n} q={q} {'qubits' if binary else 'constant'} "
          f"product={size*q**n} min_wall_block={len(penalty)} "
          f"min_energy={floor} basis_at_min={len(ground)} ground_dimension={count}")
    if floor:
        entries = []
        for k in ground:
            s, x = divmod(k, size)
            t, = defects[keep[s]]
            entries.append((t, keep[s][t], x, code(basis[x % len(basis)])))
        visible_tests(n, q, h[ground][:, ground], labels, entries)


def emission(n, t, a, b, p):
    out = [None]*n
    edges = set()
    if a >= 0:
        out[t] = p[t]
        for direction, steps in ((1, a), (-1, b)):
            for k in range(steps):
                i, j = (t+k*direction) % n, (t+(k+1)*direction) % n
                edges.add((i, j))
                out[j] = p[j] ^ out[i]
    return tuple(out), edges


def disputed_arm(p, t, direction, steps):
    # A candidate at depth h can replace the actual root precisely when
    # all inputs through h equal the root bit and its own output equals it.
    # For a prefix of ones only even h work. The farthest such root
    # reverses all arrows up to h. Tested against brute-force decoding.
    k = 0
    while k < steps and p[(t+direction*(k+1)) % len(p)] == p[t]:
        k += 1
    return k - p[t]*(k % 2)


def patterns(n):
    configs = arcs(n)
    programs = list(product((0, 1), repeat=n))
    mass = len(programs)*len(configs)
    groups = defaultdict(list)
    hidden = defaultdict(Counter)
    totals = Counter()
    lost = Counter()
    clean = Counter()
    outputs = {}
    support = set()
    for z in configs:
        t, a, b = z
        word = tag(n, *z)
        active = {i for i, k in enumerate(word) if k != '0'}
        paths = [reachable(word, i) for i in range(n)]
        images = set()
        for p in programs:
            y, edges = emission(n, *z, p)
            assert len(edges) == max(0, len(active)-1)
            images.add(tuple(v if v is not None else p[i] for i, v in enumerate(y)))
            hidden[y][t] += 1
            groups[p, y].append((z, edges))
            outputs[z, p] = y
            for i, j in edges:
                assert (y[i] ^ y[j]) == p[j]
        assert len(images) == len(programs)
        for p in programs:
            for i in range(n):
                toggled = p[:i]+(1-p[i],)+p[i+1:]
                assert {j for j, (s, r) in enumerate(zip(outputs[z, p], outputs[z, toggled]))
                        if s != r} == paths[i]

    for y, hist in hidden.items():
        live = {i for i, v in enumerate(y) if v is not None}
        assert set(hist) == (live or set(range(n)))
        assert set(hist.values()) == {2**(n-len(live))}

    for (p, y), options in groups.items():
        agreed = set.intersection(*(edges for _, edges in options))
        if len(agreed) != len(options[0][1]):
            support.add(p)
        for (t, a, b), edges in options:
            missing = edges - agreed
            assert len(missing) == disputed_arm(p, t, 1, a)+disputed_arm(p, t, -1, b)
            assert edges-{(j, i) for _, e in options for i, j in e} == agreed
            lost[t, a, b] += len(missing)
            clean[t, a, b] += int(not missing)
            totals["arrows"] += len(edges)
            totals["certified"] += len(agreed)
            totals["ambiguous"] += len(missing)
            totals["all"] += int(not missing)
    for z in configs:
        t, a, b = z
        assert (len(programs)//4 if a+b >= 1 else 0) <= lost[z] < 2*len(programs)
        if min(a, b) >= 2:
            assert 32*clean[z] == 13*len(programs)
    for start in range(n):
        assert tuple(int((i-start) % n % 2 == 0) for i in range(n)) not in support
    if n >= 4:
        for p in programs:
            loop = p+p[:2]
            # Test every possible supplied binary assignment for n <= 8.
            obstruction = any(loop[i:i+2] == (0, 0) or loop[i:i+3] == (1, 1, 1)
                              for i in range(n))
            assert (p in support) == obstruction
    m = comb(n, 2)
    assert Fraction(totals["arrows"], mass) == Fraction((2*n-4)*m, 3*(1+m))
    report = ' '.join(f'{key}={Fraction(v, mass)}' for key, v in totals.items())
    print(f"n={n} samples={mass} {report} universal_inputs={len(programs)-len(support)}")


if __name__ == "__main__":
    for N, Q in [(3, 2), (4, 3), (5, 2), (6, 2), (6, 4), (6, 5)]:
        colors(N, Q)
    colors(3, 2, binary=True)
    print("Independent fair inputs. First three columns after samples are mean edge counts.")
    for N in range(3, 9):
        patterns(N)
