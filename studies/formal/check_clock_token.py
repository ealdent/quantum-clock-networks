"""Independent finite checks for a stationary ring with one particle.

The raw operator is assembled from local tests. Enumeration by arm lengths,
the Fourier reduction, and all analytic probabilities are separate checks.
"""
from math import comb, pi, sin, sqrt

import numpy as np
from scipy.sparse import coo_matrix, diags
from scipy.sparse.csgraph import connected_components
from scipy.sparse.linalg import eigsh

from check_clock_graph import OFF, code, emit, ordered, reachable, ring, upward, words


def local_defects(g, x, table, t):
    """One penalty per failed site, even for multiple faults there."""
    faults = 0
    for i, r in enumerate(x):
        if r is OFF:
            continue
        view, bit = r
        ok = bit == emit(table, i, view)
        ok &= sum(v is not OFF for v in view) == int(i != t)
        for j, slot in zip(g[i], view):
            if x[j] is OFF:
                ok &= slot is OFF
            else:
                incoming = x[j][0][g[j].index(i)]
                ok &= (slot is OFF) != (incoming is OFF)
                ok &= slot is OFF or slot == x[j][1]
        faults += int(not ok)
    return faults


def laplacian(size, links, penalty):
    row, col = zip(*links)
    a = coo_matrix((np.ones(len(row)), (row, col)), shape=(size, size)).tocsr()
    a = (a+a.T).tocsr()
    assert a.max() == 1 and a.nnz == 2 * len(links)
    return (diags(a @ np.ones(size) + penalty)-a).tocsr()


def raw(n, table, bits):
    """Use all local product words, with no order or connectivity test."""
    g = ring(n)
    basis = words(g, bits)
    ix = {x: i for i, x in enumerate(basis)}
    dim = len(basis)
    penalty = np.empty(n*dim, dtype=int)
    links = []
    for k, x in enumerate(basis):
        ups = [(i, ix[y], sum(v is not OFF for v in y[i][0]))
               for i, y in upward(g, x, table)]
        for t in range(n):
            a = t*dim+k
            penalty[a] = local_defects(g, x, table, t)
            j = (t+1) % n
            if x[t] is OFF and x[j] is OFF:
                links.append((a, j*dim+k))
            for i, y, parents in ups:
                if parents == int(i != t):
                    links.append((a, t*dim+y))
    h = laplacian(n*dim, links, penalty)
    good = np.flatnonzero(penalty == 0)
    indicator = (penalty == 0).astype(float)
    assert np.max(abs(h @ indicator)) == 0
    assert connected_components(h[good][:, good], directed=False)[0] == 1
    actual = {(k//dim, code(basis[k % dim])): k for k in good}
    assert len(actual) == len(good) == n*(1+comb(n, 2))
    assert set(actual) == {(t, tag(n, t, a, b)) for t, a, b in arcs(n)}
    return basis, h, penalty, links, actual


def pairs(n):
    """(-1,-1) is the only all-dormant state per position."""
    return [(-1, -1)] + [(a, b) for a in range(n-1) for b in range(n-1-a)]


def arcs(n):
    return [(t, a, b) for t in range(n) for a, b in pairs(n)]


def tag(n, t, a, b):
    s = ["0"]*n
    if a >= 0:
        s[t] = "1"
        for i in range(1, a+1):
            s[(t+i) % n] = "2"
        for i in range(1, b+1):
            s[(t-i) % n] = "3"
    return "".join(s)


def arm_links(n):
    ix = {ab: k for k, ab in enumerate(pairs(n))}
    edges = [(0, ix[0, 0])]
    for (a, b), k in ix.items():
        if a >= 0 and a+b < n-2:
            edges.extend(((k, ix[a+1, b]), (k, ix[a, b+1])))
    return edges


def folded(n, mode):
    m = 1+comb(n, 2)
    d = np.zeros(m)
    d[0] = 4*sin(pi*mode/n)**2
    return laplacian(m, arm_links(n), d)


def arc_matrix(n):
    m = 1+comb(n, 2)
    edges = [(m*t+k, m*t+l) for t in range(n) for k, l in arm_links(n)]
    edges += [(m*t, m*((t+1) % n)) for t in range(n)]
    return laplacian(m*n, edges, 0)


def compare(n):
    basis, h, penalty, links, actual = raw(n, (0,)*n, (0,))
    keys = [(t, tag(n, t, a, b)) for t, a, b in arcs(n)]
    indices = [actual[z] for z in keys]
    clean = h[indices][:, indices]
    assert (clean-arc_matrix(n)).nnz == 0
    # Delete all coherence between different clock words, retaining
    # coherence of the unbound particle. Test every single clock too.
    site = [0]*n
    for x, y in links:
        assert bool(penalty[x]) == bool(penalty[y])
        if penalty[x]:
            continue
        changes = [k for k, (a, b) in enumerate(zip(basis[x % len(basis)],
                                                     basis[y % len(basis)])) if a != b]
        assert len(changes) <= 1
        for i in changes:
            site[i] += 1
    assert set(site) == {1+(n-1)*(n-2)}
    # Each removed undirected edge deletes two off-diagonal terms.
    def cost(labels):
        mask = np.equal.outer(labels, labels)
        return np.sum(mask * clean.toarray())/len(keys)
    dephased = cost([x for t, x in keys])
    assert dephased == 2*sum(site)/len(keys)
    for i, edges in enumerate(site):
        assert cost([x[i] != '0' for t, x in keys]) == 2*edges/len(keys)
    vs = np.linalg.eigvalsh(clean.toarray())
    modes = np.sort(np.concatenate([np.linalg.eigvalsh(folded(n, k).toarray())
                                    for k in range(n)]))
    assert np.max(abs(modes-vs)) < 1e-11
    assert abs(vs[0]) < 1e-12 < vs[1] < 1  # all invalid words have cost >= 1
    print(f"n={n} raw={len(penalty)} links={len(links)} clean={len(keys)} "
          f"gap={vs[1]:.9f} clock_dephasing={dephased:.9f}")


def rates(n, d):
    count = n*(1+comb(n, 2))
    a = comb(n+1-d, 3)
    b = comb(d+1, 3)
    return (a+b)/count, a/count


def controls(n):
    # Product transfer matrix counts the independent edge orientations.
    # Two full cycles do not belong to the blank-connected component.
    t = np.array([[1, 1], [1, 2]], dtype=object)
    powers = [np.linalg.matrix_power(t, k) for k in range(n+1)]
    simple = [code(x) for x in ordered(ring(n), (0,)*n).values()]
    assert len(simple) == np.trace(powers[n])-2
    for d in range(1, n):
        ways = powers[n-d][1, 1]+powers[d][1, 1]-3
        assert sum(d in reachable(z, 0) for z in simple) == ways
    return (powers[n-n//2][1, 1]+powers[n//2][1, 1]-3)/len(simple)


def tilt(n):
    assert n % 2 == 0
    m = n//2
    x = np.array([min(t, n-t) for t, _, _ in arcs(n)], dtype=float)
    h = arc_matrix(n)
    norm = x @ x
    energy = x @ (h @ x) / norm
    assert abs(energy-6/((1+comb(n, 2))*(2*m*m+1))) < 1e-12
    ones = np.array([m in reachable(tag(n, *z), 0) for z in arcs(n)])
    prob = np.sum(x[ones]**2)/norm
    assert abs(prob-rates(n, m)[0]*3*(m-2)*(2*m-1)/(10*(2*m*m+1))) < 1e-12
    return energy, prob


def spectral():
    print("gap and response at opposite clocks, with unit link strengths")
    print("  n       n^4 lower     n^4 gap     n^4 upper    response     tilted     n^4 tilt cost")
    for n in (4, 6, 8, 12, 20, 40, 80, 160, 320):
        m = n//2
        # In nonzero Fourier blocks the potential increases with the
        # cycle frequency. The lowest positive frequency is the minimum.
        h = folded(n, 1)
        size = h.shape[0]
        assert size == 1+comb(n, 2)
        v0 = np.linspace(1., 2., size)
        vals, vecs = eigsh(h, k=1, sigma=0., which="LM", v0=v0, tol=1e-11)
        gap = vals[0]
        assert np.linalg.norm(h @ vecs[:, 0]-gap*vecs[:, 0]) < 1e-10
        if n <= 20:
            alt = np.linalg.eigvalsh(folded(n, 0).toarray())[1]
            assert alt > gap
        # A rank-one positive update has lowest eigenvalue below
        # the second eigenvalue of the zero-frequency block.
        phase = 4*sin(pi/n)**2
        upper = phase/size
        lower = upper/(1+n*phase)
        assert lower-1e-13 <= gap <= upper+1e-13
        prob = rates(n, m)[0]
        biased = prob*3*(m-2)*(2*m-1)/(10*(2*m*m+1))
        cost = 6/((1+comb(n, 2))*(2*m*m+1))
        if n <= 12:
            assert np.max(abs(np.array(tilt(n))-[cost, biased])) < 1e-12
        print(f"{n:3d}   {n**4*lower:12.5f} {n**4*gap:11.5f} {n**4*upper:12.5f} "
              f"{prob:11.7f} {biased:11.7f} {n**4*cost:13.6f}")
    assert abs(n**4*gap - 8*pi**2) < 1
    assert abs(n**4*cost - 24) < .1


if __name__ == "__main__":
    for size in (3, 4, 5, 6):
        compare(size)
    print(f"n=6 unrestricted uniform clean component, opposite output {controls(6):.9f}")
    spectral()
