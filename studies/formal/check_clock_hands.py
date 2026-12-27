"""Two local hands on a stationary ring. Reject bad clock and hand positions
by local tests and propagate spin matrices on all surviving edges, in both
directions. Compare with the formula that uses just the two readings.
"""
from collections import Counter, deque
from math import comb, pi, sin, sqrt

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components

from check_clock_graph import OFF, code
from check_clock_token import raw

PAIR = np.array([0, 1, 1, 0], dtype=complex)/sqrt(2)
PLUS = np.ones(4, dtype=complex)/2
UNIT = np.eye(4, dtype=complex)


def near(a, b, tol=2e-12):
    err = np.max(np.abs(a-b))
    assert err < tol, err


def exchange(n, j, k):
    row = np.arange(n)
    row[j], row[k] = k, j
    return row


def position_graph(n):
    """Use all 5^n words with the one-symbol alphabet. A dormant site
    without the particle incurs one penalty for each hand there.
    """
    basis, _, defects, links, valid = raw(n, (0,)*n, (0,))
    dim = len(basis)
    size = n*n*len(defects)
    off = np.array([[r is OFF for r in x] for x in basis], dtype=np.int8)
    miss = np.tile(off, (n, 1))
    for t in range(n):
        miss[t*dim:(t+1)*dim, t] = 0
    charge = (defects.astype(np.int8)[:, None, None] +
              miss[:, :, None] + miss[:, None, :]).reshape(-1)
    indices = np.arange(n*n, dtype=np.int32)
    left = np.empty((len(links), n*n), dtype=np.int32)
    right = np.empty_like(left)
    turns = np.zeros_like(left, dtype=np.int8)
    for i, (a, b) in enumerate(links):
        t, j = divmod(a, dim)
        u, k = divmod(b, dim)
        x, y = basis[j], basis[k]
        # + hand indexed first, - hand second. A fired gate is applied
        # to an arriving hand. The opposite transition is the adjoint.
        p = q = np.arange(n)
        if t != u:
            p = q = exchange(n, t, u)
        else:
            site, = [r for r in range(n) if x[r] != y[r]]
            if site != t:
                if y[site][0][0] is not OFF:
                    src = (site-1) % n
                    p = exchange(n, src, site)
                    turns[i] = (indices//n == src)
                elif y[site][0][1] is not OFF:
                    src = (site+1) % n
                    q = exchange(n, src, site)
                    turns[i] = 2*(indices % n == src)
        left[i] = a*n*n+indices
        right[i] = b*n*n + (p[:, None]*n+q[None, :]).reshape(-1)
    graph = csr_matrix((np.ones(left.size, dtype=np.int8),
                        (left.ravel(), right.ravel())), shape=(size, size))
    assert graph.nnz == left.size
    _, label = connected_components(graph, directed=False)
    clean, = np.flatnonzero(np.bincount(label, weights=charge) == 0)
    support = np.flatnonzero(label == clean)
    assert len(support) == n*(1+comb(n, 2)) == len(valid)
    assert set(support//(n*n)) == set(valid.values())
    # Identify rows in this component without using their readings.
    lookup = {row: i for i, row in enumerate(support)}
    kept = label[left] == clean
    edges = [(lookup[a], lookup[b], int(m))
             for a, b, m in zip(left[kept], right[kept], turns[kept])]
    rows = []
    for row in support:
        key, places = divmod(row, n*n)
        t, k = divmod(key, dim)
        p, q = divmod(places, n)
        rows.append((int(t), code(basis[k]), int(p), int(q)))
    return size, rows, edges


def heights(row):
    t, tag, p, q = row
    return (p-t) % len(tag), (t-q) % len(tag)


def counters(row, modulus):
    """Compute the display from local receipts, without using t."""
    _, tag, p, q = row
    out = [0 if d in '01' else None for d in tag]
    for _ in tag:
        for k, d in enumerate(tag):
            if d in '23':
                old = out[(k-1 if d == '2' else k+1) % len(tag)]
                if old is not None:
                    out[k] = (old+1) % modulus
    assert None not in out
    return out[p], out[q]


def propagate(rows, edges, l, r):
    start = rows.index((0, "0"*len(rows[0][1]), 0, 0))
    adj = [[] for _ in rows]
    gates = UNIT, np.kron(l, np.eye(2)), np.kron(np.eye(2), r)
    for a, b, d in edges:
        adj[a].append((b, gates[d]))
        adj[b].append((a, gates[d].conj().T))
    queue, matrix = deque([start]), {start: UNIT}
    while queue:
        a = queue.popleft()
        for b, gate in adj[a]:
            v = gate @ matrix[a]
            if b in matrix:
                near(v, matrix[b])
            else:
                queue.append(b)
                matrix[b] = v
    assert len(matrix) == len(rows)
    out = np.stack([matrix[k] for k in range(len(rows))])
    for j, row in enumerate(rows):
        a, b = heights(row)
        near(out[j], np.kron(np.linalg.matrix_power(l, a), np.linalg.matrix_power(r, b)))
    return out


def connections(rows, edges, rng):
    """Random complex bases test each column. Check the unique pinned
    zero mode by diagonalizing the actual connection Laplacian.
    """
    def random_gate():
        return np.linalg.qr(rng.normal(size=(2, 2))+1j*rng.normal(size=(2, 2)))[0]

    for _ in range(4):
        l, r = random_gate(), random_gate()
        matrix = propagate(rows, edges, l, r)
    gates = UNIT, np.kron(l, np.eye(2)), np.kron(np.eye(2), r)
    h = np.zeros((len(rows), 4, len(rows), 4), complex)
    for a, b, d in edges:
        h[a, :, a, :] += UNIT
        h[b, :, b, :] += UNIT
        h[b, :, a, :] -= gates[d]
        h[a, :, b, :] -= gates[d].conj().T
    flat = h.reshape(len(rows)*4, -1)
    near(flat @ matrix.reshape(-1, 4), 0)
    vals = np.linalg.eigvalsh(flat)
    near(vals[:4], 0)
    assert vals[4] > 1e-5
    for k, (t, tag, p, q) in enumerate(rows):
        if tag[t] == "0" and t == p == q:
            h[k, :, k, :] += UNIT-np.outer(PAIR, PAIR.conj())
    state = matrix @ PAIR / sqrt(len(rows))
    flat = h.reshape(len(rows)*4, -1)
    near(flat @ state.ravel(), 0)
    assert np.linalg.eigvalsh(flat)[1] > 1e-5
    # Resolution by total active count. Keep spin and particle coherence
    # within each block. Direct trace and edge counting must agree.
    depth = np.array([len(tag)-tag.count("0") for _, tag, _, _ in rows])
    keep = np.equal.outer(depth, depth)
    energy = np.einsum('aibj,ai,bj,ab->', h, state.conj(), state, keep)
    n = len(rows[0][1])
    near(energy, 2*(1+(n-1)*(n-2))/(1+comb(n, 2)))
    assert energy.real >= 1
    for k in np.unique(depth):
        ids = np.repeat(depth == k, 4)
        assert np.linalg.eigvalsh(flat[np.ix_(ids, ids)])[0] > 1-1e-9
    return energy.real


def fringe_test(rows, edges, theta):
    n = len(rows[0][1])
    z = np.exp(1j*theta)
    gate = np.diag([1, z])
    m = propagate(rows, edges, gate, gate)
    lag = np.array([a-b for a, b in map(heights, rows)])
    denom = 1+comb(n, 2)
    for v, strength in ((PAIR, 1), (PLUS, .5)):
        psi = m @ v / sqrt(len(rows))
        spin = np.einsum('ki,kj->kij', psi, psi.conj())
        for d in range(-n+1, n):
            p = ((n-abs(d))//2 + int(d == 0))/denom
            rho = spin[lag == d].sum(axis=0)
            near(rho.trace(), p)
            near(2*rho[2, 1], strength*p*z**int(d))
            if strength == 1:
                w = PAIR * [1, 1, z**d, 1]
                near(rho, p*np.outer(w, w.conj()))
        # The actual fringe of the binned event.
        for i in range(n):
            for j in range(i+1, n+1):
                rho = spin[(lag >= i) & (lag < j)].sum(axis=0)
                p = rho.trace().real
                assert p+1e-12 >= (j-i)*(n-j)/n**2
                if p:
                    assert abs(2*rho[2, 1]/(p*strength)-z**((i+j-1)/2)) <= (
                        abs(theta)*(j-i-1)/2+1e-12)
        near(2*spin[:, 2, 1].sum(), strength*np.mean(z**lag))
    # Completely different absolute readings can give different complete
    # spin matrices for a product input, even at the same relative lag.
    if n >= 4 and abs(z-1) > .1:
        data = m[lag == 0] @ PLUS
        rho = data.T @ data.conj()/len(data)
        assert np.trace(rho @ rho).real < 1-1e-5
    return np.mean(z**lag).real


def check(n, rng):
    dim, rows, links = position_graph(n)
    counts = Counter(map(heights, rows))
    assert counts == Counter({(a, b): n*(1+int(a+b == 0))
                              for a in range(n-1) for b in range(n-1-a)})
    for row in rows:
        assert counters(row, n) == heights(row)
    cost = connections(rows, links, rng)
    for q in (2, 3, 5):
        u = np.diag([1, np.exp(2j*pi/q)])
        m = propagate(rows, links, u, u)
        for mat, row in zip(m, rows):
            a, b = counters(row, q)
            near(np.kron(np.linalg.matrix_power(u, -a),
                         np.linalg.matrix_power(u, -b)) @ mat, UNIT)
    for angle in (0, .7, pi/2):
        fringe_test(rows, links, angle)
    residual = fringe_test(rows, links, pi)
    print(f"n={n} position basis={dim} clean={len(rows)} pinned modes=1 "
          f"count dephasing={cost:.6f} unresolved parity={residual:.6f}")


def continuum():
    print("Fixed step and refined step, all readings retained")
    print("      n      fixed pi      pi/n      2 pi/n     n P(d=n/4)")
    for n in (8, 64, 512, 4096, 32768):
        d = np.arange(-n, n+1)
        p = ((n-np.abs(d))//2 + (d == 0))/(1+comb(n, 2))
        near(p.sum(), 1)
        fringe = []
        for angle in (pi, pi/n, 2*pi/n):
            z = np.exp(1j*angle)
            marginal = np.exp(1j*angle*d) @ p
            near(marginal.imag, 0)
            assert abs((z-1)*marginal) <= (2+2*n)/(1+comb(n, 2))
            if angle != pi:
                target = (sin(n*angle/2)/(n*angle/2))**2
                assert abs(marginal-target) < 3/n
            fringe.append(marginal.real)
        print(f"{n:7}     {fringe[0]:9.6f}   {fringe[1]:8.6f}   "
              f"{fringe[2]:8.6f}      {n*p[5*n//4]:.6f}")


def conflict():
    # Negative control. Put both noncommuting operations on one qubit.
    # Two paths across an elementary square now disagree on every vector.
    # This is a distinct energy form from the independent-hand model.
    x = np.array([[0, 1], [1, 0]])
    z = np.diag([1, -1])
    eye = np.eye(2)
    def cost(right):
        blocks = np.zeros((4, 2, 4, 2))
        for k, (a, b, gate) in enumerate(((0, 1, x), (0, 2, right),
                                          (1, 3, right), (2, 3, x))):
            blocks[k, :, b, :] = eye
            blocks[k, :, a, :] = -gate
        v = blocks.reshape(8, 8)
        return np.linalg.eigvalsh(v.T @ v)[0]
    near(cost(x), 0)
    gap = cost(z)
    near(gap, 2-sqrt(2))
    print(f"Shared-qubit X/Z square, minimum energy={gap:.9f}")


if __name__ == "__main__":
    rng = np.random.default_rng(213)
    for n in range(3, 7):
        check(n, rng)
    continuum()
    conflict()
