"""Independent tests of a local clock Hamiltonian.

Full product bases contain stale receipts, double receipts, missing receipts
and causal loops. Only the single-site flip rule builds the Hamiltonian.
A second construction uses every list of distinct sites. Nothing from the
second construction is used to decide which states are allowed in the first.
"""
from collections import Counter, deque
from itertools import permutations, product
from math import sqrt

OFF = None


def ring(n):
    # First slot faces the preceding vertex, second the following one.
    return tuple(((i-1) % n, (i+1) % n) for i in range(n))


def complete(n):
    return tuple(tuple(j for j in range(n) if j != i) for i in range(n))


def words(graph, bits):
    """Basis ordered by the given list of neighbours at each site."""
    def alphabet(adj):
        return [OFF] + list(product(product([OFF, *bits], repeat=len(adj)), bits))
    return list(product(*(alphabet(adj) for adj in graph)))


def emit(table, i, inputs):
    # A zero and a missing receipt choose the same Boolean input here.
    # Both values remain distinct in the local memory.
    entry = sum(1 << k for k, bit in enumerate(inputs) if bit == 1)
    return (table[i] >> entry) & 1


def upward(graph, x, table):
    for i, adj in enumerate(graph):
        if x[i] is not OFF:
            continue
        if any(x[j] is not OFF and x[j][0][graph[j].index(i)] is not OFF for j in adj):
            continue
        inputs = tuple(OFF if x[j] is OFF else x[j][1] for j in adj)
        record = (inputs, emit(table, i, inputs))
        yield i, (*x[:i], record, *x[i+1:])


def matrix(graph, basis, table):
    from scipy.sparse import csr_matrix
    index = {x: k for k, x in enumerate(basis)}
    edges = [(k, index[y], i) for k, x in enumerate(basis)
             for i, y in upward(graph, x, table)]
    row, col, _ = zip(*edges)
    up = csr_matrix(([1.] * len(row), (row, col)), shape=(len(basis),)*2)
    assert up.nnz == len(row) and up.max() == 1
    return (up + up.T).tocsr(), edges


def ordered(graph, table):
    """Forward generation by lists, independent of the microscopic flip rule."""
    n = len(graph)
    possibilities = {}
    for count in range(n+1):
        for order in permutations(range(n), count):
            w = [OFF] * n
            for i in order:
                view = tuple(w[j][1] if j in order[:order.index(i)] else OFF
                             for j in graph[i])
                w[i] = view, emit(table, i, view)
            key = tuple(OFF if r is OFF else tuple(k is not OFF for k in r[0]) for r in w)
            assert possibilities.setdefault(key, tuple(w)) == tuple(w)
    return possibilities


def classical(graph, x, table):
    """Check the local equalities and find the vertices on receipt cycles."""
    active = {i for i, r in enumerate(x) if r is not OFF}
    reach = [{j for j, slot in zip(graph[i], r[0]) if slot is not OFF}
             if r is not OFF else set() for i, r in enumerate(x)]
    good = all(x[i][1] == emit(table, i, x[i][0]) and
               all(slot is OFF or (j in active and slot == x[j][1])
                   for j, slot in zip(graph[i], x[i][0]))
               for i in active)
    good &= all((i in reach[j]) != (j in reach[i]) for i in active
                for j in graph[i] if j in active)
    for k in range(len(graph)):
        for row in reach:
            if k in row:
                row.update(reach[k])
    return good, {i for i in active if i in reach[i]}


def top(a, two=False):
    import numpy as np
    from scipy.sparse.linalg import eigsh
    if a.shape[0] <= 32:
        values, v = np.linalg.eigh(a.toarray())
    else:
        size = a.shape[0]
        # Non-symmetric starting vector so the next mode is visible, too.
        seed = np.random.default_rng(1697).normal(size=size)
        values, v = eigsh(a, k=2 if two else 1, which="LA", v0=seed, tol=1e-12)
    if not two:
        return values[-1]
    u = abs(v[:, -1])
    assert min(u) > 0 and abs(u @ u - 1) < 2e-11
    assert np.linalg.norm(a @ u - values[-1] * u) < 3e-10
    return values[-1], values[-2], u


def check(graph, bits, table):
    """Test the bound for *every* connected component of the raw matrix."""
    import numpy as np
    from scipy.sparse.csgraph import connected_components
    basis = words(graph, bits)
    a, edges = matrix(graph, basis, table)
    count, labels = connected_components(a, directed=False)
    groups = [[] for _ in range(count)]
    for k, label in enumerate(labels):
        groups[label].append(k)
    root = groups[labels[0]]
    assert basis[0] == (OFF,) * len(graph)
    assert {basis[k] for k in root} == set(ordered(graph, table).values())
    permitted = [classical(graph, x, table) for x in basis]
    assert set(root) == {k for k, (ok, loop) in enumerate(permitted) if ok and not loop}
    rho, second, u = top(a[root][:, root], two=True)
    w = np.zeros(len(basis))
    w[root] = u
    assert np.linalg.norm(a @ w - rho * w) < 1e-10
    gain = [(sqrt(len(adj)**2 + 4) - len(adj))/2 for adj in graph]
    competing = []
    indegree = Counter(k for _, k, _ in edges)
    for group in groups:
        bottom, = [k for k in group if indegree[k] == 0]
        anchors = {i for i, r in enumerate(basis[bottom]) if r is not OFF}
        assert all(permitted[k][1] <= anchors for k in group)
        if bottom == 0:
            continue
        assert anchors
        radius = 0 if len(group) == 1 else top(a[group][:, group])
        assert rho - radius >= sum(gain[i] for i in anchors) - 1e-9
        competing.append(radius)
    # Removing each site's off-diagonal terms erases its clock coherence.
    site = np.bincount([i for _, _, i in edges],
                       weights=[2*w[x]*w[y] for x, y, _ in edges])
    assert np.all(site > np.array(gain)-1e-9) and abs(site.sum()-rho) < 1e-9
    assert max(competing) < rho-1e-9
    gap = rho - max(second, max(competing))
    terminals = sum(w[k]**2 for k in root if OFF not in basis[k])
    print(f"n={len(graph)} alphabet={len(bits)} raw={len(basis)} blocks={count} "
          f"clean={len(root)} consistent_cyclic={sum(ok and bool(c) for ok, c in permitted)}")
    print(f"  E0={-rho:.9f} nearest_other_block={rho-max(competing):.9f} "
          f"full_gap={gap:.9f} all_on={terminals:.9f}")
    return {basis[k]: w[k]**2 for k in root}, rho


def code(x):
    return "".join("0" if r is OFF else str(1 + (r[0][0] is not OFF) +
                                              2*(r[0][1] is not OFF)) for r in x)


def reader_data():
    """The offline lab uses only Python's standard library at build time.

    A shifted power iteration on the blank component supplies the table.
    Below we compare every weight with full-basis sparse diagonalization.
    """
    n = 6
    graph, start, table = ring(n), (OFF,)*n, (0,)*n
    queue, adj = deque([start]), {start: []}
    while queue:
        x = queue.popleft()
        for _, y in upward(graph, x, table):
            if y not in adj:
                adj[y] = []
                queue.append(y)
            adj[x].append(y)
            adj[y].append(x)
    index = {x: k for k, x in enumerate(adj)}
    rows = [[index[y] for y in row] for row in adj.values()]
    u = [1/sqrt(len(rows))]*len(rows)
    for _ in range(3000):
        v = [n*u[i] + sum(u[j] for j in row) for i, row in enumerate(rows)]
        scale = sqrt(sum(x*x for x in v))
        v = [x/scale for x in v]
        if max(abs(a-b) for a, b in zip(u, v)) < 2e-16:
            break
        u = v
    else:
        raise ArithmeticError("Clock ground vector did not converge")
    weights = {code(x): float(f"{u[k]**2:.11g}") for x, k in index.items()}
    assert len(weights) == len(adj) == 320
    return {"weights": dict(sorted(weights.items())), "radius": round(scale-n, 10)}


def reachable(tag, i):
    """Reachable outcomes under a flip at i followed by Boolean OR relays."""
    found = set() if tag[i] == "0" else {i}
    for _ in tag:
        for j, digit in enumerate(tag):
            if digit == "0":
                continue
            for k, prev in enumerate(ring(len(tag))[j]):
                if (int(digit)-1) & (1 << k) and prev in found:
                    found.add(j)
    return found


def test_reader(p, rho):
    data = reader_data()
    weights = data["weights"]
    assert abs(data["radius"] - rho) < 1e-9
    assert all(abs(weights[code(x)]-prob) < 2e-12 for x, prob in p.items())
    assert abs(sum(weights.values())-1) < 2e-11
    assert "222222" not in weights and "333333" not in weights
    assert sum("0" not in key for key in weights) == 62
    # Test the intervention interpretation against the emitted payloads.
    for i in range(6):
        table = tuple(15 if j == i else 14 for j in range(6))
        readings = ordered(ring(6), table)
        assert len(readings) == len(weights)
        for x in readings.values():
            changed = {j for j, r in enumerate(x) if r and r[1]}
            assert changed == reachable(code(x), i)
    print("  P(output 1), source 0 with OR relays, no conditioning")
    print(" ", " ".join(f"{sum(v for k,v in weights.items() if i in reachable(k,0)):.9f}"
                        for i in range(6)))
    # The single-site gain applies to all erased subsets, with fresh
    # reoptimization on the reduced free block for every mask.
    basis = list(p)
    _, edges = matrix(ring(6), basis, (0,)*6)
    from scipy.sparse import csr_matrix
    costs = []
    for mask in range(1, 64):
        allowed = [(x, y) for x, y, i in edges if not mask & (1 << i)]
        if allowed:
            v = list(zip(*allowed))
            a = csr_matrix(([1.]*len(allowed), tuple(v)), shape=(len(p),)*2)
            surviving = top(a+a.T)
        else:
            surviving = 0
        costs.append((rho-surviving) / mask.bit_count())
    assert min(costs) > sqrt(2)-1-1e-9
    print(f"  63 dephasing masks, least cost per site {min(costs):.9f}")


def controllers():
    """All 16 choices per lab include constant, copy, NOT and XOR."""
    g = ring(3)
    reference = ordered(g, (0,)*3)
    links = {key: {i: code(y) for i, y in upward(g, x, (0,)*3)}
             for key, x in reference.items()}
    tests = 0
    for p in product(range(16), repeat=3):
        recorded = ordered(g, p)
        assert recorded.keys() == reference.keys()
        assert all({i: code(y) for i, y in upward(g, x, p)} == links[k]
                   for k, x in recorded.items())
        tests += 1
    print(f"{tests} simultaneous Boolean response tables, same 16 labelled vertices and flips")


if __name__ == "__main__":
    check(ring(3), (0, 1), (12, 5, 8))
    check(complete(4), (0,), (0,)*4)
    test_reader(*check(ring(6), (0,), (0,)*6))
    controllers()
