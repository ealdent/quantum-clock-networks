"""Independent finite checks for the rooted-route and cycle claims.

Uses only the Python standard library.  All routes start at 0, include the
empty route and can stop at any vertex.  Enumerating all labelled graphs with
this root covers every rooted graph up to relabelling.  The tests concern
combinatorics and uniform route weights, not a Hamiltonian realization.
"""
from collections import deque
from fractions import Fraction
from itertools import combinations, permutations
from math import factorial


def build_graph(n, edges):
    adjacency = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adjacency[u].append((v, i))
        adjacency[v].append((u, i))
    return adjacency


def root_distances(adj):
    d = [-1] * len(adj)
    d[0] = 0
    queue = deque([0])
    while queue:
        u = queue.popleft()
        for v, _ in adj[u]:
            if d[v] < 0:
                d[v] = d[u] + 1
                queue.append(v)
    return d


def has_long_cycle(adj):
    """Look for a simple cycle anywhere, independently of rooted routes."""
    def extend(start, u, used, length):
        for v, _ in adj[u]:
            if v == start and length >= 4:
                return True
            # Start at the least vertex in the proposed cycle.
            if v > start and not (used & (1 << v)):
                if extend(start, v, used | (1 << v), length + 1):
                    return True
        return False

    return any(extend(s, s, 1 << s, 1) for s in range(len(adj) - 3))


def routes(adj):
    """Yield the ordered edge and vertex-entry lists. The root is omitted."""
    def grow(u, used, edges, vertices):
        yield edges, vertices
        for v, i in adj[u]:
            if not (used & (1 << v)):
                yield from grow(v, used | (1 << v), edges + (i,), vertices + (v,))
    yield from grow(0, 1, (), ())


def acyclic(pred):
    """Delete sources from an explicit predecessor relation."""
    remaining = (1 << len(pred)) - 1
    while remaining:
        for v, incoming in enumerate(pred):
            if remaining & (1 << v) and not incoming & remaining:
                remaining ^= 1 << v
                break
        else:
            return False
    return True


def precedence(paths, count, distinguish=False):
    """Construct May and Must, then separately recover Must from erased order."""
    may = [0] * count
    all_bits = (1 << count) - 1
    must = [all_bits] * count
    flags = []
    bits = [1 << i for i in range(count)]
    for path in paths:
        prefix = 0
        for e in path:
            assert not (prefix & bits[e])
            may[e] |= prefix
            must[e] &= prefix
            prefix |= bits[e]
        flags.append(prefix)
    if distinguish:
        # Root + occupied undirected edges determines a simple rooted walk.
        assert len(set(flags)) == len(paths)

    # Each bit of the next integer indexes a *route*. Equality of these
    # support tests and Must does not use the order inside any one route.
    supports = [0] * count
    for j, flag in enumerate(flags):
        route_bit = 1 << j
        while flag:
            low = flag & -flag
            supports[low.bit_length()-1] |= route_bit
            flag ^= low
    assert all(supports)
    for e, occur_e in enumerate(supports):
        recovered = sum(bits[f] for f, occur_f in enumerate(supports)
                        if f != e and not (occur_e & ~occur_f))
        assert recovered == must[e]
    return acyclic(may)


def check_graphs():
    print("All labelled connected graphs, fixed root 0 (including empty route)")
    print(" n   graphs    routes   edge DAG   vertex DAG")
    expected = [0, 1, 1, 4, 38, 728, 26704]
    totals = [0, 0, 0, 0]
    for n in range(1, 7):
        universe = list(combinations(range(n), 2))
        counts = [0, 0, 0, 0]
        for k in range(n - 1, len(universe) + 1):
            for edges in combinations(universe, k):
                adj = build_graph(n, edges)
                d = root_distances(adj)
                if -1 in d:
                    continue
                edge_lists, vertex_lists = zip(*routes(adj))
                edge_ok = precedence(edge_lists, len(edges), distinguish=True)
                # Subtract one from each vertex-entry ID to omit root 0.
                entries = [tuple(v - 1 for v in path) for path in vertex_lists]
                vertex_ok = precedence(entries, n - 1)
                assert edge_ok == (not has_long_cycle(adj)), edges
                assert vertex_ok == (len(edges) == n - 1), edges
                if edge_ok:
                    rank = [d[u] + d[v] - 1 for u, v in edges]
                    for path in edge_lists:
                        for a, b in zip(path, path[1:]):
                            assert rank[a] < rank[b], (edges, path, rank)
                counts[0] += 1
                counts[1] += len(edge_lists)
                counts[2] += edge_ok
                counts[3] += vertex_ok
        assert counts[0] == expected[n]
        assert counts[3] == (1 if n == 1 else n**(n-2))
        print(f"{n:2} {counts[0]:8} {counts[1]:9} {counts[2]:10} {counts[3]:12}")
        totals = [a + b for a, b in zip(totals, counts)]
    print(f"All {totals[0]} graphs and {totals[1]} routes passed.")
    print("Edge flags distinguish routes. Both edge and entry flags recover Must.")


def outside_before_inside(path, inside):
    exterior_seen = False
    for e in path:
        if not (inside & (1 << e)):
            exterior_seen = True
        elif exterior_seen:
            return True
    return False


def check_rings():
    print("Uniform rooted rings, all permutations of the edge events")
    print(" n   orders   min bad-route mass   min worst-prefix mass")
    for n in range(3, 9):
        edges = [(i, (i+1) % n) for i in range(n)]
        paths = [p for p, _ in routes(build_graph(n, edges))]
        total = len(paths)
        assert total == 2*n-1
        # Precompute all cuts without choosing an order or an orientation.
        violations = [
            sum(outside_before_inside(p, mask) for p in paths)
            for mask in range(1 << n)
        ]
        best_bad = best_prefix = total + 1
        tested = 0
        for order in permutations(range(n)):
            tested += 1
            positions = [0] * n
            inside = worst = 0
            for i, e in enumerate(order):
                positions[e] = i
                inside |= 1 << e
                worst = max(worst, violations[inside])
            # Independent direct test against the proposed linear order.
            bad = sum(tuple(sorted(p, key=positions.__getitem__)) != p for p in paths)
            assert worst <= bad
            best_bad = min(best_bad, bad)
            best_prefix = min(best_prefix, worst)
        assert tested == factorial(n)
        a, b = Fraction(best_bad, total), Fraction(best_prefix, total)
        assert a == b == Fraction(n-3, 2*n-1)
        print(f"{n:2} {tested:8} {str(a):>20} {str(b):>23}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions disabled. Run without -O.")
    check_graphs()
    check_rings()
