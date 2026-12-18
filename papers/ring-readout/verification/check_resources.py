"""Finite checks of the ring resource arguments. Python 3.10+, standard library.

These check the combinatorics and detector-state calculations. They do not
derive the equality conditions, optimize over receivers, or prove the theorem.
"""
from functools import lru_cache
from itertools import combinations, product
from math import log2, sqrt


def partitions(n, prefix=(0,)):
    """Block labels in order of first appearance, one tuple per partition."""
    if len(prefix) == n:
        yield prefix
        return
    for label in range(max(prefix) + 2):
        yield from partitions(n, prefix + (label,))


def cycle(n):
    return [(i, (i + 1) % n) for i in range(n)]


def owner_sets(n):
    """Enumerate the two possible recipients of each compressed signal."""
    owners = list(product(*cycle(n)))
    # A hub keeps all incident signals. Route each other signal once.
    for hub in range(n):
        costs = [sum(i != hub for i in row) for row in owners]
        assert min(costs) == n - 2
        # No repeated auxiliary link is needed in this construction.
        assert any(cost == n - 2 and len(set(row) - {hub}) == n - 2
                   for row, cost in zip(owners, costs))
    used = {frozenset(row) for row in owners}
    # A block with these members can keep every signal locally.
    return {block for block in all_subsets(n) if any(o <= block for o in used)}


def all_subsets(n):
    for size in range(n + 1):
        for subset in combinations(range(n), size):
            yield frozenset(subset)


def obstruction(labels):
    """Return a proper two- or three-edge witness, or the empty tuple."""
    for size in (2, 3):
        if size < len(labels):
            for f in combinations(range(len(labels)), size):
                if not set.intersection(*(labels[i] for i in f)):
                    return f
    return ()


def parity_balance(pi, f, frozen):
    """Count actual physical block inputs on the two sides of the product.

    At site i the two occupations are 1-z[i-1] and z[i]. Distinct local
    inputs are distinct formal factors, even when their total charges agree.
    """
    balance = {}
    for flips in product((0, 1), repeat=len(f)):
        z = [frozen] * len(pi)
        for edge, flip in zip(f, flips):
            z[edge] ^= flip
        local = [[] for _ in range(max(pi) + 1)]
        for i, block in enumerate(pi):
            local[block].append((1 - z[i - 1], z[i]))
        for block, inputs in enumerate(local):
            key = (block, tuple(inputs))
            balance[key] = balance.get(key, 0) + (-1) ** sum(flips)
    return not any(balance.values())


def most_unmatched(labels):
    """Explore every greedy removal order, merging identical residual states."""
    pairs = [(1 << a) | (1 << b) for a, b in combinations(range(len(labels)), 2)
             if labels[a].isdisjoint(labels[b])]

    @lru_cache(maxsize=None)
    def visit(mask):
        options = [visit(mask ^ p) for p in pairs if mask & p == p]
        return max(options) if options else mask.bit_count()

    result = visit((1 << len(labels)) - 1)
    visit.cache_clear()
    return result


def check_pair_bound(labels, r):
    """Test the two counting claims and the resulting loss in Section 6.

    In units of b/2, try deficits 0, 1 or 2. The zero edges must have
    pairwise intersecting labels. Any edge disjoint from one of them
    must cost 2. Every other nonzero edge can cost 1 simultaneously.
    """
    n = len(labels)
    k = n - 2*r - 2
    disjoint = [sum(1 << j for j, other in enumerate(labels)
                    if label.isdisjoint(other)) for label in labels]
    assert all(mask.bit_count() >= k - 1 for mask in disjoint)

    def visit(start, zeros, forced):
        assert zeros <= 2*r + 2
        assert n - zeros + forced.bit_count() >= min(n, 2*max(k, 0))
        for i in range(start, n):
            if not (forced & (1 << i)):
                visit(i+1, zeros+1, forced | disjoint[i])

    visit(0, 0, 0)


def check_partitions():
    # Negative controls. A proper forest cannot witness the ungrouped
    # triangle. If one block sees both variable bits, parity need not balance.
    assert not obstruction([{0, 1}, {1, 2}, {2, 0}])
    assert not parity_balance((0, 1, 0, 2), (0, 2), 0)
    # The +2 in the unmatched bound matters, even when there are no links.
    assert most_unmatched([set(edge) for edge in cycle(6)]) == 2

    for n, bell_number in enumerate((15, 52, 203, 877, 4140, 21147), 4):
        covers = owner_sets(n)
        smallest = n
        counts = {0: 0, 2: 0, 3: 0}
        for pi in partitions(n):
            labels = [{pi[a], pi[b]} for a, b in cycle(n)]
            groups = [frozenset(i for i in range(n) if pi[i] == j)
                      for j in range(max(pi) + 1)]
            # Strongest combinatorial check uses the minimum number of
            # auxiliary links giving these connected components.
            r = sum(len(group) - 1 for group in groups)
            assert most_unmatched(labels) <= 2 * r + 2, pi
            check_pair_bound(labels, r)
            f = obstruction(labels)
            counts[len(f)] += 1
            # Compare the obstruction with the independent recipient search.
            assert (not f) == any(group in covers for group in groups), pi
            if f:
                for frozen in (0, 1):
                    assert parity_balance(pi, f, frozen), (pi, f, frozen)
            else:
                smallest = min(smallest, max(map(len, groups)))
                assert r >= (n + 1) // 2 - 1
        assert sum(counts.values()) == bell_number
        assert smallest == (n + 1) // 2
        print(f"N={n} partitions={bell_number} cover={counts[0]} "
              f"witness size 2/3={counts[2]}/{counts[3]} "
              f"minimum largest block={smallest} hub links={n-2}")
    print("Pair incidence, intersecting families and half-unit deficits verified (N=4..9)")


def entropy(p):
    return 0.0 if p <= 0 or p >= 1 else -p * log2(p) - (1-p) * log2(1-p)


def detector(row):
    """Act on two local Bell states. Return p, p times concurrence, p times entropy."""
    a, b, c, d = (x / 2 for x in row)
    # Reduced density matrix of the first retained qubit, before normalization.
    x = abs(a)**2 + abs(b)**2
    y = abs(c)**2 + abs(d)**2
    h = a * c.conjugate() + b * d.conjugate()
    p = x + y
    if p == 0:
        return 0.0, 0.0, 0.0
    small = (1 - sqrt((x-y)**2 + 4 * abs(h)**2) / p) / 2
    assert -1e-12 <= small <= 0.5
    pc = 2 * p * sqrt(max(0.0, small * (1-small)))
    assert abs(pc - 2 * abs(a*d - b*c)) < 1e-12
    return p, pc, p * entropy(small)


def detector_rows(n, e, f, separate):
    """Two completions of the optimal Fourier measurement on the word space.

    The antisymmetric constant direction is either a separate outcome or an
    unused Fourier character (all charge coordinates 3). Neither changes
    the readout on the signal ensemble. Keep the physical phases intact.
    """
    scale = 2.0 ** (1 - n)
    for turns in product(range(4), repeat=n-1):
        t = (0,) + turns
        center = scale * 1j**(sum(t) % 4)
        unused = 0 if separate else scale * 1j**((3 * sum(t)) % 4)
        w0 = (center + unused) / sqrt(2)
        # The two logical bits vary on edges e and f only. The omitted
        # edges are frozen to zero. Each flip changes two station charges.
        u, v = (1j**(t[j] - t[(j+1) % n]) for j in (e, f))
        yield (w0, center*v, center*u, center*u*v)
    if separate:
        yield (1/sqrt(2), 0, 0, 0)


def check_detector():
    threshold = (1 - 1/sqrt(2)) / 2
    lower = entropy((1 - sqrt(1 - threshold**2)) / 2)
    assert abs(lower / 4 - 0.0120942080388084) < 1e-13

    # Computational-basis readout is complete but lacks saturation.
    # Its test outputs have zero entanglement, below the proposed bound.
    for i in range(4):
        assert detector(tuple(int(i == j) for j in range(4))) == (0.25, 0, 0)

    tests = 0
    for n in range(4, 10):
        edges = cycle(n)
        cuts = list(map(set, edges))  # keep all n terms, including N=4
        for a, b in combinations(range(n), 2):
            copies = sum((a in cut) != (b in cut) for cut in cuts)
            assert copies == (2 if {a, b} in cuts else 4)
        if n > 6:
            continue
        for e, cut in enumerate(cuts):
            for f, edge in enumerate(edges):
                if not cut.isdisjoint(edge):
                    continue
                for separate in (False, True):
                    rows = list(detector_rows(n, e, f, separate))
                    for i, j in product(range(4), repeat=2):
                        gram = sum(row[i].conjugate() * row[j] for row in rows)
                        assert abs(gram - int(i == j)) < 1e-12
                    p, c, h = map(sum, zip(*(detector(row) for row in rows)))
                    assert abs(p-1) < 1e-12
                    assert c >= threshold - 1e-12 and h >= lower - 1e-12
                    if separate:
                        assert abs(c - threshold) < 1e-12
                    tests += 1
    assert tests == 64
    print(f"Detector tests={tests} (N=4..6), cut multiplicities N=4..9")
    print(f"Concurrence floor={threshold:.10f}, entropy per cut={lower:.10f} bits")
    print(f"Total entropy lower bound coefficient={lower/4:.10f} bits per station")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are disabled. Run without -O.")
    check_partitions()
    check_detector()
