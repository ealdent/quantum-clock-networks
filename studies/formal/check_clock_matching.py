"""Independent checks using physical cells and Boolean relation tables.

Bit 0 prints on the left. No successor permutation is used to construct
the two-bank edges, the hidden labels, or the possible lamp readings.
"""
from collections import defaultdict
from itertools import product

import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import connected_components

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def rules(display):
    """All four 2x2 Boolean matrices, including empty and branching ones.
    Do the seven small rings force equality or swapping at every bond?
    """
    table = ((np.arange(65536)[:, None] >> np.arange(16)) & 1).astype(bool)
    table = table.reshape(-1, 2, 2, 2, 2)  # failure, source, left, right
    keep = np.ones(len(table), bool)
    patterns = [
        # Physical flags, then a source bit (b means display, c its complement).
        ("01", "1b"), ("001", "11b"), ("000", "c11"), ("010", "ccb"),
        ("01", "0c"), ("0001", "010c"), ("0010", "b1bc"),
    ]
    for flags, data in patterns:
        bits = [int({"b": display, "c": 1-display}.get(t, t)) for t in data]
        relation = np.eye(2, dtype=bool)
        for i, bit in enumerate(bits):
            failed = int(flags[i] != flags[i-1]) ^ int(i == 0)
            relation = relation @ table[:, failed, bit]
        allowed = relation[:, 0, 0] | relation[:, 1, 1]
        keep &= allowed == (sum(bits) % 2 == display)
    assert keep.sum() == 1
    solution, = table[keep]
    for d, q, x, y in product(range(2), repeat=4):
        assert solution[d, q, x, y] == (x ^ y == q ^ (d & display))
    return int(keep.sum())


def words(n):
    return list(product(range(2), repeat=n))


def fail(a):
    return tuple(x ^ a[i-1] ^ int(i == 0) for i, x in enumerate(a))


def configurations(n):
    """Enumerate actual admissible rows, with both visible pads free."""
    alphabet = words(n)
    for a in alphabet:
        d = fail(a)
        assert sum(d) % 2 == 1
        for q in alphabet:
            witnesses = []
            for r in alphabet:
                for b in (0, 1):  # All other displays violate neighbour equality.
                    if all(r[i-1] ^ r[i] == q[i] ^ (d[i] & b) for i in range(n)):
                        witnesses.append((r, b))
            assert len(witnesses) == 2
            for r, b in witnesses:
                assert b == sum(q) % 2
                g = tuple(t ^ (b & x) for t, x in zip(r, a))
                for l, u in product(alphabet, repeat=2):
                    cells = tuple((x, b, y, t, s, v, s ^ v ^ (x & y))
                                  for x, y, t, s, v in zip(a, q, r, l, u))
                    yield cells, (b, g)


def classes(rows, size, visible=None):
    """Join all rows agreeing outside a site or an adjacent pair.
    One star per equivalence class suffices for the component test.
    """
    n = len(rows[0][0])
    groups = {}
    src, dst = [], []
    for ix, (cells, _) in enumerate(rows):
        for start in range(n):
            outside = tuple(c for i, c in enumerate(cells) if (i-start) % n >= size)
            src.append(ix)
            dst.append(groups.setdefault((start, outside), ix))
        if visible:
            view = tuple(tuple(c[i] for i in visible) for c in cells)
            src.append(ix)
            dst.append(groups.setdefault(("visible", view), ix))
    graph = coo_matrix((np.ones(len(src)), (src, dst)), shape=(len(rows),)*2)
    count, labels = connected_components(graph, directed=False)
    by_name = defaultdict(set)
    for (_, (b, g)), label in zip(rows, labels):
        by_name[(b, g) if size == 1 and not visible else b].add(label)
    assert all(len(s) == 1 for s in by_name.values())
    return count


def pairs(n):
    """Admit pairs by local constraints, then construct the contact graph.
    Work at one fixed value of the invariant hidden data and pads.
    """
    legal = [a for a in words(n) if sum(fail(a)) == 1]
    rows, colors = [], []
    for x in legal:
        d = fail(x)
        for y in words(n):  # The second bank has no legality assumption.
            mismatch = [a ^ b for a, b in zip(x, y)]
            if any(d[i] and mismatch[i] == mismatch[i-1] for i in range(n)):
                continue
            if any(v and d[i] == d[(i+1) % n] for i, v in enumerate(mismatch)):
                continue
            assert y in legal and sum(mismatch) == 1
            rows.append((x, y))
            colors.append(d[mismatch.index(1)])
    assert len(rows) == 4*n
    edges = np.zeros((len(rows),)*2)
    for u, (x, y) in enumerate(rows):
        for i in range(n):
            for j in {(i-1) % n, (i+1) % n}:
                if x[i] == y[i] and x[j] == y[j]:
                    continue
                a, b = list(x), list(y)
                a[i] ^= 1
                b[j] ^= 1
                new = (tuple(a), tuple(b))
                if new in rows:
                    edges[u, rows.index(new)] = 1
    assert np.all(edges.sum(axis=1) == 2) and np.array_equal(edges.T, edges)
    count, labels = connected_components(edges, directed=False)
    assert count == 2 and all(sorted(labels).count(b) == 2*n for b in (0, 1))
    assert len(set(zip(colors, labels))) == 2
    for u, (x, y) in enumerate(rows):
        assert colors[rows.index((y, x))] != colors[u]
    if n == 6:
        lookup = {tuple("".join(map(str, a)) for a in row): i for i, row in enumerate(rows)}
        seen = ("111000", "110000")
        adjacent = {r for r, i in lookup.items() if edges[lookup[seen], i]}
        assert adjacent == {("110000", "100000"), ("111100", "111000")}

        def readings(row, q):
            return (sum(q) % 2, *(tuple(x if a == "1" else None for x, a in zip(q, w))
                                 for w in row))

        sizes = []
        for row in sorted(adjacent | {seen}):
            options = defaultdict(set)
            for q in words(n):
                options[readings(row, q)].add(q)
            size, = {len(group) for group in options.values()}
            sizes.append(size)
            assert all(len({q[2] for q in group}) == (2 if size == 8 else 1)
                       for group in options.values())
        assert sizes == [8, 4, 2]
        return sizes


if __name__ == "__main__":
    counts = [rules(b) for b in range(2)]
    print(f"7 small rings per display: tables surviving out of 65536 each = {counts}")
    for size in (2, 3, 4):
        rows = list(configurations(size))
        old = (0, 4, 5, 6)
        components = [classes(rows, 1), classes(rows, 2), classes(rows, 1, (*old, 1)),
                      classes(rows, 1, old)]
        assert components == [2**(size+1), 1 if size == 2 else 2, 2, 1]
        print(f"{size} cells: {len(rows)} wired words; classes for one, two, visible, old = {components}")
    for size in range(2, 9):
        result = pairs(size)
        if result:
            print(f"6 cells: compatible sources at 110000/100000, 111000/110000, 111100/111000 = {result}")
    print("2..8 cells: two components of 2n legal pairs, two neighbours per pair")
