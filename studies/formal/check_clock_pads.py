"""Test the four-cell constraint on the old six-bit registers.

The enumeration starts with independent physical bits. Separate window
counts concern the version where pad freedom is retained.
"""
from collections import Counter, defaultdict
from itertools import combinations, product

import numpy as np

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def mark(cell):
    f, q, _, l, r, m = cell
    return m == (l ^ r ^ (f & q))


def rung(a, b):
    return a == b if a[0] == b[0] else a[3:5] == b[3:5]


def edge(previous, here, seam):
    p, q = previous
    a, b = here
    if p[3] != a[3]:
        return False
    old, new = p[0] != q[0], a[0] != b[0]
    if old and new:
        return False
    for x, y in ((p, a), (q, b)):
        fail = x[0] ^ y[0] ^ seam
        if not seam and y[0] == a[3] and x[0] != a[3]:
            return False
        if x[4] != y[4] or (x[2] ^ y[2]) != (y[1] ^ (fail & y[4])):
            return False
    return not (p[0] ^ a[0] ^ seam) or old != new


cells = [x for x in product((0, 1), repeat=6) if mark(x)]
rungs = [(a, b) for a in cells for b in cells if rung(a, b)]
print(f"Possible single cells {len(cells)}, paired columns {len(rungs)}")
ordinary, marked = [np.array([[int(edge(p, t, seam)) for t in rungs]
                              for p in rungs], dtype=np.int64) for seam in (0, 1)]
ways = marked
for n in range(2, 25):
    ways = ways @ ordinary
    assert int(np.trace(ways)) == 4*n * 2**n * 2
print("Transfer counts agree at 2..24 cells")

# Generate every closed six-column layout with no prescribed switch,
# common lamp string or starting flag. Index zero is the marked seam.
tails = [np.flatnonzero(row) for row in ordinary]


def layouts(path):
    if len(path) == 6:
        if marked[path[-1], path[0]]:
            yield [rungs[i] for i in path]
        return
    for j in tails[path[-1]]:
        yield from layouts(path + (j,))


def report(bank):
    return tuple((f, l, r, m) for f, _, _, l, r, m in bank)


def flags(bank):
    return "".join(str(x[0]) for x in bank)


def pair_stats():
    patterns = Counter()
    singles = defaultdict(set)
    joint = defaultdict(set)
    boards = []
    for start in range(len(rungs)):
        for path in layouts((start,)):
            a, b = zip(*path)
            lamps = tuple(x[1] for x in a)
            assert lamps == tuple(x[1] for x in b)
            assert all(x[4] == sum(lamps) % 2 for x in a+b)
            s, t = flags(a), flags(b)
            patterns[s, t, lamps, a[0][2]] += 1
            for bank in a, b:
                singles[report(bank)].add(lamps)
            joint[report(a), report(b)].add(lamps)
            boards.append((a, b))
    assert len(patterns) == len(boards) == 3072
    assert len({key[:2] for key in patterns}) == 24
    assert len({key[2] for key in patterns}) == 64
    answers = defaultdict(set)
    for a, b in boards:
        x, y = singles[report(a)], singles[report(b)]
        both = joint[report(a), report(b)]
        for i in range(1, 5):
            gain = x <= y and len({v[i] for v in x}) == 1 and len({v[i] for v in y}) == 2
            assert gain == (a[i][0] == 1 and b[i][0] == 0)
        answers[flags(a), flags(b)].add((len(both), len({v[2] for v in both})))
    assert len(joint) == 752
    print(f"Six cells: {len(boards)} physical layouts, {len(joint)} joint reports")
    compare(boards)
    for s, t, expected in (("110000", "100000", (8, 2)), ("111000", "110000", (4, 1)),
                           ("111100", "111000", (2, 1))):
        assert answers[s, t] == {expected}
        print(f"{s}/{t}: {expected[0]} compatible lamp strings, {expected[1]} answers at 3")


def compare(boards):
    # Keep the physical values of all other cells fixed. Do not
    # supply the relative alignment, adjacency or allowed flips.
    neighbours = defaultdict(set)
    for i, j in product(range(6), repeat=2):
        if i == j:
            continue
        buckets = defaultdict(list)
        for a, b in boards:
            buckets[a[:i]+a[i+1:], b[:j]+b[j+1:]].append((a, b))
        for group in buckets.values():
            for (a, b), (c, d) in combinations(group, 2):
                assert a[i] != c[i] and b[j] != d[j]
                assert (i-j) % 6 in (1, 5)
                assert a[i][1] == c[i][1] and b[j][1] == d[j][1]
                neighbours[a, b].add((c, d))
                neighbours[c, d].add((a, b))
    degrees = Counter(len(neighbours[board]) for board in boards)
    assert degrees == {1: 1024, 2: 2048}
    count = 0
    for a, b in boards:
        if (flags(a), flags(b)) == ("111000", "110000"):
            assert {(flags(c), flags(d)) for c, d in neighbours[a, b]} == {
                ("110000", "100000"), ("111100", "111000")}
            count += 1
    assert count == 128
    print(f"One neighbour: {degrees[1]}, two: {degrees[2]}, witness layouts: {count}")


def windows(n):
    # Independent of pad recoding. A local test that preserves all
    # legal pairs must allow every window in the corresponding catalog.
    all_masks = list(product((0, 1), repeat=n))
    legal = [a for a in all_masks if sum((a[i] == a[i-1]) == (i == 0) for i in range(n)) == 1]
    pairs = {(a, b) for a, b in product(legal, repeat=2) if sum(x != y for x, y in zip(a, b)) == 1}
    assert len(pairs) == 4*n
    counts = []
    for w in (n//3, n//3 + 1):
        parts = {a: [(a+a)[i:i+w] for i in range(n)] for a in all_masks}
        catalog = [{(parts[a][i], parts[b][i]) for a, b in pairs} for i in range(n)]
        admit = {(a, b) for a, b in product(all_masks, repeat=2)
                 if all((parts[a][i], parts[b][i]) in c for i, c in enumerate(catalog))}
        if w == n//3:
            assert admit > pairs
        else:
            assert admit == pairs
        counts.append(len(admit))
    print(f"{n} cells, widths {n//3} and {n//3+1}: {counts[0]} and {counts[1]} flag pairs")


pair_stats()
for length in range(6, 10):
    windows(length)
