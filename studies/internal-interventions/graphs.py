"""Exhaustive finite cross-check of Heights.lean and Traces.lean.

Run with Python 3.10+ and no extra packages. Each count is summed over
labelled graphs, except for the two specified graph families. Schedules
include the empty word. Edges in the configuration graph are counted once.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
import json


def powerset(items):
    for size in range(len(items) + 1):
        yield from combinations(items, size)


def probe(order, a, b):
    """States idle, marked, seen are 0, 1, 2. Site a takes priority if a=b."""
    state = 0
    for v in order:
        if v == a:
            state = (1, 0, 2)[state]
        elif v == b:
            state = (0, 2, 1)[state]
    return state


def schedules(vertices):
    """Compute all possible probes once per word, before selecting a graph."""
    for sites in powerset(vertices):
        for word in permutations(sites):
            active = tuple(v for v in vertices if probe(word, v, v) == 1)
            assert active == sites
            detected = {(a, b) for a, b in permutations(vertices, 2)
                        if probe(word, a, b) == 2}
            assert detected == set(combinations(word, 2))
            yield word, active, detected


def acyclic(sites, arrows):
    """Repeatedly peel sources, independent of heights or schedules."""
    left = set(sites)
    while left:
        sources = left - {b for a, b in arrows if a in left}
        if not sources:
            return False
        left -= sources
    return True


def local_rule(h, near):
    for i, value in enumerate(h):
        if not value:
            continue
        witness = value == 1
        for j in near[i]:
            if h[j] == value:
                return False
            if h[j] + 1 == value:
                witness = True
        if not witness:
            return False
    return True


def insert(h, near, i):
    assert h[i] == 0
    value = 1 + max((h[j] for j in near[i]), default=0)
    return h[:i] + (value,) + h[i+1:]


def audit_graph(vertices, edges, words, totals):
    n = len(vertices)
    near = [[] for _ in vertices]
    for a, b in edges:
        near[a].append(b)
        near[b].append(a)

    # Independent route 1. Exhaust the whole height cube and apply local rules.
    legal = {h for h in product(range(n + 1), repeat=n) if local_rule(h, near)}
    totals['height_candidates'] += (n + 1)**n
    totals['legal_configurations'] += len(legal)

    # Independent route 2. Orient every edge of every induced subgraph.
    oriented = set()
    for sites in powerset(vertices):
        sub = [(a, b) for a, b in edges if a in sites and b in sites]
        for arrows in product(*[(e, e[::-1]) for e in sub]):
            totals['orientation_candidates'] += 1
            if acyclic(sites, arrows):
                oriented.add((sites, arrows))
            else:
                totals['cyclic_rejected'] += 1

    # Independent route 3. Execute words, and compare the selected probes.
    # Checking the map in both directions verifies exact equality of partitions
    # without a quadratic loop over pairs of schedules.
    by_state, by_signature = {}, {}
    for word, sites, detected in words:
        h = (0,) * n
        for i in word:
            h = insert(h, near, i)
        signature = (sites, tuple(e if e in detected else e[::-1] for e in edges
                                  if e in detected or e[::-1] in detected))
        assert by_state.setdefault(h, signature) == signature
        assert by_signature.setdefault(signature, h) == h
    assert legal == by_state.keys()
    assert oriented == by_signature.keys()
    totals['partial_schedules'] += len(words)
    totals['full_schedules'] += factorial(n)
    totals['graphs'] += 1

    # Directly decode the orientation and check every reversible local move.
    # Dropping a nonsink may leave a valid height assignment, but reinserting it
    # in that case cannot reproduce the old state. Test the round trip itself.
    adds = drops = completed = 0
    for h in legal:
        active = tuple(i for i in vertices if h[i])
        arrows = tuple((a, b) if h[a] < h[b] else (b, a)
                       for a, b in edges if h[a] and h[b])
        assert by_state[h] == (active, arrows)
        completed += active == vertices
        for i in vertices:
            if not h[i]:
                updated = insert(h, near, i)
                assert updated in legal and all(updated[i] > h[j] for j in near[i])
                adds += 1
            else:
                reduced = h[:i] + (0,) + h[i+1:]
                sink = all(h[i] > h[j] for j in near[i])
                assert sink == (reduced in legal and insert(reduced, near, i) == h)
                drops += sink
    assert adds == drops
    totals['reversible_edges'] += adds
    totals['full_configurations'] += completed
    return {'all_masks': len(legal), 'full_mask': completed}


def audit_size(n):
    vertices = tuple(range(n))
    possible = tuple(combinations(vertices, 2))
    path = tuple(zip(vertices, vertices[1:]))
    words = list(schedules(vertices))
    totals = Counter()
    totals['cyclic_rejected'] = 0
    for edges in powerset(possible):
        counts = audit_graph(vertices, edges, words, totals)
        if edges == path:
            # Append an absent or present vertex. If both final vertices are
            # present then the new path edge has two independent orientations.
            absent, present = 1, 0
            for _ in vertices:
                absent, present = absent + present, absent + 2*present
            path_counts = counts
            assert counts == {'all_masks': absent + present, 'full_mask': 2**(n-1)}
        if edges == possible:
            complete_counts = counts
            expected = sum(factorial(n) // factorial(n-k) for k in range(n+1))
            assert counts == {'all_masks': expected, 'full_mask': factorial(n)}
    assert totals['graphs'] == 2**len(possible)
    assert totals['orientation_candidates'] - totals['cyclic_rejected'] == totals['legal_configurations']
    return {'n': n, 'path': path_counts, 'complete': complete_counts, **totals}


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that exhaustive assertions are active.')
    rows = [audit_size(n) for n in range(1, 6)]
    totals = Counter()
    for row in rows:
        totals.update({k: v for k, v in row.items() if k != 'n' and isinstance(v, int)})
    print(json.dumps({'status': 'passed', 'totals': totals, 'by_size': rows}, indent=2))
