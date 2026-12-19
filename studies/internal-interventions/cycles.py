"""Exhaustive integer checks for a noisy network of OR relays.

Every loopless labelled directed graph on one through four vertices is tested.
Reciprocal arrows are allowed. Bits in a mask refer to labelled vertices.
Weights use the common denominator 6**n. No external packages are needed.
"""
from collections import Counter
from itertools import product
from math import factorial
import json


# Error epsilon = 1/6. A desired 1 is activated with probability 3/4,
# so its excess over the baseline, in sixths, is (3/4) * (6 - 2).
D, ERROR = 6, 1
GAIN, remainder = divmod(3 * (D - 2 * ERROR), 4)
assert remainder == 0 and 2 * GAIN == D


def weight(bits, target, output):
    """Numerator of the product of all local probabilities at one assignment."""
    w = 1
    for bit in bits:
        p = ERROR + (GAIN if target & bit else 0)
        w *= p if output & bit else D - p
    return w


def cyclic(bits, parents, sites):
    """Remove sources within the induced graph until empty or stuck."""
    while sites:
        sources = sum(bit for bit, incoming in zip(bits, parents)
                      if bit & sites and not incoming & sites)
        if not sources:
            return True
        sites ^= sources
    return False


def descendants(bits, parents, start):
    """Forward closure includes start. Self-response is counted separately."""
    reached = start
    while True:
        expanded = reached | sum(bit for bit, incoming in zip(bits, parents)
                                 if incoming & reached)
        if expanded == reached:
            return reached
        reached = expanded


def expansion_terms(bits, parents, masks):
    """Nonempty terms in the signed expansion in complementary bits 1-x."""
    for t in masks:
        if not t:
            continue
        p = 0
        for bit, incoming in zip(bits, parents):
            if bit & t:
                p |= incoming
        if t & ~p == 0:
            yield t, p & ~t


def expanded_excess(n, s, terms):
    """Every selected vertex must have a selected child for its sign to survive."""
    excess = 0
    for t, boundary in terms:
        if t & ~s:
            continue
        k = t.bit_count()
        b = (boundary & s).bit_count()
        c = (boundary & ~s).bit_count()
        excess += GAIN**k * (D - ERROR - GAIN)**b * (D - ERROR)**c * D**(n-k-b-c)
    return excess


def check_dag(bits, parents, signals, table, denominator, counts):
    for a in bits:
        # a ignores its parents in both experiments. Others are active relays.
        w0 = [table[signal & ~a][x] for x, signal in enumerate(signals)]
        w1 = [table[signal | a][x] for x, signal in enumerate(signals)]
        assert sum(w0) == sum(w1) == denominator
        reached = descendants(bits, parents, a)
        for b in bits:
            shift = sum(high - low for x, (low, high) in enumerate(zip(w0, w1))
                        if x & b)
            if b == a:
                assert shift * D == GAIN * denominator
                counts['self_checks'] += 1
            else:
                assert shift >= 0 and (shift > 0) == bool(reached & b), (parents, a, b)
                counts['distinct_pair_checks'] += 1
                counts['distinct_positive_shifts'] += int(shift > 0)


def audit_size(n):
    bits = tuple(1 << i for i in range(n))
    masks = range(1 << n)
    full = (1 << n) - 1
    denominator = D ** n
    table = [[weight(bits, t, x) for x in masks] for t in masks]
    assert all(sum(row) == denominator for row in table)
    choices = [[s for s in masks if not s & bit] for bit in bits]
    counts = Counter()
    for parents in product(*choices):
        counts['graphs'] += 1
        signals = [sum(bit for bit, incoming in zip(bits, parents) if incoming & x)
                   for x in masks]
        has_cycle = [cyclic(bits, parents, s) for s in masks]
        terms = tuple(expansion_terms(bits, parents, masks))
        for s in masks:
            # Vertices outside s make independent noisy ZERO outputs. They may
            # feed any number of sites in s and are summed just once each.
            z = sum(table[signal & s][x] for x, signal in enumerate(signals))
            excess = z - denominator
            assert excess == expanded_excess(n, s, terms), (parents, s, z)
            assert excess >= 0 and (excess > 0) == has_cycle[s], (parents, s, z)
            counts['relay_subsets'] += 1
            if not has_cycle[s]:
                continue
            counts['cyclic_subsets'] += 1
            if all(not has_cycle[s ^ bit] for bit in bits if s & bit):
                boundary = 0
                for bit, incoming in zip(bits, parents):
                    if s & bit:
                        boundary |= incoming & ~s
                k, b = s.bit_count(), boundary.bit_count()
                expected = GAIN**k * (D - ERROR)**b * D**(n-k-b)
                assert excess == expected, (parents, s, boundary, excess, expected)
                counts['minimal_cyclic_subsets'] += 1
                counts['minimal_with_boundary'] += int(b > 0)
            if s == full:
                counts['cyclic_graphs'] += 1
                # A deterministic decomposition gives a stronger lower bound
                # by retaining every no-ONE branch with cyclic OR support.
                sizes = [t.bit_count() for t in masks if has_cycle[t]]
                bound = sum(GAIN**k * (D - ERROR - GAIN)**(n-k) for k in sizes)
                girth = min(sizes)
                one_cycle = GAIN**girth * (D - ERROR)**(n-girth)
                assert excess >= bound >= one_cycle >= GAIN**n, (parents, excess)
                assert (excess == GAIN**n) == (girth == n)
                if (all(incoming.bit_count() == 1 for incoming in parents)
                        and all(descendants(bits, parents, a) == full for a in bits)):
                    assert excess == GAIN**n
                    counts['spanning_simple_cycles'] += 1
        if not has_cycle[full]:
            counts['dags'] += 1
            check_dag(bits, parents, signals, table, denominator, counts)
    assert counts['graphs'] == 2 ** (n * (n - 1))
    assert counts['relay_subsets'] == counts['graphs'] * (1 << n)
    assert counts['dags'] + counts['cyclic_graphs'] == counts['graphs']
    assert counts['spanning_simple_cycles'] == (factorial(n - 1) if n > 1 else 0)
    assert counts['distinct_pair_checks'] == counts['dags'] * n * (n - 1)
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so that exhaustive assertions are active.')
    rows = [audit_size(n) for n in range(1, 5)]
    totals = Counter()
    for row in rows:
        totals.update(row)
    print(json.dumps({
        'status': 'passed',
        'parameters': {'activation': '3/4', 'error': '1/6', 'gain': '1/2'},
        'totals': totals,
        'by_size': [{'n': n, **{key: row[key] for key in totals}}
                    for n, row in enumerate(rows, 1)]
    }, indent=2))
