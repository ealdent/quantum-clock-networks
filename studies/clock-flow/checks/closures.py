"""Exhaust binary subset families through four positions, using exact integer marginal tables."""
from itertools import permutations
import numpy as np


def families(n):
    full = (1 << n)-1
    for bits in range(1 << (full-1)):
        f = {0, full} | {a+1 for a in range(full-1) if bits >> a & 1}
        if all((a & b) in f for a in f for b in f):
            yield frozenset(f)


def rules_of(f, n):
    full = (1 << n)-1
    for a in range(1, full):
        cl = full
        for b in f:
            if a & b == a:
                cl &= b
        for j in range(n):
            if (cl & ~a) >> j & 1:
                yield a, j


def law(f, n, signs):
    rules = list(rules_of(f, n))
    w = np.full(signs.shape, len(rules)+1, dtype=np.int64)
    for a, j in rules:
        w += np.outer(signs[1 << j], signs[a])
    assert w.min() >= 1
    assert (w.sum(axis=1) == (len(rules)+1)*(1 << n)).all()
    return w


def observed(w, masks):
    return frozenset(a for a, (code, incidence) in enumerate(masks)
                     if np.array_equal(w@incidence, w[code]@incidence))


def checked(f, n):
    full = (1 << n)-1
    moves = {a: [(b, (a ^ b).bit_count()) for b in f if b != a and b & a == b] for a in f}
    width = max(min(d for _, d in moves[a]) for a in f if a)
    for m in range(n+1):
        reached, stuck = {full}, set()
        todo = [full]
        while todo:
            a = todo.pop()
            smaller = {b for b, d in moves[a] if d <= m}
            if not smaller:
                stuck.add(a)
            todo.extend(smaller - reached)
            reached.update(smaller)
        assert len(stuck) == 1
        core = next(iter(stuck))
        assert all(core & a == core for a in reached)
        assert (0 in reached) == (m >= width)
    words = set()
    for perm in permutations(range(n)):
        a = 0
        for i in perm:
            a |= 1 << i
            if a not in f:
                break
        else:
            words.add(perm)
    assert bool(words) == (width == 1)
    return width, frozenset(words)


def exhaust(n):
    points = range(1 << n)
    signs = np.array([[(-1)**((a & i).bit_count()) for i in points] for a in points])
    masks = [(np.arange(1 << n) & a, np.eye(1 << n, dtype=np.int64)[np.arange(1 << n) & a])
             for a in points]
    sizes = [0]*(n+1)
    spectra = set()
    for f in families(n):
        assert f == observed(law(f, n, signs), masks)
        width, words = checked(f, n)
        sizes[width] += 1
        spectra.add(words)
    return sizes[1:], len(spectra)


if __name__ == "__main__":
    results = [exhaust(n) for n in (1, 2, 3, 4)]
    assert results == [([1], 1), ([3, 1], 4), ([31, 13, 1], 23), ([1603, 644, 23, 1], 486)]
    print("2321 intersection-closed families through four positions, exact positive binary tables, every peeling path and order")
