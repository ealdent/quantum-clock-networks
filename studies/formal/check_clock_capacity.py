"""Exact inverse to the storage labels of the 28-ladder state.

Exercise both ends of the interval and many interior labels. Compare
compressed and uncompressed integer energy coordinates using no roots.
"""
from random import Random

from check_clock_compressed import C, DEGREE, capacity


def record(rows):
    shapes = tuple(tuple(y-min(row) for y in row) for row in rows[5:])
    value = sum(c*row[-1] for row, c in zip(rows, C, strict=True))
    return shapes, value


def limits(n, shapes):
    t = n-1
    lo, hi = -9*t, 4*t
    for c, row in zip(C[5:], shapes, strict=True):
        assert min(row) == 0 and max(row) <= t
        a = c*row[-1]
        b = c*(row[-1]+t-max(row))
        lo += min(a, b)
        hi += max(a, b)
    return lo, hi


def realize(n, shapes, target):
    t = n-1
    lo, hi = limits(n, shapes)
    assert lo <= target <= hi
    room = [t]*5 + [t-max(r) for r in shapes]
    # Reverse the order of extension of the contiguous interval.
    left = target-lo
    shift = [0]*len(C)
    for j in (10, 9, 8, 7, 6, 5, 0, 1, 4, 2, 3):
        amt = min(room[j], left//abs(C[j]))
        left -= abs(C[j])*amt
        shift[j] = amt if C[j] > 0 else room[j]-amt
    assert left == 0
    rows = [(i,) for i in shift[:5]]
    rows += [tuple(x+k for x in s) for k, s in zip(shift[5:], shapes, strict=True)]
    assert all(0 <= x < n for r in rows for x in r)
    assert record(rows) == (shapes, target)
    return rows


def coordinates(rows):
    return (tuple(x-r[-1] for r in rows for x in r[:-1]), record(rows)[1])


def check(n, rng):
    cases = 0
    for j in range(50):
        sample = [tuple(rng.randrange(n) for _ in range(d)) for d in [1]*5+DEGREE]
        if j == 0:
            sample = [(0,)*d for d in [1]*5+DEGREE]
        if j == 1:
            sample = [tuple([0]*(d-1)+[n-1]) for d in [1]*5+DEGREE]
        shape, value = record(sample)
        lo, hi = limits(n, shape)
        assert coordinates(sample) == coordinates(realize(n, shape, value))
        if n <= 6:
            targets = range(lo, hi+1)
        else:
            targets = {lo, lo+1, (lo+hi)//2, hi-1, hi, rng.randint(lo, hi)}
        for k in targets:
            assert coordinates(realize(n, shape, k))[1] == k
            cases += 1
    d = capacity(n)
    bits = (d-1).bit_length()
    assert 40230*(n-1)**18 <= d <= 40230*n**18
    if n in (263, 393):
        assert bits == {263: 160, 393: 171}[n]
    print(f"n={n:4d}   labels reconstructed {cases:4d}   qubits {bits:3d}   D/n^18 {d/n**18:.6f}")


if __name__ == "__main__":
    rng = Random(731)
    for n in (1, 2, 3, 4, 5, 6, 16, 263, 393, 1000):
        check(n, rng)
