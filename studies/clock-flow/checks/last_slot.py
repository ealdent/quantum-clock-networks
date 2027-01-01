"""Uniform small marginals can hide the only possible last position."""
from itertools import permutations
import numpy as np


def table(n, last, precision):
    entries = np.arange(2**n)
    full = (1 << n)-1
    w = np.full((len(entries), len(entries)), precision, dtype=np.int64)
    for j in range(n):
        if last != j:
            coefficient = 1-2*((entries >> j) & 1)
            parity = np.array([(-1)**(int(y & (full ^ (1 << j))).bit_count()) for y in entries])
            w += np.outer(coefficient, parity)
    assert w.min() > 0
    assert np.abs(w-precision).max() <= n-1
    assert (w.sum(axis=0) == 2**n*precision).all()
    assert (w.sum(axis=1) == 2**n*precision).all()
    return w


def check(n, last):
    precision = 10**9
    w = table(n, last, precision)
    good = set()
    for a in range(2**n):
        hidden = [j for j in range(n) if not (a >> j & 1)]
        axes = tuple(n-j for j in hidden)
        marg = w.reshape(2**n, *([2]*n)).sum(axis=axes)
        if len(hidden) >= 2:
            assert (marg == precision*2**len(hidden)).all()
        if np.array_equal(marg, marg[np.arange(2**n) & a]):
            good.add(a)
    for order in permutations(range(n)):
        k = 0
        for i in order:
            k |= 1 << i
            if k not in good:
                assert order[-1] != last
                break
        else:
            assert order[-1] == last


if __name__ == "__main__":
    for n in range(2, 8):
        for last in range(n):
            check(n, last)
    print("27 prescribed last positions through seven slots, uniform through n-2, exact integer weights within 6 parts per billion")
