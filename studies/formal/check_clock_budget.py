"""Bound the outside phases through double clicks. Enumerate all smaller
level sets and implement the physical lottery using the actual meter isometries.
"""
from itertools import combinations
from fractions import Fraction

import numpy as np

from check_clock_pairing import same


def verify(m, d, p):
    index = m + np.subtract.outer(np.arange(m), np.arange(m))
    assert m**2*p[m] <= d*p[index].sum() + 2e-12
    assert min(p) > -2e-12 and max(p) <= 1 + 2e-12


def fixed(m, labels):
    """A single draw. Include the low-probability nonmatching branch."""
    d = len(labels)
    spare = next(i for i in range(m) if i not in labels)
    keep = (m-1)/(m-d + d*(m-1))
    labels = np.array(labels)
    outside = -2*labels
    meter = -np.add.outer(np.arange(m), np.arange(m))
    env = np.r_[0, outside-meter[spare, spare]]
    v = np.zeros((d, m, m, d+1))
    v[np.arange(d), labels, labels, 0] = np.sqrt(keep)
    v[np.arange(d), spare, spare, 1+np.arange(d)] = np.sqrt(1-keep)
    x, y, z, w = np.nonzero(v)
    same(outside[x], meter[y, z] + env[w])
    same(np.einsum("ibcr,jbcr->ij", v, v), np.eye(d))
    # A pure stationary handoff, with a common turn n registered on the clocks.
    basis = np.zeros((m, m, d))
    basis[labels, labels, np.arange(d)] = 1/np.sqrt(d)
    a, b, j = np.nonzero(basis)
    same(a + b + outside[j], 0)
    turns = np.exp(1j*np.pi*np.outer(np.arange(2*m), np.arange(m))/m)
    start = np.einsum("na,nb,abj->nabj", turns, turns, basis)
    same((np.abs(start)**2).sum(axis=(1, 2, 3)), 1)
    test = np.eye(m)/np.sqrt(m)
    click = np.einsum("nabj,jcer,ac,be->nr", start, v, test, test, optimize=True)
    p = np.linalg.norm(click, axis=1)**2
    verify(m, d, p)
    return p


def unstructured(m, d, rng):
    # Allow arbitrary amplitudes at up to d frequencies, including duplicates.
    raw = rng.integers(0, 2*d+1, 2*d)
    phases = np.exp(1j*rng.normal(size=d))[raw % d]
    c = rng.normal(size=(4, 2*d)) + 1j*rng.normal(size=(4, 2*d))
    c /= np.abs(c).sum()
    p = np.linalg.norm(c @ np.vander(phases, 2*m, increasing=True), axis=0)**2
    verify(m, len(np.unique(phases)), p)


def main():
    rng = np.random.default_rng(238013)
    draws = pairs = 0
    for m in range(2, 10):
        for d in range(1, m):
            values = [fixed(m, labels) for labels in combinations(range(m), d)]
            p = np.mean(values, axis=0)
            exact = Fraction(m-d, m*m*(m-d + d*(m-1)))
            target = np.zeros(2*m)
            target[::m] = 1/m**2
            same(abs(p-target), float(exact))
            verify(m, d, p)
            for _ in range(20):
                unstructured(m, d, rng)
            draws += len(values)
            pairs += 1
            if m <= 4 or d == m-1:
                print(f"m={m}, d={d}, least maximum error {exact}, {len(values)} choices of levels.")
    print(f"{draws} conserving channels, {pairs} uniform lotteries and {20*pairs} extra complex amplitude tests.")


if __name__ == "__main__":
    main()
