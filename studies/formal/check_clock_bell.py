"""Unconditioned Bell correlations of two adjacent clock records.

Build the two-site density matrix by tracing over the position and every
other register. Compute each of the four correlators with raw, local
19-dimensional matrices. The analytic path counts are used only to check
the result. Setting 0 at the first site can erase a record coherently.
"""
from collections import defaultdict
from itertools import product
from math import comb, cos, hypot, sin, sqrt

import numpy as np

from check_clock_token import arcs, tag


# A site is blank or contains (receipt from left, receipt from right, output).
SLOTS = (None, 0, 1)
ALPHABET = [None, *product(SLOTS, SLOTS, (0, 1))]
D = len(ALPHABET)
INDEX = {r: j for j, r in enumerate(ALPHABET)}
I = np.eye(D)


def density(n):
    """Sum unnormalized outer products at identical environments."""
    packets = defaultdict(dict)
    choices = arcs(n)
    for t, left, right in choices:
        pattern = tag(n, t, left, right)
        weight = 1 / sqrt(len(choices) * 2**(n-pattern.count("0")))
        for bits in product(*[(None,) if k == "0" else (0, 1) for k in pattern]):
            row = tuple(
                INDEX[None if b is None else
                      (bits[i-1] if pattern[i] == "2" else None,
                       bits[(i+1) % n] if pattern[i] == "3" else None, b)]
                for i, b in enumerate(bits))
            env = packets[t, row[2:]]
            j = row[0]*D + row[1]
            assert j not in env
            env[j] = weight
    rho = np.zeros((D*D, D*D))
    for env in packets.values():
        j = list(env)
        v = list(env.values())
        rho[np.ix_(j, j)] += np.outer(v, v)
    np.testing.assert_allclose(np.trace(rho), 1)
    return rho


def instruments(c, s):
    """Use the same measurement at every size, even off the legal support."""
    a, z, u, v = [I.copy() for _ in range(4)]
    for j, r in enumerate(ALPHABET):
        if r is None:
            continue
        left, right, out = r
        z[j, j] = 1-2*out
        if left is None:
            continue
        a[j, j] = 0
        a[INDEX[left, right, 1-out], j] = 1
        for m, sign in ((u, 1), (v, -1)):
            m[j, j] = sign*s*(1-2*left)
            m[INDEX[1-left, right, out], j] = c
    for m in a, z, u, v:
        np.testing.assert_array_equal(m, m.T)
        np.testing.assert_allclose(m @ m, I, atol=1e-14)
    return [np.kron(x, y) for x, y in product((a, z), (u, v))]


def score(rho, c, s):
    E = [np.sum(m.T*rho) for m in instruments(c, s)]
    return E[0]+E[1]+E[2]-E[3]


def run():
    local = [a*(u+v)+z*(u-v) for a, z, u, v in product((-1, 1), repeat=4)]
    assert set(local) == {-2, 2}
    print(" n     Pr(AB)    Pr(CAB)   coherent   diagonal   min visibility")
    for n in range(3, 10):
        rho = density(n)
        diag = np.diag(np.diag(rho))
        p = comb(n, 3)/(n*(1+comb(n, 2)))
        r = comb(n-1, 3)/(n*(1+comb(n, 2)))
        c, s = r/hypot(r, p), p/hypot(r, p)
        peak = score(rho, c, s)
        base = score(diag, c, s)
        assert abs(peak-2*(1-p+hypot(r, p))) < 1e-12
        assert base <= 2+1e-13 and (peak > 2+1e-13) == (n >= 4)
        for angle in (-1.2, 0, 0.35, 0.7, 1.4, 1.9):
            for visibility in (0, 0.7, 1):
                noisy = rho*visibility+diag*(1-visibility)
                got = score(noisy, sin(angle), cos(angle))
                expected = 2*(1-p+visibility*r*sin(angle)+p*cos(angle)-(1-visibility)*(p-r))
                assert abs(got-expected) < 1e-12
        cutoff = f"{(2-base)/(peak-base):.7f}" if n >= 4 else "    --"
        if n == 6:
            assert abs(peak-(2+5/24*(sqrt(5)-2))) < 1e-12
        print(f"{n:2d}  {p:.7f}  {r:.7f}  {peak:.7f}  {base:.7f}  {cutoff}")
    print("All 19 local symbols retained. No flag or click selection.")


if __name__ == "__main__":
    run()
