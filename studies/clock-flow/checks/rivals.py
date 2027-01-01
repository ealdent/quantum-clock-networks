"""Enumerate small comparison tables without assuming the extremal shape.

The main proof is in Threshold.lean. These floating-point solves also
check the switching and bordered spectral consequences of the bound.
"""
from itertools import combinations
from math import factorial

import numpy as np
from scipy.optimize import brentq

from resonance import close


def tables(n):
    upper = np.triu_indices(n, 1)
    bits = len(upper[0])
    S = np.zeros((2**bits, n, n))
    ids = np.arange(len(S))[:, None]
    S[:, upper[0], upper[1]] = 2*((ids >> np.arange(bits)) & 1)-1
    S -= S.transpose(0, 2, 1).copy()
    return S


def ceilings(angles):
    t = sum(angles)
    a, b, c = sorted(angles)[:3]

    def value(z):
        p = 8*np.sin(a)*np.sin(b)*np.sin(z)
        rest = t-a-b-z
        return (np.sin(t)-p*np.cos(rest))/(np.cos(t)+p*np.sin(rest))

    return value(c), value(t-a-b)


def threshold(S, cycles, angles):
    n = len(angles)
    r = np.tan(angles)
    t = sum(angles)
    assert min(r) > 0 and t < np.pi/2
    M = np.eye(n) + 1j*S*r
    # Columns are scaled. This is the original, asymmetric form of the equation.
    x = np.linalg.solve(M, np.ones((len(S), n, 1)))[:, :, 0]
    y = x @ r
    close(y.imag, 0)
    y = y.real
    close(y[cycles == 0], np.tan(t))
    local, wide = ceilings(angles)
    close(max(y[cycles > 0]), max(local, wide))
    assert np.tan(t) - max(local, wide) >= min(1., min(r))**3/4
    # At the ordered response the open amplitudes sort the labels.
    ordered = x[cycles == 0]
    assert np.min(ordered.real) >= 1-1.e-10
    slopes = ordered.imag/ordered.real
    close(np.sign(slopes[:, None, :] - slopes[:, :, None]), S[cycles == 0])
    return local, wide


def radius_test(S, n, cycles):
    # Normalize the extra vertex to be a source.
    U = np.zeros((len(S), n+1, n+1))
    U[:, 0, 1:] = 1
    U[:, 1:, 0] = -1
    U[:, 1:, 1:] = S
    R = np.linalg.eigvalsh(1j*U)[:, -1]
    close(R[cycles == 0], 1/np.tan(np.pi/(2*(n+1))))
    if n == 3:
        target = np.sqrt(3.)
    else:
        def equation(a):
            return (n-2)*a + np.arctan(3*np.tan(a)) - np.pi/2
        a = brentq(equation, 0., np.pi/(2*n), xtol=1.e-15)
        target = 1/np.tan(a)
        close(ceilings([a]*n), [target]*2)
    close(max(R[cycles > 0]), target)
    return target


def main():
    rng = np.random.default_rng(26003)
    for n in (3, 4, 5, 6):
        S = tables(n)
        cycles = np.zeros(len(S), dtype=int)
        for i, j, k in combinations(range(n), 3):
            cycles += (np.abs(S[:, i, j]+S[:, j, k]+S[:, k, i]) == 3)
        assert np.sum(cycles == 0) == factorial(n)
        close(np.sum(S.sum(axis=2)**2, axis=1), (n**3 - n)/3 - 8*cycles)
        profiles = [np.full(n, t/n) for t in (.2, 1., 1.54, 1.57)]
        for t in (.5, .91, 1.333, 1.56, 1.569):
            w = rng.lognormal(mean=0., sigma=1.3, size=n)
            profiles.append(t*w/w.sum())
        scores = [threshold(S, cycles, a) for a in profiles]
        if n >= 4:
            assert scores[0][0] > scores[0][1] and scores[2][0] < scores[2][1]
        target = radius_test(S, n, cycles)
        print(f"{n} nonreference sites. {len(S)} tables, {len(profiles)} profiles, "
              f"{factorial(n)} orders. Second bordered radius {target:.8f}.")
    # Losing the positive budget invalidates the maximum principle.
    S = tables(3)
    r = np.tan(.57)
    vals = np.linalg.solve(np.eye(3) + 1j*r*S, np.ones((8, 3, 1))).sum(axis=1)*r
    assert np.max(vals.real) > 0 > np.tan(3*.57)
    print("Beyond the budget, an ordered response need not be the maximum.")


if __name__ == "__main__":
    main()
