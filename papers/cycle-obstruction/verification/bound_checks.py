"""Finite tests of the triangle proofs and entanglement concentration."""
import itertools, math
from bisect import bisect_right
from fractions import Fraction

import numpy as np
from numpy.testing import assert_allclose

def pure_triangle(m):
    """Exact up to floating-point evaluation, using two independent total coordinates.
    n0, n1, n2 independent binomial(m,1/2), totals reduced to n0-n2 and n1-n0.
    At fixed n0 each remaining variable can be distributed by an outer product.
    The edge of interest shifts only one of those coordinates."""
    b = np.array([math.comb(m,i)/2**m for i in range(m+1)])
    P = np.zeros((2*m+1,2*m+1))
    for i in range(m+1):
        P[i:i+m+1,m-i:2*m-i+1] += b[i]*np.outer(b[::-1],b)
    assert_allclose(P.sum(),1.)
    return np.sqrt(b[:-1]*b[1:]).sum(), np.sqrt(P[:-1,:]*P[1:,:]).sum()

def triangle():
    direct, M = pure_triangle(1)
    assert_allclose([direct,M],[.5,(1+np.sqrt(2))/4])
    upper=M-(np.sqrt(4.41+6*(2-np.sqrt(2)))-2.1)**2/432
    # Section 5 rounds both coefficients up. Substitute the printed bound
    # back into the equality at the smallest allowed E = 16 sum_i (M - S_i).
    r = np.sqrt(2)
    assert np.sqrt(6/r) <= 2.1
    assert 2/(3*r) + 1/6 + 1/r + (3*r)**(-1.5) <= 1.5
    assert np.sqrt(5)/4 < upper < 0.602370 < M
    E = 16 * 3 * (M - upper)
    assert_allclose(2.1*np.sqrt(E) + 1.5*E, 2-r, rtol=1e-12)
    S = np.linspace(-np.pi,np.pi,501)
    q = np.linspace(0,2*np.pi,11,endpoint=False)
    a,b=np.meshgrid(q,q)
    x = np.array([np.broadcast_to(a[...,None],a.shape+(len(S),)),
        np.broadcast_to(b[...,None],b.shape+(len(S),)),S-a[...,None]-b[...,None]])
    prob=np.prod(1+np.cos(x),axis=0)
    mom=(np.exp(1j*x)*prob).mean(axis=(1,2))
    assert_allclose(prob.mean(axis=(0,1)),1+np.cos(S)/4)
    for val in mom: assert_allclose(val,.5+np.exp(1j*S)/4)
    G=(mom[0]*np.exp(-1j*S/3)).real
    lo=G[len(S)//4]
    assert_allclose(lo,np.sqrt(3)/4+1/8)
    assert_allclose(np.abs(mom[:, len(S)//4]), np.sqrt(5)/4)
    if np.max(G-lo-np.cos(S)/(6*(np.sqrt(3)-1)))>1e-12: raise AssertionError("tangent")
    print(f"Triangle: consistent lower {lo:.10f}, flagged lower {np.sqrt(5)/4:.10f}, "
          f"Section 5 upper {upper:.10f}, individual ceiling {M:.10f}")
    print("m   direct M    triangle M   m*(1-triangle M)")
    for m in (1,2,4,8,16,32,64,128):
        d,t=pure_triangle(m)
        if d > t + 1e-12 or t > 1 + 1e-12:
            raise AssertionError("mode bound")
        print(f"{m:3d} {d:.9f} {t:.9f} {m*(1-t):.9f}")

def concentration():
    """Section 7. Check one common outcome space across three charge sectors."""
    m, K = 5, 4
    # Integer weights for probabilities (0.28, 0.49, 0.23) keep coincident
    # breakpoints identical until the matrices are evaluated numerically.
    weights = np.array([28, 49, 23], dtype=np.int64)
    strings = np.array(list(itertools.product(range(3), repeat=m)))
    products = weights[strings].prod(axis=1)
    sectors = [products[strings.sum(axis=1) == t] for t in (3, 4, 5)]
    masses = np.array([w.sum() for w in sectors])
    lams = [w / mass for w, mass in zip(sectors, masses)]
    ends = []
    for w, mass in zip(sectors, masses):
        assert K * w.max() < mass
        ends.append([Fraction(int(n), int(mass)) for n in np.cumsum(K * w)])
    cuts = sorted({Fraction(0), Fraction(1)} | {x % 1 for end in ends for x in end})

    # Each column is a normalized input in the matched Schmidt basis.
    # After conditional relabeling, the output must carry the same sector
    # amplitudes tensored with a single uniform rank-K Schmidt vector.
    offsets = np.cumsum([0] + [len(lam) for lam in lams])
    basis = np.zeros((offsets[-1], len(sectors)))
    for s, lam in enumerate(lams):
        basis[offsets[s]:offsets[s+1], s] = np.sqrt(lam)
    target = np.kron(np.eye(len(sectors)), np.ones((K, 1)) / np.sqrt(K))
    amplitudes = np.sqrt(masses / masses.sum()) * np.array([1, 1j, -1])
    state = basis @ amplitudes
    complete = np.zeros((offsets[-1], offsets[-1]))

    for a, b in zip(cuts, cuts[1:]):
        midpoint = (a + b) / 2
        prob = float(b - a)
        kraus = np.zeros((len(sectors) * K, offsets[-1]))
        for s, (lam, end) in enumerate(zip(lams, ends)):
            chosen = [bisect_right(end, midpoint + j) for j in range(K)]
            assert len(set(chosen)) == K
            kraus[s*K + np.arange(K), offsets[s] + chosen] = np.sqrt(prob / (K * lam[chosen]))

        # The column identity tests arbitrary superpositions by linearity.
        assert_allclose(kraus @ basis, np.sqrt(prob) * target, rtol=1e-12)
        out = kraus @ state
        assert_allclose(np.vdot(out, out), prob, rtol=1e-12)
        assert_allclose(out / np.sqrt(prob), target @ amplitudes, rtol=1e-12)
        complete += kraus.T @ kraus
    assert_allclose(complete, np.eye(offsets[-1]), rtol=1e-12, atol=1e-14)
    assert len(cuts) - 1 == 122
    print(f"Capped Schmidt conversion, {len(sectors)} qutrit sectors, {len(cuts)-1} common cells passed")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("These checks require assertions. Run Python without -O.")
    triangle()
    concentration()
