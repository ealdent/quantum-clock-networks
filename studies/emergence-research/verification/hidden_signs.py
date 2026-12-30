"""Exact finite checks for HIDDEN-SIGNS, STATIC-SPLITS and terminal layers.

Use rational, generally non-normalized, coordinates. Compute joint laws as
finite Laurent series in *independent* setting variables, without sampling.
"""
from collections import defaultdict
from fractions import Fraction as Q
from itertools import product
from math import prod
import numpy as np

if not __debug__:
    raise RuntimeError("Use Python without -O")


def model(H, W, R):
    n = len(H)
    assert len(W) == n == len(R) and min(W) > 0 and W[0] == 1
    assert H[0] == 0 and H.count(0) == 1 and R[0,0] == 0
    assert (R @ R == np.eye(n, dtype=int)).all()
    M = np.diag(W)
    assert (M @ R == R.T @ M).all()
    return H, W, R


def fock(E, p):
    """Energy subset basis rescaled by products of sqrt(p_j)."""
    assert sum(p) == 1 and min(p) > 0
    size = 2**len(E)
    H, W = [], []
    R = np.full((size, size), Q(0), dtype=object)
    for k in range(size):
        modes = [i for i in range(len(E)) if (k >> i) & 1]
        H.append(sum(E[i] for i in modes))
        W.append(prod((p[i] for i in modes), start=Q(1)))
        for j,f in enumerate(p):
            r = k ^ (1<<j)
            sign = (-1)**sum(i<j for i in modes)
            R[r,k] = sign*(f if r < k else Q(1))
    return model(H,W,R)


def split():
    # Scale rows 1 and 3 in the first sector by sqrt(2).
    A = np.array([[1,1,1,1],[1,0,-1,0],[1,-1,1,-1],[0,1,0,-1]], dtype=object)*Q(1,2)
    W = [1,2,1,2]+[1]*4
    B = A.T @ np.diag(W[:4])
    Z = np.full((4,4), Q(0), dtype=object)
    return model([0,2,4,6,-1,1,3,5],W,np.block([[Z,A],[B,Z]]))


def propagation(m, signs):
    """At each level, append the exponent of the new independent label."""
    H,W,R = m
    steps = [[(i,H[i]-H[j],R[i,j]/2) for i in range(len(W)) if R[i,j]]
             for j in range(len(W))]
    v = [defaultdict(Q) for _ in H]
    v[0][()] = Q(1)
    for s in signs:
        u = [defaultdict(Q) for _ in H]
        for j,poly in enumerate(v):
            if not poly:
                continue
            for z,c in poly.items():
                u[j][z+(0,)] += c/2
                for i,d,r in steps[j]:
                    u[i][z+(d,)] += s*c*r
        v = u
    return v


def normpoly(m, signs, ret=False):
    v = propagation(m,signs)
    res = defaultdict(Q)
    for i,T in enumerate(v):
        if ret and i:
            continue
        for a,u in T.items():
            for b,w in T.items():
                res[tuple(x-y for x,y in zip(a,b))] += m[1][i]*u*w
    return {z:c for z,c in res.items() if c}


def markov(E,p,signs):
    pol = {(0,):Q(1,2)}
    for s,t in zip(signs,signs[1:]):
        out = defaultdict(Q)
        for k,c in pol.items():
            out[k+(0,)] += c/2
            for x,r in zip(E,p):
                for d in (x,-x):
                    out[k[:-1]+(k[-1]-d,d)] += c*s*t*r/4
        pol = out
    return {z:c for z,c in pol.items() if c}


def ac(m, E, p, whole):
    """Check both products in the anticommutator by energy differences."""
    H,W,R = m
    n = len(H)
    for j in range(n if whole else 1):
        for i in range(n):
            T = defaultdict(Q)
            for k in range(n):
                if R[i,k] and R[k,j]:
                    T[H[k]-H[j]] += R[i,k]*R[k,j]
                    T[H[i]-H[k]] += R[i,k]*R[k,j]
            if i == j:
                for x,q in zip(E,p):
                    T[x] -= q
                    T[-x] -= q
            assert not any(T.values()), (i,j,T)


def eighth(pol,dates):
    # Rational answer at settings in multiples of pi/4. Reduce z^4 = -1.
    out = [Q(0)]*4
    for z,c in pol.items():
        k = sum(a*b for a,b in zip(z,dates)) % 8
        out[k%4] += c if k < 4 else -c
    assert not any(out[1:]), out
    return out[0]


def speed(m):
    H,W,R = m
    P = (np.eye(len(H),dtype=int)+R)*Q(1,2)
    v = P[:,0]
    w = P @ (H*v)
    return 2*(w @ (W*w))-(2*(v @ (W*w)))**2


def main():
    for E,p in [([1,3],[Q(1,2)]*2),([1,3,5],[Q(1,2),Q(1,4),Q(1,4)])]:
        for S in product((1,-1),repeat=len(E)):
            F = [a*s for a,s in zip(E,S)]
            M = fock(F,p)
            ac(M,E,p,True)
            assert len(set(M[0])) == len(M[0])
            assert 4*speed(M) == sum(q*a*a for q,a in zip(p,F))-sum(q*a for q,a in zip(p,F))**2
            for s in product((1,-1),repeat=3):
                assert normpoly(M,s) == markov(E,p,s)
        M = fock(E,p)
        if len(E)==2:
            assert speed(M)==Q(1,4) and speed(fock([1,-3],p))==1
            assert normpoly(M,[1]*2,True) != normpoly(fock([1,-3],p),[1]*2,True)
    print("PASS full Clifford polynomial identities, all sign choices, exact speeds.")
    K = split()
    ac(K,E,p,False)
    assert speed(K) == Q(5,4) and speed(M)==Q(11,16)
    for n in range(1,4):
        for s in product((1,-1),repeat=n):
            assert normpoly(K,s) == markov(E,p,s)
    dates = [0,1,3,4]
    for L, prob in ((M,Q(1,16)), (K,Q(3,32))):
        for n,P in enumerate([Q(1,2),Q(1,4),Q(1,8),prob],1):
            assert eighth(normpoly(L,[1]*n),dates[:n]) == P
    print("PASS static collapse, all tables through depth 3 as polynomials, 1/16 vs 3/32 at 4.")


if __name__ == "__main__":
    main()

