"""Pair data. Compute a nullity directly on a real basis of Hermitian
operators, compare it to the gap formula, and dilate invisible perturbations.
"""
from itertools import combinations

import numpy as np
from sympy import Matrix, zeros

rng = np.random.default_rng(28754)


def dimensions(E):
    r = len(E)
    diff = {}
    for i, j in combinations(range(r), 2):
        diff.setdefault(E[j]-E[i], []).append((i, j))
    relations = []
    for pairs in diff.values():
        u, v = pairs[0]
        for i, j in pairs[1:]:
            c = [0]*r
            for k, sign in [(i, -1), (j, 1), (u, 1), (v, -1)]:
                c[k] += sign
            relations.append(c)
    s = r-1-Matrix(relations).rank()
    expected = 2*(r*(r-1)//2-len(diff))-r+1+s
    # Columns of D lie in the complement of (1,...,1). Test a full
    # Hermitian basis in those coordinates. Work over integers.
    D = Matrix(r, r-1, lambda i, j: int(i == j)-int(i == r-1))
    X = [D[:, i] for i in range(r-1)]
    symmetric = [x*x.T for x in X]+[x*y.T+y*x.T for x, y in combinations(X, 2)]
    skew = [x*y.T-y*x.T for x, y in combinations(X, 2)]

    def rank(forms):
        Y = zeros(len(forms), E[-1]+1)
        for idx, A in enumerate(forms):
            for i in range(r):
                for j in range(i, r):
                    Y[idx, E[j]-E[i]] += A[i, j]
        return Y.rank()
    got = (r-1)**2-rank(symmetric)-rank(skew)
    assert got == expected
    assert (got == 0) == all(len(v) == 1 for v in diff.values())
    if tuple(E) == tuple(range(1, r+1)) and r > 1:
        assert got == (r-2)**2
    return next((v[:2] for v in diff.values() if len(v) > 1), None)


def realize(E, pairs):
    p = rng.uniform(.15, .85)
    r = len(E)
    a = rng.uniform(.8, 1.4, size=r)
    a *= np.sqrt(p*(1-p))/np.linalg.norm(a)
    v = np.r_[p, a]

    def edge(i, j):
        x = np.eye(r)[i]/a[i]-np.eye(r)[j]/a[j]
        return np.outer(x, x)
    H = edge(*pairs[0])-edge(*pairs[1])
    H /= np.linalg.norm(H, 2)
    assert np.linalg.norm(H@a) < 1e-12
    e, V = np.linalg.eigh(H)
    assert sum(e < -1e-10) == sum(e > 1e-10) == 1
    C = np.outer(V[:, 0], V[:, 0])
    I = np.eye(r+1)
    t = np.r_[0., rng.uniform(-4, 4, size=18)]
    phases = np.exp(-1j*np.outer(t, np.r_[0., E]))
    table = []
    for step in [0., .3]:
        A = np.outer(v, v)/p
        A[1:, 1:] += C+step*H
        assert abs(np.dot(v, v)-p) < 1e-12
        assert np.linalg.norm(A[:, 0]-v) < 1e-12
        vals, S = np.linalg.eigh(A-A@A)
        assert min(vals) >= -1e-12
        if step == 0:
            assert np.linalg.norm(vals) < 1e-12
        else:
            assert max(vals) > 1e-3
        B = (S*np.sqrt(np.where(vals > 1e-12, vals, 0.)))@S.T
        P = np.block([[A, B], [B, I-A]])
        assert np.linalg.norm(P@P-P) < 1e-11
        Q = np.eye(2*r+2)-P
        u = np.c_[phases, np.exp(-1j*t[:, None])*np.ones_like(phases)]
        g = np.eye(2*r+2)[0]
        rec = np.stack([np.sum(abs((u*(M@g))@N.T)**2, axis=1)
                        for M in (P, Q) for N in (P, Q)])
        F = (phases*v)@v
        assert np.max(abs(rec[1]+rec[2]-2*(p-F.real))) < 1e-10
        assert np.max(abs(rec.sum(axis=0)-1)) < 1e-10
        table.append(rec)
    assert np.max(abs(table[0]-table[1])) < 1e-10


if __name__ == "__main__":
    count, rivals = 0, 0
    for rank in range(1, 8):
        for tail in combinations(range(2, 10), rank-1):
            E = (1, *tail)
            pairs = dimensions(E)
            count += 1
            if pairs:
                realize(E, pairs)
                rivals += 1
    print(count, "exact dimensions,", rivals, "resonant projection pairs")

