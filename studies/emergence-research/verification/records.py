"""Algebraic and numerical reconstructions for RECORDS, THREE and REPEAT.

No fitting to known Hamiltonians is used for the reconstruction of the
operators. Only classical probabilities of length at most three are read.
"""
from fractions import Fraction as F
from itertools import product
from math import sqrt

import numpy as np
from numpy.linalg import norm, eigh

from feedback import date, g, G

rng = np.random.default_rng(7748)


def qutrit_root_test():
    """Exact rational arithmetic in Q[z] / (z^2+z+1), z = exp(2 pi i/3).
    Use the orthogonal columns u, sqrt(2) w to avoid irrational coordinates.
    """
    def mul(a, b):
        x, y = a
        u, v = b
        return x*u-y*v, x*v+y*u-y*v

    def plus(items):
        return tuple(map(sum, zip(*items)))

    def sqabs(x):
        a, b = x
        return a*a-a*b+b*b

    result = []
    for w in ((0, 1, -1, 0), (0, 0, 1, -1)):
        V = [(F(1, 2),)*4, w]
        phases = [(1, 0), (0, 1), (-1, -1), (1, 0)]
        M = [[plus(mul((v*t*coef, 0), a) for v, t, a in zip(u, w, phases))
              for w in V] for u, coef in zip(V, [1, F(1, 2)])]
        x, y = [plus(mul(row[i], M[i][0]) for i in range(2)) for row in M]
        result.append((sqabs(x)+2*sqabs(y))/4)
    assert result == [F(31, 1024), F(85, 1024)]
    print("four-level triple at third-turn intervals", *result)


def questions(theta, extended, times):
    return ([np.eye(10 if extended else 5)] + [date(theta, t, extended) for t in times],
            G if extended else g)


def records(lab):
    ps, state = lab
    p = np.stack(ps)
    both = np.stack([p, np.eye(len(state))-p])
    # Indexed in physical order i, sign, j, sign, k. 0 is yes, 1 is no.
    x = np.einsum("simn,n->ism", both, state)
    y = np.einsum("tjmn,isn->isjtm", both, x)
    z = np.einsum("kmn,isjtn->isjtkm", p, y)
    return (abs(z)**2).sum(axis=-1)


def reconstruct(data, base=None):
    """Canonical real representation, indexed by an independent set of columns
    and one common perpendicular direction. Uses only the array of answers.
    """
    def polar(d):
        return (d[..., 0, :]+d[..., 0, 0, :][..., None, :]-d[..., 1, :])/2
    h = polar(data)
    gram = h[0, 0]
    t = h[0, 0][None, :, :]+h[:, 0]-h[:, 1]
    # t_ijk = R_jik+R_kij. Thus 2 R_ijk = t_jik+t_kij-t_ijk.
    R = (t.swapaxes(0, 1)+t.transpose(1, 2, 0)-t)/2
    r = np.arange(len(gram))
    swap = (data[0, 0, :, 0, :].T+data[r, 0, :, 0, r]-data[r, 1, :, 0, r])/2
    # Ordered basis of first outcomes. Absolute signs of individual lifts
    # are set by a maximum-weight tree of nonzero pair comparisons.
    if base is None:
        base = []
        for i in r:
            sub = base + [i]
            if np.linalg.eigvalsh(gram[np.ix_(sub, sub)]).min() > 1e-8:
                base = sub
    V = np.linalg.cholesky(gram[np.ix_(base, base)]).T
    L = np.linalg.inv(V)
    C = L.T@R[:, base, :][:, :, base]@L
    k = np.einsum('ab,ibc->iac', L.T, R[:, base, :])
    defect = R-np.swapaxes(k, 1, 2)@k
    altern = swap-np.einsum('iaj,jai->ij', k, k)
    d = np.zeros_like(gram)
    t_idx = np.argmax(np.diagonal(defect, axis1=1, axis2=2), axis=1)
    for i in r[1:]:
        j = t_idx[i]
        d[i] = defect[i, j]/sqrt(defect[i, j, j])
    anchor = {1}
    while len(anchor) < len(r)-1:
        _, i, j = max((abs(altern[i, j]), i, j) for i in anchor for j in r[1:]
                      if j not in anchor)
        if d[i, j]*d[j, i]*altern[i, j] < 0:
            d[j] *= -1
        anchor.add(j)
    out = [np.eye(len(base)+1)]
    for i in r[1:]:
        j = t_idx[i]
        y = k[i, :, j]
        a = (R[i, j, j]-2*y@y+y@C[i]@y)/defect[i, j, j]
        f = d[i, base]@L
        out.append(np.block([[C[i], f[:, None]], [f[None, :], np.array([[a]])]]))
    return out, base


def real(z):
    return np.r_[z.real, z.imag]


def realop(z):
    return np.block([[z.real, -z.imag], [z.imag, z.real]])


def tv(p, q):
    return np.abs(p-q).sum()/2


def longer(ops, labels, source):
    s = source[:, None]
    for i in labels:
        y = ops[i]@s
        s = np.column_stack([y, s-y])
    return (abs(s)**2).sum(axis=0)


def lift(lab, indices, pivot):
    """One real isometry, with exact source, from a chosen Gram basis.
    Used only for checking the physical compression estimate.
    """
    ps, source = lab
    vectors = [ps[j]@source for j in indices]
    i, j = pivot
    vectors += [ps[i]@ps[j]@source]
    q, r = np.linalg.qr(np.column_stack([real(v) for v in vectors]))
    return q*np.sign(r.diagonal())


def triple_check():
    times = rng.uniform(-30, 30, 12)
    ref = questions(0, False, times)
    read = records(ref)
    P, base = reconstruct(read)
    assert len(base) == 9
    seqs = [rng.integers(1, len(P), size=k) for k in range(4, 13) for _ in range(12)]
    initial = np.eye(10)[0]
    err = max(tv(longer(*[ref[0], seq, ref[1]]), longer(P, seq, initial)) for seq in seqs)
    assert err < 1e-9
    print("recovered from three-answer table, dimension", len(initial), "future schedules",
          len(seqs), "max TV", err)
    pivot = np.unravel_index(np.argmax(abs(np.imag(
        np.column_stack([p@g for p in ref[0]]).conj().T @
        np.column_stack([p@g for p in ref[0]])))), (len(P), len(P)))
    q = lift(ref, base, pivot)
    for a in [.004, .002, .001, .0005]:
        target = questions(a, True, times)
        data = records(target)
        P1, _ = reconstruct(data, base)
        delta = abs(read-data).max()
        k = max(norm(x-y, 2) for x, y in zip(P, P1))
        w = lift(target, base, pivot)@q.T
        r = [realop(p) for p in ref[0]]
        t = [realop(p) for p in target[0]]
        comp = max(norm(w.T@y@w-x, 2) for x, y in zip(r, t))
        leak = max(norm(y@w-w@x, 2) for x, y in zip(r, t))
        assert norm(w@real(g)-real(G)) < 1e-12 and delta < 6*a*a
        assert comp < 5e3*delta and leak < 200*sqrt(delta) and k < 1e4*delta
        print("theta, inferred change / eps, compression / eps, leakage / sqrt(eps)",
              a, k/delta, comp/delta, leak/sqrt(delta))
    return r, t, w


def paths2(ps):
    n = len(ps[0])
    q = np.eye(n)[None]
    for p in ps:
        z = p@q
        q = np.concatenate([z, q-z])
    return q


def random_reflections(ps, bits):
    n = len(ps[0])
    a = np.eye(n)
    for p, b in zip(ps, bits):
        if b:
            a = (2*p-np.eye(n))@a
    return a


def fixed_check(r, t, w):
    diff = 0
    for trial in range(20):
        m = 2+trial % 7
        steps = rng.integers(1, len(r), size=m)
        P, Q = [r[i] for i in steps], [t[i] for i in steps]
        kappa = max(norm(w.T@q@w-p, 2) for p, q in zip(P, Q))
        x, y = paths2(P), paths2(Q)
        a, b = norm(y@w-w@x), norm(w.T@y@w-x)
        assert a <= 2*sqrt(len(P[0])*m*kappa)
        assert b <= 11*len(P[0])*m*kappa
        random = []
        for bits in product([0, 1], repeat=m):
            z = random_reflections(Q, bits).T@w@random_reflections(P, bits)-w
            random.append([norm(z)**2, norm(w.T@z)**2])
        diff = max(diff, max(abs(np.sqrt(np.mean(random, axis=0))-[a, b])))
    assert diff < 1e-12
    print("20 fixed blocks, max discrepancy under reflection transform", diff)


if __name__ == "__main__":
    qutrit_root_test()
    fixed_check(*triple_check())
