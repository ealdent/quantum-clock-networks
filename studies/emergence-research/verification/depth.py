"""Compare the actual 4-level clocks and static qutrit of DEPTH.md.

The segment search enumerates all no paths with consecutive repeats removed
(no new information) and solves the feedback recursion at yes/reset nodes.
"""
from itertools import product
from math import ceil, log, pi, sqrt
import numpy as np

alpha = sqrt(2)-1
t = alpha/3
zeta = lambda x: np.exp(2j*pi*x)
g, e, z, w = np.eye(4, dtype=complex)
X = np.array([e, zeta(1/3)*e, zeta(t)*e, z])
ideal = (g+X)/sqrt(2)


def build(B):
    _, q = min((abs(alpha*q-round(alpha*q)), q) for q in range(1, B//4+1))
    r = round(alpha*q)
    M = B//(2*q)
    F = 3*M*q+1
    dates = np.array([0., 1/3, (M*r+t)/F, 1/(6*q)])
    freq = np.array([F-3*q, F, F+3*q])
    assert min(freq) > 0 and max(freq)*max(dates) <= B
    # Direct three-frequency orbit and an independent, stable realization in (6).
    T = zeta(dates[:, None]*freq)*np.sqrt([.25, .5, .25])
    err = (r-q*alpha)/F
    D = np.sin(pi*err)**2
    xi = zeta(t-F/(6*q))*D
    Y = X.copy()
    Y[2] = zeta(t)*(1-D)*e + xi*z + np.sqrt(2*D*(1-D))*w
    assert np.max(abs(Y.conj() @ Y.T - T.conj() @ T.T)) < 3e-11
    V = (g+Y)/sqrt(2)
    J = np.eye(4, dtype=complex)[:, :3]
    J[3, :] = (ideal[2, :3]-V[2, :3]).conj()/V[2, 3].conj()
    assert np.max(abs(V.conj() @ J - ideal[:, :3].conj())) < 2e-14
    assert np.linalg.norm(J[3, :]) <= 2*sqrt(D)
    return V, D


def first(vec, settings, path):
    out = []
    for i in path:
        a = np.vdot(settings[i], vec)
        out.append(abs(a))
        vec = vec-a*settings[i]
    out.append(np.linalg.norm(vec))
    a = np.array(out)
    assert abs(a @ a-1) < 8e-12
    return a


def survival(settings, start, m):
    u, v = settings[:2]
    r = abs(np.vdot(u, v))**2
    P = np.column_stack((u, v))
    c = np.linalg.norm(start-P@np.linalg.pinv(P)@start)**2
    a1 = 1-abs(np.vdot(u, start))**2
    return c+(a1-c)*r**(m-1)


def paths(start, L):
    if L == 0:
        yield ()
    else:
        for i in range(4):
            if i != start:
                for tail in paths(i, L-1):
                    yield (i,)+tail


def segment_table(device, L):
    # Each row gives one minus the affinity of the segment's laws,
    # and the continuation weights for all possible first-yes positions.
    A = np.vstack((ideal, g))
    B = np.vstack((device, g))
    table = {}
    for k in range(1, L+1):
        for start in range(5):
            rows = []
            for p in paths(start, k):
                a = first(A[start], ideal, p)
                b = first(B[start], device, p)
                rows.append((p, .5*float((a-b)@(a-b)), a*b))
            table[k, start] = (np.array([x[0] for x in rows]),
                               np.array([x[1] for x in rows]),
                               np.array([x[2] for x in rows]))
    return table


def feedback(table, N, L):
    # H^2 / 2. Stopping on an all-no word or deliberately resetting at that
    # word is allowed, as is a reset immediately after any yes.
    value = np.zeros((N+1, L+1, 5))
    for n in range(1, N+1):
        for c in range(1, L+1):
            for start in range(5):
                if start == 4 and c < L:
                    continue
                for k in range(1, min(c, n)+1):
                    path, H, wgt = table[k, start]
                    v = H + wgt[:, k]*value[n-k, L, 4]
                    for j in range(k):
                        v += wgt[:, j]*value[n-j-1, c-j-1, path[:, j]]
                    value[n, c, start] = max(value[n, c, start], v.max())
        value[n, :, :] = np.maximum(value[n, :, :], value[n, L, 4])
    return 2*value[N, L, 4]


def feedback_check():
    for B in (8, 32):
        V, D = build(B)
        table = segment_table(V, 6)
        for n in (2, 4, 12):
            vals = [feedback(table, n, L) for L in (1, 2, 3, 4, 5, 6)]
            assert vals[0] < 1e-27 and min(np.diff(vals)) > -2e-15
            assert vals[1] > 0
            for l, val in enumerate(vals, 1):
                assert val < 150*n*min(D, 4**l*D**2)
        print(f"B={B:2}  best H^2 at 12 queries, L=1..6", np.array(vals))


def sweep():
    rng = np.random.default_rng(2312)
    for B in (8, 16, 32, 64, 128, 256):
        V, D = build(B)
        k0 = ceil(-log(D)/log(4))
        for A in (ideal, V):
            for h in (g, A[2], z):
                for k in (1, 2, k0, 2*k0, 4*k0):
                    path = [j % 2 for j in range(k)]
                    assert abs(first(h, A, path)[-1]**2-survival(A, h, k)) < 3e-15
        a, b = ideal[2], V[2]
        for k in (2, 3, 4, k0, 2*k0, 10*k0):
            for _ in range(60):
                path = rng.integers(0, 4, k)
                u = first(a, ideal, path)
                v = first(b, V, path)
                assert np.sum((u-v)**2) < 150*min(D, 4**k*D**2)
        path = [j % 2 for j in range(k0+2)]
        u, v = first(a, ideal, path), first(b, V, path)
        h2 = np.sum((u-v)**2)
        assert .05 < h2/D < 5
        print(f"B={B:3}  D0={D:.5g}  m={k0+2:2}  all-no target={u[-1]**2:.4g}  "
              f"clock={v[-1]**2:.4g}  H^2/D0={h2/D:.4f}")


def arbitrary_models():
    rng = np.random.default_rng(843)
    for n, m in product([2, 3, 6, 17], [1, 2, 4, 8, 12]):
        for _ in range(25):
            V = rng.normal(size=(3, n))+1j*rng.normal(size=(3, n))
            V /= np.linalg.norm(V, axis=1)[:, None]
            val = first(V[2], V, [j % 2 for j in range(m)])[-1]**2
            assert abs(val-survival(V, V[2], m)) < 7e-14


if __name__ == '__main__':
    arbitrary_models()
    sweep()
    feedback_check()
    print('500 alternating tests, 2160 random paths and two finite feedback searches passed.')

