"""Restoring the free clock energy to the intervention Hamiltonian.

Independently reconstruct the triangular graph and integer certificate,
then diagonalize the preparation law in each total excitation sector.
Use the exact flag graph at all tick counts. Only the small tensor
examples build the complete device and the two control sources.
"""
from math import ceil, pi, sin

import mpmath as mp
import numpy as np
from scipy.linalg import block_diag
from scipy.sparse import coo_matrix, diags
from scipy.sparse.linalg import eigsh

from check_clock_offset import (ALLOWED, EDGES, actions, close, comparison, find_levels,
                                offsets, operator, pin, private, profile, propagate)


def shape(n):
    cells = [None]+[(k, i) for k in range(1, n) for i in range(k)]
    where = {a: j for j, a in enumerate(cells)}
    links = [(0, 1)]
    for k in range(1, n-1):
        for i in range(k):
            links.extend((where[k, i], where[k+1, j]) for j in [i, i+1])
    rows = np.repeat(np.arange(len(links)), 2)
    B = coo_matrix((np.tile([1, -1], len(links)), (rows, np.ravel(links))),
                   shape=(len(links), len(cells))).tocsr()
    return B.T @ B


def certificate():
    # Only rational arithmetic is needed once a candidate is supplied.
    L = shape(6).toarray()
    L[0, 0] += 1
    with mp.workdps(65):
        E, U = mp.eigsy(mp.matrix(L.tolist()))
        v = np.array([int(mp.nint(U[i, 0]/U[0, 0]*10**21)) for i in range(16)], dtype=object)
        assert v.tolist() == [
            1000000000000000000000,
            1975639604046001249395,
            2439395724560520922837, 2439395724560520922837,
            2682726588062574430495, 2600396335834201124071, 2682726588062574430495,
            2813708152786920956951, 2729723604918757000628,
            2729723604918757000628, 2813708152786920956951,
            2883962624229689504310, 2805892201367615128376, 2763382146549839547537,
            2805892201367615128376, 2883962624229689504310]
        residual = 10**18*(L @ v)-24360395953998750*v
        assert all(0 <= r <= x for r, x in zip(residual, v))
        print("16 positive integer rows checked. Ring splitting", mp.nstr(E[0], 21))
        return float(E[0])


def budget():
    t, _ = profile()
    K = np.diag([3., 1., 1., 0., 0.])
    for i, j in EDGES:
        r = np.eye(5)[ALLOWED.index(i)]-np.eye(5)[ALLOWED.index(j)]
        K += np.outer(r, r)
    L = np.linalg.eigvalsh(K)[-1]
    a = L-5
    c = (L-3)*a-2
    w = np.array([2, -a, -a, c, -c/(L-1)])
    close(L**3-8*L**2+13*L, 4.)
    close(K @ w, L*w)
    print(f"Preparation gap {t:.12f}  norm {L:.12f}  ratio {t/L:.12f}")
    return t, L


def restored(d, n, delta, t, L, rng):
    m = d-1
    w = offsets(d, n)
    W = comparison(d, w)
    blocks, rivals = [], []
    bottom = np.zeros((n, n, d))
    bottom[m, 0, 0] = 1
    _, r = profile()
    for x, y in np.ndindex(d, d):
        H, gates = actions(d, n, w, x, y, W)
        blocks.append(H)
        rivals.append(propagate(gates, bottom.ravel(), r)[:, None])
    common = block_diag(*blocks)
    V = block_diag(*rivals)
    base = n*n*d
    idx = np.arange(n)
    counts = np.where(idx < d, m-idx, d)[:, None]+idx[None, :]
    levels = np.tile(np.repeat(counts.ravel(), d), 8*d*d)
    critical = m*delta/t
    for f, g in [(operator(d, rng)[:, 0], operator(d, rng)[:, 0]),
                 (np.eye(d)[1], np.eye(d)[0])]:
        K = common + private(0, pin(f), base) + private(1, pin(g), base)
        close(K, K.conj().T)
        close(K*(levels[:, None]-levels[None, :]), 0.)
        # Exact sector decomposition of the finite matrix, including
        # forbidden flags and the complete source degrees of freedom.
        spectrum = []
        for count in np.unique(levels):
            keep = levels == count
            ev = np.linalg.eigvalsh(K[np.ix_(keep, keep)])
            spectrum.extend((k, count) for k in ev)
        costs, sectors = np.transpose(sorted(spectrum))
        close(costs[[0, 1, -1]], [0., t, L])
        for c in [-1., 0., L/2, L, L+1]:
            close(max(abs(costs-c)), L/2+abs(c-L/2))
        close(sectors[0], m)
        v = V @ np.kron(f, g)
        close(np.vdot(v, v), 1.)
        close(levels*v, 0.)
        close(K @ v, t*v)
        for a in [0., .5*critical, critical, 1.1*critical, 1.]:
            energies = delta*sectors + a*costs  # subtract the common baseline 2m
            close(energies[0], m*delta)
            close(min(energies[1:]), a*t)
            close(min(energies), min(m*delta, a*t))
            if a > critical:
                close(np.diff(np.sort(energies)[:2])[0], a*t-m*delta)
    print(f"d={d}  full matrix {len(common)}  threshold {critical:.9f}  "
          f"unit surplus {t-m*delta:.9f}")


def splitting(n):
    M = shape(n)
    H = M+diags([4*sin(pi/n)**2]+[0.]*(M.shape[0]-1))
    ev, V = eigsh(H, k=1, sigma=0., v0=np.ones(H.shape[0]))
    v = V[:, 0]
    assert min(v/v[0]) > 0
    close(H @ v, ev[0]*v)
    return ev[0]


def scaling(t, delta):
    print("Unit coupling, strictly positive surplus. A dash means no bank with d >= 2.")
    print("sites   splitting         ceiling   interval")
    for n in [3, 4, 5, 6, 7, 8, 9, 10, 12, 16, 24, 32, 48, 64, 96, 128]:
        u = splitting(n)
        if n == 6:
            close(delta, u)
            u = delta
            assert ceil(t/u) == 6
        d = ceil(t/u)
        for margin in [0., .01, .1]:
            ticks = ceil((t-margin)/u)
            s = t-(ticks-1)*u
            assert margin < s <= margin+u+1e-14
            assert 2*pi/(t-margin+u) <= 2*pi/(ticks*u) <= 2*pi/(t-margin)
        if n <= 24:
            interval = f"{2*pi/(d*u):.6f}" if d >= 2 else "-"
            print(f"ring {n:2} {u:.14f} {d:7}   {interval}")
        else:
            print(f"n={n:3}  d/n^4={d/n**4:.7f}  interval={2*pi/(d*u):.6f}")
    print(f"Limits d/n^4={t/(8*pi*pi):.7f}  interval={2*pi/t:.6f}  "
          f"with surplus > 0.01: {2*pi/(t-.01):.6f}")


if __name__ == "__main__":
    delta = certificate()
    close(find_levels(6, 4), delta)
    t, L = budget()
    assert ceil(t/(L*delta)) == 1 and ceil(2*t/(L*delta)) == 2
    print(f"Six ticks require norm > {5*delta*L/t:.9f}, or > {5*delta*L/(2*t):.9f} centered")
    rng = np.random.default_rng(573)
    for d in (2, 3):
        restored(d, 3, delta, t, L, rng)
    scaling(t, delta)
    print("PASS: crossover, resource calibration, six-site cutoff and sampling intervals")
