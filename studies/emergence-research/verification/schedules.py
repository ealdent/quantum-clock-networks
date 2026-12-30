"""Tests of the feedback construction, the equality conditions and the slack identity.
All signs are encoded by bits, with bit 0 = +1. The earliest slot has weight 1.
"""
from itertools import product, combinations
from math import comb, sqrt
import numpy as np
from horizon import Clock, overlap, setup


def distributed(m, n):
    j = m - n
    assert 0 < j < n
    reps = 2**(n-2)
    width = 2*reps+n*reps+2
    labels = [1 << a for a in range(n-1)] + list(range(2*reps, 3*reps)) + [width-2, width-1]
    degree = np.r_[[s.bit_count() for s in range(2*reps)],
                   np.repeat(np.arange(1, n+1), reps), 1, 1]
    lev = np.minimum(degree, m+1-degree)
    alt = np.where(2*degree <= m, 1., -1.)
    eye = np.eye(width)
    a = np.zeros((n+1, reps, width))
    b = np.zeros_like(a)
    for r in range(reps):
        for s in range(2*reps):
            i = s.bit_count()
            a[i, r, s] = (-1)**((s & (2*r)).bit_count())/sqrt(comb(n-1, i))
    for i in range(1, n+1):
        gram = np.eye(reps)
        if i >= j:
            gram = ((i-j) * (a[m-i] @ a[m-i].T) + j*gram)/i
        b[i, :, (i+1)*reps:(i+2)*reps] = np.linalg.cholesky(gram)
    # The tags at degree 1 have their own orthogonal slots.
    assert np.allclose(b[1], eye[2*reps:3*reps])
    ops = []

    def add(x):
        ops.append((x, x*alt[:, None]*alt[None, :]))

    for mask in labels[:n-1]:
        p = np.arange(width)
        p[:2*reps] ^= mask
        add(eye[p])
    for r in range(reps):
        diff = a[:n, r]-b[1:, r]
        add(eye - diff.T@diff)
    for bit in range(2):
        c = [sqrt((n-i)/n)*a[i] + (-1)**bit*sqrt(i/n)*b[i] for i in range(n+1)]
        x = eye.copy()
        x[[0, labels[-2+bit]]] = x[[labels[-2+bit], 0]]
        for i in range(j, (m+1)//2):
            g = c[i]@c[i].T
            assert np.allclose(g, c[m-i]@c[m-i].T)
            diff = c[i] - c[m-i]
            x -= diff.T@np.linalg.solve(g, diff)
        y = x.copy()
        if m % 2 == 0:
            v = c[m//2]
            y -= 2*v.T@np.linalg.solve(v@v.T, v)
        ops.append((x, y))
    for slot, (x, y) in zip(labels, ops):
        for mat in (x, y):
            assert np.allclose(mat.T, mat) and np.allclose(mat@mat, eye)
            assert np.allclose(mat[0], eye[slot])
            assert np.allclose(mat[np.abs(lev[:, None]-lev[None, :]) > 1], 0)
        assert np.allclose((x-y)[lev[:, None]+lev[None, :] < m], 0)
    return labels, lev, ops


def schedule(n, bits, kind):
    # Representative up to a common reversal of the input signs.
    u = sum((bits[k]^bits[0]) << (k-1) for k in range(1, n))
    if kind == "early":
        return tuple(range(n-1)) + (n-1 + u % (1 << (n-2)), n-1+(1 << (n-2))+(bits[0]^bits[-1]))
    return tuple(range(n)) + (n+2*u,)


def check(m, n, kind, rng, cyclic):
    prep = distributed if kind == "early" else setup
    _, lev, ops = prep(m, n)
    def reached(k):
        return (n+1)*2**(n-2) if k == n and kind == 'early' else (1 << k)-1
    clk = Clock(m, n, prep, reached) if cyclic else None
    err = 0.
    if cyclic:
        for _ in range(14):
            u = v = clk.g
            for t in rng.uniform(-4., clk.q, m):
                u, v = clk.reflect(u, 0, t), clk.reflect(v, 1, t)
                err = max(err, abs(u[0]-v[0]))
        assert err < 2e-9
    j = m-n
    B = overlap(m, n)
    p = np.array([comb(n, i)/2**n for i in range(n+1)])
    w = np.sqrt(p[j:]/p[:j-1:-1])
    dw = -np.diff(np.r_[w, 0.])
    assert np.min(dw) > 0.
    paths = {}
    cases = ("optimal", "merge", "random")
    for case in cases:
        D = gap = tv = mean_e = 0.
        for bits in product((0, 1), repeat=n):
            slots = schedule(n, bits, kind)
            if case == "optimal":
                paths.setdefault(slots, []).append(bits)
            if case == "merge":
                slots = slots[:-1]+(len(ops)-1,)
            if case == "random":
                # Prefix-consistent adaptive policy, including repeated settings.
                slots = tuple((i+2*sum(bits[:i])) % len(ops) for i in range(n+1))
            t = (-1)**(m*bits[0]) if case != "random" else rng.choice([-1, 1])
            constant = case == "random" and rng.random() < .4
            vals = []
            for b in (0, 1):
                # Expand polynomials and also evaluate the actual sequential probabilities.
                x = np.zeros((n+1, len(lev)))
                x[0, 0] = 1
                y = x[0].copy()
                if cyclic and case == "optimal":
                    z = clk.g
                for l, bit in zip(slots[:-1], bits):
                    mat = (-1)**bit*ops[l][b]
                    x[1:] += x[:-1]@mat.T
                    y = (y+mat@y)/2
                    if cyclic and case == "optimal":
                        z = clk.answer(z, b, clk.t[l], bit)
                assert np.allclose(y, x.sum(axis=0)/2**n)
                mat = ops[slots[-1]][b]
                ans = (y+mat@y)/2
                vals.append(np.array([ans@ans, y@y-ans@ans]))
                if case == "optimal":
                    assert abs(y@y-2.**(-n)) < 5e-12
                    assert np.allclose((x[j:]@x[j:].T), np.diag(p[j:]*2**n))
                    if cyclic:
                        out = clk.answer(z, b, clk.t[slots[-1]], 0)
                        assert abs(np.vdot(out, out)-ans@ans) < 2e-10
                tail = x[:j-1:-1] if constant else x[:j-1:-1]@mat.T
                d = x[j:]/w[:, None] - t*(-1)**b*tail
                gap += dw @ np.sum(np.cumsum(d, axis=0)**2, axis=1)/(2*4**n)
                mean_e += np.sum((w[:2, None]*d[:2])**2)/(2*2**n)
            diff = vals[0]-vals[1]
            tv += np.abs(diff).sum()/2
            D += t*(diff[0]+(1 if constant else -1)*diff[1])/2
        K = 4*2**n*(w[0]**2/dw[0]+w[1]**2*(1/dw[0]+1/dw[1]))
        assert abs(gap-2*(B-D)) < 1e-10 and tv <= B+1e-10
        assert mean_e <= K*(B-D+1e-10)
        if case == "optimal":
            assert abs(B-D) < 1e-10 and abs(tv-B) < 1e-10 and mean_e < 1e-20
        elif case == "merge":
            assert tv < B-1e-8
    assert len(paths) == 2**(n-1)
    for h, g in paths.values():
        assert all(i != k for i, k in zip(h, g))
    assert len({s[-1] for s in paths}) == (2 if kind == "early" else 2**(n-1))
    return (clk.d, err) if cyclic else (0, 0.)


def counts(nmax):
    for n in range(2, nmax+1):
        for j in range(1, n):
            a = comb(n-2, j-1)
            # Krawtchouk sum. Relabel slots so the two histories differ at the first r.
            for r in range(1, n):
                s = sum((-1)**k*comb(r, k)*comb(n-r, j-k) for k in range(j+1))
                assert abs(s) <= comb(n, j)-2*a
            if n < 10:
                basis = list(combinations(range(n), j))
                assert sum(1 for t in basis if 0 in t and 1 not in t) == a


if __name__ == "__main__":
    rng = np.random.default_rng(83391)
    counts(42)
    output = [check(m, n, kind, rng, kind == "early" and n <= 4)
              for n in range(2, 6) for m in range(n+1, 2*n)
              for kind in ("early", "late")]
    print("PASS", len(output), "policies + merged and random controls, SOS and optimal counts")
    print("Cyclic distributed examples", sum(d > 0 for d, _ in output),
          "max dimension", max(d for d, _ in output),
          "off-grid error", max(e for _, e in output))

