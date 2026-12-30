"""Independent finite tests of HORIZON's adaptive optimum on one continuous orbit.
No SDP solver needed. Work with sparse blocks and a spectral Fourier transform.
"""
from itertools import product
from math import comb, sqrt
import numpy as np


def overlap(m, n):
    """n is the number of tests before the last one."""
    if m <= n:
        return 1.
    return sum(sqrt(comb(n, k)*comb(n, m-k)) for k in range(m-n, n+1))/2**n


def setup(m, n):
    assert n <= m <= 2*n and m >= 2
    perfect = m == n
    size = 2**n
    width = size if perfect else 2*size
    labels = [1 << j for j in range(n)]+([size-1] if perfect else list(range(size, width)))
    assert len(labels) == len(set(labels))
    weight = np.array([k.bit_count() for k in range(size)])
    levels = np.ones(width, dtype=int)
    levels[:size] = np.minimum(weight, m+1-weight)
    sign = np.where(2*weight <= m, 1., -1.)
    ops = []
    for j in range(n):
        flip = np.arange(width)
        flip[:size] ^= 1 << j
        a = np.eye(width)[flip]
        b = a.copy()
        b[:size, :size] *= sign[:, None]*sign[None, :]
        ops.append((a, b))
    if perfect:
        a = np.eye(size)[::-1]
        b = a.copy()
        b[2*weight == m] *= -1
        ops.append((a, b))
    else:
        for h in range(size):
            # h_i = -1 on the set bits of h.
            z = np.array([(-1)**((k & h).bit_count()) for k in range(size)])
            block = []
            for i in range(m-n, n+1):
                w = np.zeros(width)
                w[:size] = z*(weight == i)/sqrt(comb(n, i))
                block.append(w)
            a = np.eye(width)
            a[[0, size+h]] = a[[size+h, 0]]
            for i in range(len(block)//2):
                u = block[i]-block[-i-1]
                a -= np.outer(u, u)
            b = a.copy()
            if m % 2 == 0:
                v = block[len(block)//2]
                b -= 2*np.outer(v, v)
            ops.append((a, b))
    for q, (a, b) in zip(labels, ops):
        for x in (a, b):
            assert np.allclose(x.T, x) and np.allclose(x@x, np.eye(width))
            assert np.allclose(x[0], np.eye(width)[q])
            assert np.allclose(x[abs(levels[:, None]-levels[None, :]) > 1], 0)
        assert np.allclose((a-b)[levels[:, None]+levels[None, :] < m], 0)
    return labels, levels, ops


def dates(k):
    # Greedy distinct positive differences, then double the range to prevent wrap.
    a, dif = [0], set()
    while len(a) < k:
        v = a[-1]+1
        while any(v-x in dif for x in a):
            v += 1
        dif.update(v-x for x in a)
        a.append(v)
    q = 2*a[-1]+1
    assert len({(i-j) % q for i in a for j in a if i != j}) == k*(k-1)
    return a, q


class Clock:
    def __init__(self, m, n, prepare=setup, reached=lambda j: (1 << j)-1):
        self.m, self.n = m, n
        labels, lev, ops = prepare(m, n)
        self.t, self.q = t, q = dates(len(labels))
        # Encode the common tags. All the other active vectors have private registers.
        slots = {x: (0, s) for x, s in zip(labels, t)}
        levels = [1]
        for x in range(1, len(lev)):
            if x not in slots:
                slots[x] = (len(levels), 0)
                levels.append(lev[x])
        self.blocks, used, trace = [], {0, 1}, np.zeros(2)
        for s, k, ab in zip(t, labels, ops):
            rest = [x for x in range(1, len(lev)) if x != k]
            site = np.array([1+slots[x][0]*q+((slots[x][1]-s) % q) for x in rest])
            assert len(site) == len(set(site)) and not used.intersection(site)
            used.update(site)
            cut = [a[np.ix_(rest, rest)] for a in ab]
            trace += [np.trace(w) for w in cut]
            self.blocks.append((site, cut))
        delta = round((trace[0]-trace[1])/2)
        if delta:
            assert abs(delta) <= q
            sites = 1+q*len(levels)+np.arange(abs(delta))
            levels.append((m+1)//2)
            self.blocks.append((sites, [-np.sign(delta)*np.eye(abs(delta)), np.sign(delta)*np.eye(abs(delta))]))
            trace += [-delta, delta]
            used.update(sites)
        self.levels = np.array(levels)
        self.mixing = [np.where(self.levels == k)[0] for k in sorted(set(levels))]
        self.d = 1+len(levels)*q
        ranks = (self.d+trace+(self.d-len(used)))/2
        assert np.allclose(ranks, round(ranks[0]))
        self.rank = round(ranks[0])
        # Angular frequencies are 2 pi times all these distinct positive lifts.
        self.freq = (np.arange(1, 1+len(levels))[:, None]+np.arange(q)/q)
        assert len(set(self.freq.ravel())) == self.d-1 and self.freq.min() > 0
        self.g = np.zeros(self.d, dtype=complex)
        self.g[0] = 1
        # Incoming vectors have nonzero coefficients on every eigenline of their level.
        for j in range(1, (m+1)//2+1):
            r, s = slots[reached(j)]
            assert self.levels[r] == j
            e = np.zeros_like(self.freq)
            e[r, s] = 1
            u = self.spectral(e)
            assert np.all(abs(u[self.levels == j]) > 1e-9)
            assert np.allclose(u[self.levels != j], 0)

    def spectral(self, y):
        u = np.fft.fft(y, axis=1, norm="ortho")
        for block in self.mixing:
            u[block] = np.fft.fft(u[block], axis=0, norm="ortho")
        return u

    def move(self, x, t):
        u = self.spectral(x[1:].reshape(self.freq.shape))
        u *= np.exp(-2j*np.pi*t*self.freq)
        for block in self.mixing:
            u[block] = np.fft.ifft(u[block], axis=0, norm="ortho")
        return np.r_[x[0], np.fft.ifft(u, axis=1, norm="ortho").ravel()]

    def seed(self, x, b):
        y = x.copy()
        y[0], y[1] = x[1], x[0]
        for site, cut in self.blocks:
            y[site] = cut[b]@x[site]
        return y

    def reflect(self, x, b, t):
        return self.move(self.seed(self.move(x, -t), b), t)

    def answer(self, x, b, t, bit):
        return (x + (-1)**bit*self.reflect(x, b, t))/2

    def test(self, rng):
        z = rng.normal(size=self.d)+1j*rng.normal(size=self.d)
        assert np.allclose(self.move(z, 1)[1:].reshape(self.freq.shape),
                           np.roll(z[1:].reshape(self.freq.shape), 1, axis=1))
        for b in (0, 1):
            assert np.allclose(self.seed(self.seed(z, b), b), z)
            assert np.allclose(self.move(self.move(z, .137), .57), self.move(z, .707))
        e = 0.
        for _ in range(34):
            x = y = self.g
            for t in rng.uniform(-1.5, self.q, self.m):
                x, y = self.reflect(x, 0, t), self.reflect(y, 1, t)
                e = max(e, abs(x[0]-y[0]))
        assert e < 3e-10
        tv = 0.
        for bits in product([0, 1], repeat=self.n):
            h = sum(v << j for j, v in enumerate(bits))
            p = []
            for b in (0, 1):
                x = self.g
                for t, bit in zip(self.t, bits):
                    x = self.answer(x, b, t, bit)
                assert abs(np.vdot(x, x)-.5**self.n) < 3e-11
                s = self.t[self.n+(0 if self.n == self.m else h)]
                y = self.answer(x, b, s, 0)
                p.append(np.vdot(y, y).real)
            tv += abs(p[0]-p[1])
            assert abs(abs(p[0]-p[1])*2**self.n-overlap(self.m, self.n)) < 2e-9
        print(f"m={self.m} L={self.n+1} dim={self.d} rank={self.rank} TV={tv:.10f} off-grid err={e:.2g}")
        assert abs(tv-overlap(self.m, self.n)) < 3e-10


def main():
    rng = np.random.default_rng(22512)
    for n in range(1, 5):
        for m in range(max(n, 2), 2*n+1):
            Clock(m, n).test(rng)
    print("PASS one common spectrum, equal rank, cyclic coverage, off-grid words, feedback and transcript TV")


if __name__ == "__main__":
    main()
