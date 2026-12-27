"""Order Bell stability and a family that loses interference at the boundary.

Use the actual paired lab operations on legal basis states at small sizes.
For the large-size table sum the level populations. The near-ground bound
is checked separately on random complex waves over all valid records.
"""
from math import comb, fsum, log, sqrt

import numpy as np
from check_clock_order import laboratory, split
from check_clock_token import arm_links, pairs, tag


def levels(n):
    h = np.r_[0., 1., 1+np.cumsum(1/np.arange(1, n-1, dtype=float))]
    k = np.arange(n)
    J = (k*h*h).sum()
    B = 1+comb(n, 2)
    H = h[-1]
    closed = (B-1)*H*H - (B-1.5)*H + (B+n-3)/2
    np.testing.assert_allclose([J, (k*h).sum()], [closed, (B-1)*H-(B-2)/2],
                               atol=1e-12, rtol=1e-12)
    return h, J, B


def exact(n, q):
    assert n % q != 0 and n % 2 == 0
    h, J, B = levels(n)
    vertices, edges = [], []
    for t in range(n):
        for c in range(q):
            base = len(vertices)
            edges.extend((base+i, base+j) for i, j in arm_links(n))
            edges.append((base, B*((t+1) % n*q+(c+1) % q)))
            colors = tuple((c-((t-i) % n)) % q for i in range(n))
            for a, b in pairs(n):
                row = tuple(map(int, tag(n, t, a, b)))
                vertices.append(split(row, colors))
    ix = {z: i for i, z in enumerate(vertices)}
    assert len(ix) == len(vertices) == n*q*B
    signs, swap, counts, parity = [], [], [], []
    for A, D in vertices:
        a, L, _ = laboratory(0, q, n, A)
        b, R, _ = laboratory(1, q, n, D)
        signs.append(a*b)
        swap.append(ix.get((L, R), -1))
        counts.append(sum(v != 0 for v in A[0]+D[0]))
        parity.append((len(counts)-1)//(q*B) % 2)
    left, right = np.array(edges).T

    def score(u):
        # An absent successor is orthogonal to this preparation.
        zz = np.vdot(u, signs*u).real
        xx = np.vdot(u, np.r_[u, 0][swap]).real
        e = np.linalg.norm(u[left]-u[right])**2
        return np.array([zz, xx, e])

    ground = np.ones(len(ix))/sqrt(len(ix))
    wave = h[counts]/sqrt(n*q*J)
    H = h[-1]
    energy = (2*H-1)/J
    reference = score(ground)
    before = score(wave)
    parts = [wave*(np.array(parity) == b) for b in (0, 1)]
    after = sum(map(score, parts))
    np.testing.assert_allclose(sum(v*v for v in parts), wave*wave, atol=1e-14)
    np.testing.assert_allclose(reference, [1-2/B, 1-n/B, 0], atol=1e-12)
    np.testing.assert_allclose(before, [1, 1-h.dot(h)/J, energy], atol=1e-12)
    np.testing.assert_allclose(after, [1, 0, energy], atol=1e-12)
    trace = sqrt(max(0., 1-float(ground@wave)**2))
    assert trace**2 <= 1/B+1/H**2
    tv = abs(wave**2-ground**2).sum()/2
    assert tv <= trace+1e-12

    rng = np.random.default_rng(408*n+q)
    for _ in range(16):
        u = rng.normal(size=(2, len(ix)))
        u = u[0]+1j*u[1]
        u /= np.linalg.norm(u)
        for strength in (0.0001, 0.001, 0.01, 1.):
            v = ground + strength*u
            z, x, e = score(v/np.linalg.norm(v))
            error2 = 2*(z+x-reference[0]-reference[1])**2
            assert error2 <= (32 if B*H*e <= .25 else 128)*B*H*e+1e-12
    print(f"{n:2d} {q:2d}  {energy:10.7f}   {sqrt(2)*sum(before[:2]):.7f}   "
          f"{sqrt(2)*sum(after[:2]):.7f}  {tv:.7f}")


def run():
    print(" n  q    energy      intact      copied     TV to ground")
    for n, q in ((4, 3), (6, 4), (6, 5), (8, 3), (10, 4), (12, 5), (14, 4)):
        exact(n, q)
    print("       n     B H E    n² log(n) E    intact      copied")
    for n in (16, 64, 256, 4096, 65536, 262144):
        h, J, B = levels(n)
        E = (2*h[-1]-1)/J
        S = sqrt(2)*(2-fsum(h*h)/J)
        print(f"{n:8d}   {B*h[-1]*E:.6f}   {n*n*log(n)*E:10.6f}    "
              f"{S:.7f}   {sqrt(2):.7f}")
    print("One unread bit. All snapshot probabilities agree exactly before and after.")


if __name__ == "__main__":
    run()
