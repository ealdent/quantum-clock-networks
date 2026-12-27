"""Compare the criterion with full two-site matrices and physical binary effects."""
from itertools import product

import numpy as np

from check_clock_pairing import pair, pinch, same, state


def density(n, rng):
    v = rng.normal(size=(n, 4))+1j*rng.normal(size=(n, 4))
    r = v @ v.conj().T
    return r / np.trace(r)


def detector(h, p, q, z):
    assert h[p] == h[q]
    a = np.zeros((len(h), len(h)), complex)
    a[p, q] = z if p != q else 1
    a[q, p] = a[p, q].conjugate()
    yes = (np.eye(len(h))+a)/2
    same(pinch(yes, h), yes)
    low, high = np.linalg.eigvalsh(yes)[[0, -1]]
    assert low >= -1.e-12 and high <= 1+1.e-12
    return yes, np.eye(len(h))-yes


def inspect(levels, clocks, meters):
    # Use preparation indices for the criterion, lab indices for detection.
    a, b, c, d = map(np.asarray, levels)
    h, k = np.add.outer(a,b).ravel(), np.add.outer(c,d).ravel()
    u, v = np.add.outer(a,c).ravel(), np.add.outer(b,d).ravel()
    order = np.arange(len(u)*len(v)).reshape(*map(len,levels)).transpose(0,2,1,3).ravel()
    x, y = np.unravel_index(order, (len(h),len(k)))
    left, right = np.unravel_index(np.arange(len(order)), (len(u),len(v)))

    def arrange(s, t):
        return np.kron(s,t)[np.ix_(order,order)]

    rho = arrange(clocks,meters)
    state(rho)
    alternative = arrange(pinch(clocks,h), pinch(meters,k))
    state(alternative)
    local = (u[left,None] == u[left]) & (v[right,None] == v[right])
    same(rho*local, pinch(rho, h[x]+k[y])*local)
    eligible = [(i,j) for i,j in product(range(len(x)), repeat=2)
                if i < j and h[x[i]] != h[x[j]] and local[i,j]
                and clocks[x[i],x[j]] != 0 and meters[y[i],y[j]] != 0]
    assert bool(eligible) == bool(np.any(abs((rho-alternative)*local) > 1.e-12))
    if not eligible:
        for p,q in [(0,0), (1.3,0), (0,-1.8), (.75,.92)]:
            angle = np.add.outer(p*a, q*b).ravel()
            f = np.exp(1j*angle)
            for_source = np.outer(f, f.conj())
            same(arrange(clocks*for_source,meters)*local,
                 arrange(pinch(clocks,h)*for_source,pinch(meters,k))*local)

    for i,j in eligible:
        freq = np.pi/(h[x[i]]-h[x[j]])
        g = np.exp(1j*freq*h)
        both = arrange(clocks*np.outer(g,g.conj()),meters)
        difference = rho[i,j]-both[i,j]
        same(difference, 2*rho[i,j])
        z = difference/abs(difference)
        axes = [(z,1),(1j*z,-1j)]
        if left[i] == left[j]:
            axes = [(1,z)]
        if right[i] == right[j]:
            axes = [(z,1)]
        gaps = []
        for alpha, beta in axes:
            f = detector(u, left[i], left[j], alpha)
            k2 = detector(v, right[i], right[j], beta)
            effects = np.array([np.kron(l,r) for l in f for r in k2])
            same(effects.sum(axis=0),np.eye(len(order)))

            def signs(s):
                p = np.einsum("ij,kji->k",s,effects)
                same(p.imag,0)
                same(p.sum(),1)
                assert p.real.min() > -1.e-12
                return p.real

            gaps.append((signs(rho)-signs(both))[[0,3]].sum())
        same(np.mean(gaps), 2*abs(rho[i,j]))
        assert max(gaps)+1.e-12 >= 2*abs(rho[i,j])
    return len(eligible)


def main():
    ab = [[0,1],[0,2]]
    straight = inspect(ab+ab, pair(1),pair(1))
    crossed = inspect(ab+ab[::-1],pair(1),pair(1))
    assert (straight,crossed)==(1,0)
    # Equal total, but no matching local energy change after the swap.
    print("Clock gaps (1, 2), meter gaps (1, 2) give one local witness. Swapped gaps (2, 1) give none.")
    assert not inspect([[0,1]]*4,pair(1,True),pair(1,True))
    rng = np.random.default_rng(7777)
    counts = []
    for _ in range(72):
        levels = [rng.integers(-2, 4, n) for n in [2,3,2,3]]
        counts.append(inspect(levels,density(6,rng),density(6,rng)))
    pos = np.count_nonzero(counts)
    assert 0 < pos < len(counts)
    print(f"{len(counts)} mixed inputs with degeneracies. {pos} visible, {len(counts)-pos} stationary fits.")
    print(f"All {sum(counts)} visible entries reach the agreement bound with local binary effects.")


if __name__ == "__main__":
    main()
