"""Cross-check the all-outcome stationary test using full matrices in the lab basis."""
from fractions import Fraction
from itertools import product
import numpy as np

from check_clock_pairing import dm, pinch, same
from check_clock_visibility import density


def shells(h, k):
    g = np.add.outer(h, k).ravel()
    return g, [np.flatnonzero(g == a) for a in np.unique(g)]


def curve(groups, alpha):
    return sum(len(x)*min(1,alpha*len(x)) for x in groups)/sum(map(len, groups))


def test(h, k, rng):
    assert len(set(h)) == len(h) and len(set(k)) == len(k)
    g, groups = shells(h,k)
    size = len(g)
    # Local orthonormal vectors and the matching projectors in both labs.
    local = np.zeros((size, size), complex)
    m = np.empty(size)
    for group in groups:
        n = len(group)
        phase = np.arange(n)
        local[np.ix_(group,group)] = np.exp(2j*np.pi*np.outer(phase, phase)/n)/np.sqrt(n)
        m[group] = n
    same(local.conj().T @ local, np.eye(size))
    same(local*g, g[:, None]*local)
    vectors = np.stack([np.kron(u, u.conj()) for u in local])
    same(vectors @ vectors.conj().T, np.eye(size))
    # Independently regroup the two input sources into physical labs.
    da, db = len(h),len(k)
    order = np.arange(size**2).reshape(da,da,db,db).transpose(0,2,1,3).ravel()
    def lab(x,y):
        return np.kron(x,y)[np.ix_(order,order)]
    def pure(n):
        return dm(np.eye(n).ravel()/np.sqrt(n))
    target = lab(pure(da),pure(db))
    same(target, pure(size))
    c, cg = shells(h,h)
    t, tg = shells(k,k)
    # Products of separately stationary density matrices. Include coherent degeneracies.
    def random_product():
        return lab(pinch(density(da**2,rng),c),pinch(density(db**2,rng),t))
    def vector(indices, n):
        v = np.zeros(n,complex)
        v[indices] = rng.normal(size=len(indices))+1j*rng.normal(size=len(indices))
        return dm(v/np.linalg.norm(v))
    inputs = [random_product() for _ in range(5)]
    inputs += [lab(vector(a,da**2),vector(b,db**2)) for a,b in product(cg,tg)]
    for alpha in (0., .01, .25, 1/3, .5, .91, 1.):
        weight = np.minimum(1,alpha*m)
        # Sum over all matching labels, reject all unequal labels.
        effect = (vectors.T*weight) @ vectors.conj()
        same(effect.conj().T, effect)
        same(effect, pinch(effect,np.repeat(g,size)))
        same(effect, pinch(effect,np.tile(g,size)))
        def accept(x):
            p = np.sum(x*effect.T)
            same(p.imag, 0)
            return p.real
        same(accept(target), curve(groups,alpha))
        # Concentrate on a single computational basis state for a tight false alarm.
        same(np.max(effect.diagonal()), alpha)
        assert max(accept(x) for x in inputs) <= alpha+1e-11
        # If common shifts are forgotten, the same test admits a stationary imitation.
        global_mix = pinch(target,np.add.outer(g,g).ravel())
        same(accept(global_mix), accept(target))
        # Directly check each unnormalized energy component against the diagonal
        # budget and the positivity bound on a binary effect.
        for group in groups:
            ix = group*(size+1)
            block = effect[np.ix_(ix,ix)]
            same(block.sum(),min(len(ix), alpha*len(ix)**2))
    return len(inputs)


def optimum(d):
    _, groups = shells(range(d), range(d))
    candidates = [Fraction(1, len(x)) for x in groups]
    a = max(candidates, key=lambda x:curve(groups,x)-x)
    return a, curve(groups,a)


if __name__ == "__main__":
    rng = np.random.default_rng(3699)
    cases = [([0],[0,1]), ([0,1],[0,1]), ([0,1,2],[0,1,2]),
             ([-3,2,7],[0,5]), ([0,1,4],[1,2,5]), ([0,2,5],[0,1,3,7]),
             ([0,1,2,3],[0,1,2,3])]
    n = sum(test(h,k,rng) for h,k in cases)
    print(f"{len(cases)} spectrum pairs, {n} stationary product checks at each of seven budgets.")
    print("All local measurements, target blocks, basis saturators and common-shift controls passed.")
    print("Equally spaced levels. One optimal false alarm, power and equal-prior success.")
    for d in (2,3,4,6,10,25,100):
        a,b = optimum(d)
        print(f"{d:3d} levels   {str(a):>6s}   {str(b):>9s}   {(1+b-a)/2}")
