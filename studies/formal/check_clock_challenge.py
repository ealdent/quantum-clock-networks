"""Energy-shift product, operational tickets and a reference-free baseline.

The grid checks use exact fractions. The quantum checks diagonalize the
six five-word blocks numerically and use their actual lamp eigenvectors.
"""
from fractions import Fraction as Q
from itertools import product
from math import exp, log, prod

import numpy as np

from check_clock_offset import ALLOWED, close
from check_clock_spectrum import F, flag_block
from check_clock_storage import clock


def variation(p, j):
    """First coordinate is a coset label, remaining ones are shift coordinates."""
    def move(x, m):
        return x[:j] + (x[j]+m,) + x[j+1:]
    return sum(abs(p.get(x, Q())-p.get(move(x, -1), Q()))
               for x in set(p) | {move(z, 1) for z in p}) / 2


def classical(sides, irregular):
    raw = {}
    for x in product(range(1+irregular), *(range(n) for n in sides)):
        raw[x] = (sum(i*i*(j+1) for j, i in enumerate(x))+x[-1]+1) % 5 if irregular else 1
    p = {x: Q(w, sum(raw.values())) for x, w in raw.items() if w}
    bounds = []
    for j in range(1, 1+len(sides)):
        ratios = {}
        tails = {}
        for x in p:
            parent = {y: w for y, w in p.items() if x[:j] == y[:j]}
            z = sum(parent.values())
            child = sum(w for y, w in parent.items() if x[j] == y[j])
            tail = sum(w for y, w in parent.items() if x[j] <= y[j])
            after = sum(w for y, w in parent.items() if x[j] < y[j])
            assert tail-after == child
            ratios[x] = child / z
            tails[x] = tail / z
            assert 0 < ratios[x] <= tails[x] <= 1
        tv = variation(p, j)
        assert sum(w*ratios[x] for x, w in p.items()) <= tv
        if not irregular:
            assert tv == Q(1, sides[j-1])
        bounds.append(tv)
    scaled = len(p)*prod(bounds)
    typical = exp(sum(float(w)*log(w) for w in p.values()))
    assert 1/len(p) <= typical+1e-12 and typical <= float(prod(bounds))+1e-12
    assert scaled >= 1 and (irregular or scaled == 1)
    print(f"{'mixed' if irregular else 'box':6}  {str(sides):12}  {len(p):3} energies"
          f"   D product(TV) {float(scaled):.6f}")


def tickets():
    """Reconstruct normalized inputs in each block. The ticket is hidden."""
    lamp = np.diag([0., 0., 0., 0., 1.])
    charges, samples, dephased, optimal = [], [], 0., 0.
    groups = [(0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1)]
    for j, costs in enumerate(groups):
        H = flag_block(*costs)[np.ix_(ALLOWED, ALLOWED)]
        levels, V = np.linalg.eigh(H)
        active = [abs(levels-x).argmin() for x in np.sort(np.roots(F[5+j]))]
        anchor = 0 if j == 0 else active.pop()
        assert min(abs(levels[i]-levels[k]) for i in active+[anchor] for k in range(5)
                   if k != i) > 1e-8
        pool = np.zeros((2, 5))
        E = V.T @ lamp @ V
        for i in active:
            charges.append(abs(E[i, anchor])/2)
            for idx in (i, anchor):
                u = V[:, idx]
                for yes, piece in enumerate((u-lamp@u, lamp@u)):
                    mass = piece@piece
                    assert mass > 0
                    v = piece / np.sqrt(mass)
                    close(v@v, 1.)
                    close(lamp@v, yes*v)
                    samples.append(mass/36)
                    pool[yes] += (V.T @ v)**2 * samples[-1]
        # The fixed pinched lamp and the best binary choice at each energy.
        dephased += pool[0] @ E.diagonal() + pool[1] @ (1-E.diagonal())
        optimal += np.minimum(*pool).sum()
    assert len(samples) == 72 and len(charges) == 18
    close(sum(samples), 1.)
    close(charges, [element/2 for _, _, _, element in clock()])
    assert 0 < optimal <= dephased and prod(charges) <= optimal**9
    print(f"Ticket count {len(samples)}   total {sum(samples):.8f}   smallest weight {min(samples):.9f}")
    print(f"Product cost c {prod(charges):.9e}   c^(1/9) {prod(charges)**(1/9):.9f}")
    print(f"Pinched lamp error {dephased:.9f}   best block and energy rule {optimal:.9f}")
    return prod(charges)


def mixtures(c):
    sizes = [1., 3., 12., 150.]
    floor = [(c/d)**(1/9) for d in sizes]
    for i in range(101):
        a = i/100
        p = [a*.7, a*.3, (1-a)*.25, (1-a)*.75]
        d = sum(u*v for u, v in zip(sizes, p))
        err = sum(u*v for u, v in zip(floor, p))
        assert d*err**9 >= c*(1-1e-12)
    print("101 mixtures of four lower bounds checked")


if __name__ == "__main__":
    for dims in [(1,), (2, 5), (3, 4, 5), (2, 3, 3, 2)]:
        for mixed in [False, True]:
            classical(dims, mixed)
    # The independent-direction hypothesis is essential.
    duplicate = {(0, k): Q(1, 7) for k in range(7)}
    assert len(duplicate)*variation(duplicate, 1)**2 == Q(1, 7)
    print("Duplicate shift, excluded case   D product(TV) = 1/7")
    mixtures(tickets())
