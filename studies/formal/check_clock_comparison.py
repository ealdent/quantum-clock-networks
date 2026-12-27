"""Independent checks of direction comparison and finite clock spectroscopy.

Evaluate both local cycle measurements in the laboratory. Separately solve
the six-input optimization after averaging the two unknown bases. Read the
short-calendar spectra from probabilities by a Toeplitz matrix pencil.
"""
from functools import reduce
from itertools import permutations, product
from math import cos, pi, sin, sqrt

import numpy as np

from check_clock_axes import apparatus, close, laboratory, permute, unitary


ORDERS = tuple(permutations(range(3)))
SIGNS = (1, -1)


def parity(order):
    return (-1)**sum(a > b for i, a in enumerate(order) for b in order[i+1:])


def twirl(triple):
    """Orthogonal projection onto the permutation algebra, including rank loss."""
    rho = reduce(np.kron, triple)
    basis = np.stack([permute(2, o).ravel() for o in ORDERS], axis=1)
    coeffs = np.linalg.lstsq(basis, rho.ravel(), rcond=None)[0]
    avg = (basis @ coeffs).reshape(rho.shape)
    close(avg.trace(), 1)
    assert np.linalg.eigvalsh(avg).min() >= -1e-12
    return avg


def bank(p, angle, rng):
    ports, inc, energy = apparatus(np.array([1., 0.]), 1-2*p, rng)
    start = rng.uniform(-10, 10)
    forward = [ports(start + i * angle) for i in (-1, 0, 1)]
    orders = {(s, o): [forward[i if s > 0 else 2-i] for i in o]
              for s, o in product(SIGNS, ORDERS)}
    qs = laboratory(orders.values(), energy)
    close(qs.sum(axis=1), 1)
    assert qs.min() >= -1e-12
    votes = qs[:, 2] + qs[:, 0]/2  # fair guess on the invariant sector
    c = {s: twirl([inc.T @ r @ inc for r in orders[s, ORDERS[0]]]) for s in SIGNS}
    return dict(zip(orders, votes, strict=True)), c


def comparison(p, degrees, mismatch, rng):
    angle = degrees * pi/180
    m = 2 * p*(1-p)*(1-2*p)*sin(angle)*(1-cos(angle))
    score = .5 + (2/3)*m*m
    low = .5 + (2/3)*max(1-2*mismatch, 0)*m*m
    pooled = []
    for prob in (p, 1-p):
        (a, left), (b, right) = (bank(prob, angle, rng) for _ in range(2))
        for (s, o), (t, q) in product(a, b):
            agree = a[s, o]*b[t, q] + (1-a[s, o])*(1-b[t, q])
            ok = agree if s == t else 1-agree
            close(ok, score if parity(o) == parity(q) else 1-score)
        # Project onto each independent commutant first, then optimize jointly.
        # A parity error can reverse the second triple. At a cap of 1/2 or
        # higher a fair flip erases the relation altogether.
        r = min(mismatch, .5)
        pair = {(s, t): np.kron(left[s], (1-r)*right[t]+r*right[-t])
                for s, t in product(SIGNS, repeat=2)}
        delta = sum(s*t*rho for (s, t), rho in pair.items()) / 2
        close(.5 + np.abs(np.linalg.eigvalsh(delta)).sum()/4, low)
        pooled.append((left, pair))
    # The unobserved fair mirror kills the local sign even with the grid known.
    close(sum(a[1]-a[-1] for a, _ in pooled), 0)
    close(sum(v[1, 1]-v[-1, -1] for _, v in pooled), 0)
    return m, score, low


def cycles(levels, weights, h, rng):
    """Embed in the stationary subspace spanned by |i,i> and randomize its basis."""
    d = len(levels)
    assert h > 0 and d*h <= .25 and min(levels) >= 0 and max(levels) < 2*pi
    basis = unitary(d, rng)
    origin = rng.uniform(-10, 10)
    waves = [basis @ (np.sqrt(weights) * np.exp(1j*(origin+j*h)*levels))
             for j in range(d+1)]
    # Restrict to the common total-energy subspace. The extra basis
    # change, shared by all dates, preserves every cycle expectation.
    states = [np.outer(z, z.conj()) for z in waves]
    values = []
    for k in range(d):
        p, plus, minus = laboratory([[states[0], states[1], states[k+1]]],
                                     np.full(d, 2*pi))[0]
        values.append((3*p-1)/2 + 1j * sqrt(3)*(minus-plus)/2)
    a = np.exp(1j*np.outer(np.arange(d+1)*h, levels)) @ weights
    close(values, a[1]*a[:-1]*a[1:].conj())
    return values


def recover(values, rank):
    """Frequency marching, then recover distinct occupied phases by ESPRIT."""
    a = [1, sqrt(values[0].real)]
    for value in values[1:]:
        a.append(np.conj(value / (a[1]*a[-1])))
    a = np.array(a)
    diff = np.subtract.outer(np.arange(len(a)), np.arange(len(a)))
    m = np.where(diff < 0, a[abs(diff)].conj(), a[abs(diff)])
    ev, vec = np.linalg.eigh(m)
    assert ev[-rank] > 1e-8 and np.abs(ev[:-rank]).max() < 1e-11
    space = vec[:, -rank:]
    roots = np.linalg.eigvals(np.linalg.lstsq(space[:-1], space[1:], rcond=None)[0])
    roots = roots[np.argsort(np.angle(roots))]
    design = roots[None, :]**np.arange(len(a))[:, None]
    pop = np.linalg.lstsq(design, a, rcond=None)[0]
    return roots, pop


def grid(rng):
    for levels, pop in [
        ([0., 5.], [.3, .7]),
        ([0., 2., 5.5], [.3, .5, .2]),
        ([.2, 3., 3., 6.], [.1, .1, .3, .5]),
        ([0., 1.8, 4., 6.2], [.2, .2, .3, .3]),
        ([0., 1.8, 4., 6.2], [.2, 0., .3, .5]),
    ]:
        levels, pop = np.array(levels), np.array(pop)
        h = 1/(4*len(pop))
        obs = cycles(levels, pop, h, rng)
        close(cycles(levels.max()-levels, pop, h, rng), np.conj(obs))
        x, ix = np.unique(levels, return_inverse=True)
        p = np.bincount(ix, weights=pop)
        x, p = x[p>0], p[p>0]
        z, w = recover(obs, len(x))
        e = np.angle(np.outer(z, z.conj())) @ w / h
        np.testing.assert_allclose(e, x - x @ p, atol=1e-5, rtol=0)
        np.testing.assert_allclose(w, p, atol=1e-5, rtol=0)
    # Three distinct signed offsets. The first two harmonics are real
    # by the affine interpolation identity. The third is not.
    h = 1/12
    x = np.array([.4, 1.6, 3.])
    c = np.cos(h*x)
    u = np.array([c[1]-c[2], c[2]-c[0], c[0]-c[1]]) / np.sin(h*x)
    levels = 2 + x*np.sign(u)
    pop = abs(u)/np.linalg.norm(u, 1)
    obs = cycles(levels, pop, h, rng)
    close(np.imag(obs[:2]), 0)
    assert abs(obs[2].imag) > 1e-6
    return abs(obs[2].imag)


def main():
    rng = np.random.default_rng(233)
    print("population degrees cap | mark matched guaranteed")
    rows = [((1-1/sqrt(3))/2, 120, 0), (.2, 120, .1), (.8, 120, .1),
            (.3, 50, .25), (.4, 135, .5), (.2, 120, .7), (.5, 50, 0),
            (0, 95, 0), (1, 50, 0), (.2, 0, 0), (.2, 180, 0)]
    for p, degrees, r in rows:
        result = comparison(p, degrees, r, rng)
        print(f"{p:.15f} {degrees} {r:g} |", *(f"{x:.12f}" if abs(x) > 1e-12
                                              else "0.000000000000" for x in result))
    print(f"{len(rows)*2*12**2} sign and permutation comparisons across both mirror branches.")
    print(f"{2*len(rows)} six-input trace norms after independent frame averaging.")
    value = grid(rng)
    print("Five centered spectra recovered within 0.00001 including degeneracy and an empty level.")
    print(f"Three levels with zero first mark have second mark magnitude {value:.10f}.")


if __name__ == "__main__":
    main()
