"""Exact pair guessing with a per-answer conservation tolerance.

Check the entire eight-word commutator at d=2 and compute all ready
sectors separately through d=12. Compare with a one-variable minimization
at prescribed success. Probe nonsymmetric detectors with degenerate
energy references directly, retaining their full matrix blocks.
"""
from math import hypot, sqrt

import numpy as np
from scipy.linalg import block_diag
from scipy.optimize import minimize_scalar

from check_clock_offset import actions, close, comparison, offsets, operator, pin, private
from check_clock_universal import pins


def thresholds(d, a=1.):
    n = d-1
    perfect = abs(a)*sqrt(2*n)/d
    turn = perfect*hypot(n+2, n)/(n+2+(2*n+1)*n)
    return turn, perfect


def rule(d, eps, a=1.):
    """Entries are per specific guess, not the total mass at a distance."""
    n = d-1
    turn, perfect = thresholds(d, a)
    r = eps/perfect
    if eps >= perfect:
        return np.array([1., 0., 0.])
    if eps <= turn:
        x, y = r*np.array([n+2, n])/hypot(n+2, n)
        u = (1-x-(2*n+1)*y)/d**2
        return np.array([x+y+u, y+u, u])
    c = 2*n+1
    y = (c-sqrt((c*c+1)*r*r-1))/(c*c+1)
    return np.array([1-2*n*y, y, 0.])


def optimize(d, eps):
    """Bisection in the hit rate, minimizing the two squared differences.

    This does not use a transition radius, a tangent or a quadratic root.
    """
    n = d-1
    baseline = 1/d**2

    def minimum(t):
        top = (1-t)/(2*n)

        def spent(s):
            u = (1-t-2*n*s)/n**2
            return 2*n/d**2*((t-s)**2+(s-u)**2)

        best = minimize_scalar(spent, bounds=(0., top), method="bounded",
                               options={"xatol": 1e-15})
        assert best.success
        return min(spent(0.), best.fun, spent(top))

    lo, hi = baseline, 1.
    for _ in range(52):
        t = (lo+hi)/2
        if minimum(t) <= eps**2:
            lo = t
        else:
            hi = t
    return lo


def grid(d):
    labels = np.array(list(np.ndindex(d, d)))
    return (labels[:, None] != labels).sum(axis=-1)


def cost(h, f):
    return np.linalg.norm(h*(f[:, None]-f), ord=2)


def sectors(d):
    flat = np.ones(d)/sqrt(d)
    A, B = pins(flat, flat)
    distance = grid(d)
    turn, perfect = thresholds(d)
    for eps in [0., .001*turn, turn/2, turn, (perfect+turn)/2, .95*perfect, perfect, 1.2*perfect]:
        response = rule(d, eps)
        t, s, u = response
        M = response[distance]
        assert M.min() > -1e-14
        close(M.sum(axis=0), 1.)
        close(np.trace(M)/d**2, t)
        close(t, optimize(d, eps), 3e-11)
        # In each flag sector the graph, reference and free energy drop out.
        # The only possibilities here are neither ready, A, B and both.
        for H in (A, B, A+B):
            err = cost(H, M[0])
            assert err <= eps+1e-12
        close(err, perfect*hypot(t-s, s-u))
        close(err, min(perfect, eps))
    if d % 2 == 0:
        # Grouped events can have a larger norm than each separate outcome.
        parity = np.indices((d, d)).sum(axis=0).ravel() % 2
        close(cost(A+B, parity), 1.)
    if d in [2, 3, 6, 12]:
        print(f"d={d:2}  transition {turn:.10f}  success there {rule(d, turn)[0]:.10f}  "
              f"perfect {perfect:.10f}")


def whole():
    d, m, a = 2, 8, -.57
    w = offsets(d, d)
    write = comparison(d, w)
    common = block_diag(*(actions(d, d, w, x, y, write)[0] for x, y in np.ndindex(d, d)))
    free = np.diag(np.tile([.2, .4, 0., .2], 8*4).repeat(2))
    z = np.eye(d)[0]
    sharp = free+a*(common+private(0, pin(z), m)+private(1, pin(z), m))
    flat = pin(np.ones(d)/sqrt(d))
    H = free+a*(common+private(0, flat, m)+private(1, flat, m))
    for eps in [.0, .015, .12, .39, .5]:
        t = rule(d, eps, a)[grid(d)[0]].repeat(8*m)
        for J, K in [(sharp, H), (2*free-sharp, 2*free-H)]:
            close(cost(J, t), 0.)
            close(cost(K, t), min(eps, thresholds(d, a)[1]))
    print(f"physical dimension {len(H)}  all eight words  both signs of the coupling checked")


def references(d, rng):
    """A different joint effect at every source pair, fixed across the laws."""
    flat = np.ones(d)/sqrt(d)
    A, B = pins(flat, flat)
    E = np.array([-3., -3., 9.])
    ref = operator(3, rng)[:, 0]
    dist = grid(d)
    H = np.kron(A+B, np.eye(3))+np.diag(np.tile(E, d*d))
    for _ in range(4):
        M = np.zeros((d*d, d*d, 3, 3), complex)
        for j in range(d*d):
            V = operator(d*d, rng)
            M[:, j, :2, :2] = V[:, :2, None].conj()*V[:, None, :2]
            M[:, j, 2, 2] = abs(V[:, 2])**2
        close(M.sum(axis=0), np.tile(np.eye(3), (d*d, 1, 1)))
        close(M*(E[:, None]-E[None, :]), 0.)
        assert np.linalg.eigvalsh(M).min() >= -1e-12
        P = np.einsum("i,abij,j->ab", ref.conj(), M, ref).real
        close(P.sum(axis=0), 1.)
        t, s, u = [np.array([row[D == i].mean() for row, D in zip(P, dist)]) for i in range(3)]
        charge = []
        for j in range(d*d):
            T = block_diag(*M[j])
            comm = T @ H-H @ T
            v = np.kron(dist[j] == 1, ref)/sqrt(2*d-2)
            probe = comm @ v
            V = np.kron(np.eye(d*d), ref[:, None])
            out = V.conj().T @ probe
            a = out[j]
            b = out[dist[j] == 2].sum()/(d-1)
            minimum = hypot(t[j]-s[j], s[j]-u[j])*sqrt(2*d-2)/d
            close(hypot(abs(a), abs(b)), minimum)
            charge.append(np.linalg.norm(comm, ord=2))
            assert minimum <= charge[-1]+1e-11
        close(t.mean()+2*(d-1)*s.mean()+(d-1)**2*u.mean(), 1.)
        assert t.mean() <= rule(d, max(charge))[0]+1e-11


if __name__ == "__main__":
    rng = np.random.default_rng(5327)
    whole()
    for d in range(2, 13):
        sectors(d)
        if d <= 5:
            references(d, rng)
    for eps in [0., .0001, .01, .05, sqrt(185)/186, .1, .25, .5, sqrt(10)/6]:
        t, s, u = np.maximum(0., rule(6, eps))
        print(f"six ticks  error {eps:.10f}  correct {t:.10f}  one wrong {10*s:.10f}  "
              f"two wrong {25*u:.10f}")
    close(rule(6, .0001)[0], 1/36+.0001*sqrt(185)/6)
    close(rule(6, .1)[0], (6+5*sqrt(424/125))/61)
    close(rule(6, sqrt(185)/186)[0], 6/31)
    print("PASS: reference blocks, per-answer commutators, independent optimization and grouped control")
