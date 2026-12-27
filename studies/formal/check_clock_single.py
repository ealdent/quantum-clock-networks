"""Optimize coherent combinations of the two middle shifts numerically.

Normalize the squared coefficient sum to one. The trace of the
successful Choi matrix is then constant, so maximize acceptance
by minimizing the largest eigenvalue of K* K. Keep the whole matrix.
"""
import numpy as np
from scipy.optimize import brentq

from check_clock_cloning import close, filters, phase
from check_clock_triple import parameters


def trial(d, a):
    ops, full = filters(d, a)
    _, s, t, _ = parameters(d, a)
    q = np.arange(d)
    m = np.maximum(q, d-q)
    w = 1/(d+a*(d-m))
    budget = w@w
    goal = (m@(w*w))/(d*budget)
    if d % 2:
        close(goal, full)
        mixtures = [(1, 0)]
    else:
        assert goal < full
        # Fix phase on one coefficient. Every nontrivial combination
        # below must have strictly lower success after normalization.
        mixtures = [(np.sqrt(x), np.exp(1j*angle)*np.sqrt(1-x))
                    for x in np.linspace(0, 1, 17)
                    for angle in (0, np.pi/2, np.pi, np.sqrt(5))]
    for c0, c1 in mixtures:
        K = c0*ops[0]+c1*ops[1]
        effect = K.conj().T@K
        radius = np.linalg.eigvalsh(effect)[-1]
        acceptance = np.trace(effect).real/(d*radius)
        if c0 != 0 and c1 != 0:
            assert acceptance < goal-1e-9
        else:
            close(acceptance, goal)
        # The success-weighted scores are ratios of sums. A coherent
        # combination may have a phase-dependent probability of success.
        p, f, g = 0., 0., 0.
        for angle in 2*np.pi*np.arange(3*d-2)/(3*d-2):
            u = phase(d, angle)
            out = (K@u).reshape(d, d)/np.sqrt(radius)
            p += np.vdot(out, out).real
            f += np.linalg.norm(u.conj()@out)**2
            g += abs(u.conj()@out@u.conj())**2
        close([p/(3*d-2), f/p, g/p], [acceptance, s, t])
    return len(mixtures), goal, full


def main():
    checked = 0
    for d in range(2, 11):
        a = brentq(lambda x: parameters(d, x)[1]-.99, 0., 100.)
        for b in (0., 1., 25., a):
            count, p, full = trial(d, b)
            checked += count
            if d == 6 and b == 0:
                close([p, full], [.75, 9/11])
        print(f"d {d:2d}   S=.99   single {p:.9f}   unrestricted {full:.9f}")
        if d == 6:
            assert .9866727313 < p < .9866727315
            assert .0015196543 < full-p < .0015196546
    print(f"{checked} comparisons with exact phase quadrature")


if __name__ == "__main__":
    main()
