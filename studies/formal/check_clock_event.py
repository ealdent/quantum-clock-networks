"""Binary contrasts and grouped offset recovery under one extra uniform law.

Compute singular values on complete source grids. Maximize the success
over unconstrained stochastic response tables using only coherent probe
inequalities for the upper bound. Separately check the full norms of the
proposed effects. The optimizing table in the relaxation need not itself
be a physical detector.
"""
from itertools import combinations
from math import sqrt

import numpy as np
from scipy.optimize import linprog

from check_clock_tolerance import close, cost, pins


def fee(d, k, coupling=1.):
    return 2*abs(coupling)*sqrt(k*(d-k))/d


def groups(d, k):
    for s in combinations(range(d), k):
        yield np.isin(np.arange(d), s).astype(float)


def grid(d):
    x, y = np.indices((d, d)).reshape(2, -1)
    A, B = pins(*([np.ones(d)/sqrt(d)]*2))
    return x, y, A, B


def single(d, eps):
    x, y, A, B = grid(d)
    u = (y == 0)/sqrt(d)
    v = ((x == 0)*(y == 0)*1.-(x == 1)*(y == 0))/sqrt(2)
    for a in (1., -.57):
        h = a*(A+B)
        contrast = min(1., eps*sqrt(2*d)/abs(a))
        f = .5+contrast/2*((x == 0)*1.-(x == 1))
        close(cost(h, f), abs(a)*contrast/sqrt(2*d))
        assert cost(h, f) <= eps+2e-12
        # The coherent pair of probes cancels all nuisance responses.
        weights = u*(h @ v)-(h @ u)*v
        close(weights, a*v/sqrt(d))
        close(abs(weights @ f), cost(h, f))


def all_questions(d):
    """Fix the first response to zero since complements have equal cost."""
    _, _, A, B = grid(d)
    H = A+B
    n = d*d
    best = 0.
    for start in range(0, 1 << (n-1), 256):
        a = np.arange(start, min(start+256, 1 << (n-1)))
        f = (a[:, None] >> np.arange(n)) & 1
        C = H * (f[:, :, None] - f[:, None, :])
        best = max(best, np.linalg.norm(C, ord=2, axis=(1, 2)).max())
    close(best, fee(d, d//2))
    print(f"d={d}  all {2**n} binary tables by complementation  largest error {best:.10f}")


def relaxation(d, k, eps, H, target):
    """Keep every conditional probability free, including both true labels."""
    rows, rhs = [], []
    lag = target.argmax(axis=1)
    v = np.ones(d*d)/d
    for m in groups(d, k):
        u = m[lag]-m.mean()
        u /= np.linalg.norm(u)
        # Directly evaluate <u | [diag(P m), H] | v> as a row of the LP.
        line = np.outer(u*(H @ v) - (H @ u)*v, m).ravel()
        rows.extend([line, -line])
        rhs.extend([eps, eps])
    res = linprog(-target.ravel()/d**2, A_ub=rows, b_ub=rhs,
                  A_eq=np.kron(np.eye(d*d), np.ones(d)), b_eq=np.ones(d*d),
                  bounds=(0., 1.), method="highs")
    assert res.success, res.message
    return -res.fun


def offsets(d):
    x, y, A, B = grid(d)
    lag = (x-y) % d
    target = np.eye(d)[lag]
    H = A+B
    # Every nonempty proper offset test has the claimed price. Above d=7
    # sample one question of each cardinality to limit the dense SVD work.
    for k in range(1, d):
        tests = list(groups(d, k)) if d <= 7 else [next(groups(d, k))]
        for m in tests:
            f = m[lag]
            close(cost(H, f), fee(d, k))
            close(cost(A, f), fee(d, k)/2)
            close(cost(B, f), fee(d, k)/2)
        for eps in [0., .1, .7, 1.]:
            share = min(1., eps/fee(d, k))
            answers = share*target+(1-share)/d
            close(answers.sum(axis=1), 1.)
            success = np.sum(target*answers)/d**2
            for m in tests:
                close(cost(H, answers @ m), min(eps, fee(d, k)))
            if d <= 6 and k <= d//2:
                close(relaxation(d, k, eps, H, target), success, 4e-10)
    prices = (fee(d, 1), fee(d, d//2))
    close(prices[1]**2, 1.-(d % 2)/d**2)
    s, g = [(1+(d-1)*.1/a)/d for a in prices]
    if d in [2, 3, 5, 6, 12]:
        print(f"d={d:2}  perfect single {prices[0]:.10f}  all {prices[1]:.10f}  "
              f"at error 0.1 single {s:.10f}  all {g:.10f}")
    if d == 6:
        close(s, 1/6+sqrt(5)/20)
        close(g, .25)


if __name__ == "__main__":
    for n in [2, 3, 4]:
        all_questions(n)
    for n in range(2, 13):
        offsets(n)
        for error in [0., 1e-4, .1, .25, .5, 1.]:
            single(n, error)
    print(f"six ticks  single change  error 0.0001  contrast {sqrt(12)*1e-4:.12f}")
    print("PASS: one-dial contrast, binary groups, offset norms and unconstrained-table LP")
