"""Access to a written difference when the same observer must conserve energy.

Optimize the unrestricted conditional tables. Compare their scores with
explicit local meters, and compute the commutator on the full two-tick
device including a nontrivial independent reference and illegal flags.
"""
from itertools import product
from math import sqrt

import numpy as np
from scipy.linalg import block_diag
from scipy.optimize import linprog

from check_clock_offset import (WORDS, actions, close, comparison, offsets,
                                operator, pin, private, propagate)


def questions(n, all_events):
    if not all_events:
        return np.eye(n)
    # Include one of each complementary pair. Both signs are imposed below.
    return np.array([(0, *x) for x in product((0, 1), repeat=n-1) if any(x)])


def score(d, b, flag, binary):
    if binary:
        return min(1., b*(1+flag))/5
    return 1/d + min(1-1/d, b*(1 if flag else 1-1/d))/5


def program(d, flag, binary, all_events):
    """Variables are the individual answer probabilities at every column."""
    n = 2 if binary else d
    z = np.eye(2*d*n).reshape(2, d, n, -1)
    cols = z.sum(axis=2).reshape(2*d, -1)
    rhs = np.ones(2*d)
    if not flag:
        cols = np.vstack([cols, (z[1]-z[0]).reshape(d*n, -1)])
        rhs = np.r_[rhs, np.zeros(d*n)]
    change = z[1, :, None]-z[0, None, :]
    eq = np.einsum("uvij,ki->kuvj", change, questions(n, all_events))
    eq = eq.reshape(-1, cols.shape[1])
    if binary:
        objective = (z[1, 0, 0]-z[1, 1, 0])/5
    else:
        i = np.arange(d)
        objective = (4*z[0, 0].mean(axis=0)+z[1, i, i].mean(axis=0))/5

    def optimum(b):
        sol = linprog(-objective, np.vstack([eq, -eq]), np.full(2*len(eq), b),
                      cols, rhs, bounds=(0., 1.), method="highs")
        assert sol.success, sol.message
        return -sol.fun
    return optimum


def construct(d, b, flag, binary):
    if binary:
        t = min(1., b*(1+flag))
        high = .5 + t*(np.arange(d) == 0) - t/2
        after = np.column_stack((high, 1-high))
    else:
        t = min(1., b/(1-1/d if flag else 1))
        after = t*np.eye(d)+(1-t)/d
    before = np.full_like(after, 1/after.shape[1]) if flag else after
    f = np.array([before, after])
    close(f.sum(axis=2), 1.)
    assert f.min() >= -1e-14
    # Total variation is the greatest event difference.
    tv = abs(f[1, :, None]-f[0, None, :]).sum(axis=2).max()/2
    assert tv <= b+1e-12
    unconditioned = (4*before[0]+after)/5
    achieved = (unconditioned[0, 0]-unconditioned[1, 0] if binary
                else np.diag(unconditioned).mean())
    close(achieved, score(d, b, flag, binary))
    return f


def trial(d):
    runs = 0
    for flag, binary, grouped in product((False, True), repeat=3):
        opt = program(d, flag, binary, grouped)
        for b in sorted({0., .1, .5, 1-1/d, .97, 1., 1.1}):
            construct(d, b, flag, binary)
            close(opt(b), score(d, b, flag, binary), 5e-10)
            runs += 1
    print(f"d={d}  {runs} programs  b=0.1  offset",
          *(f"{score(d,.1,h,False):.10f}" for h in (False, True)),
          " contrast", *(f"{score(d,.1,h,True):.10f}" for h in (False, True)))


def norm(K):
    close(K, -K.conj().T)
    return np.max(abs(np.linalg.eigvalsh(1j*K)))


def matrix(rng):
    d, n, a = 2, 3, -.7
    w = offsets(d, n)
    W = comparison(d, w)
    K, columns = [], []
    for x, y in np.ndindex(d, d):
        block, gates = actions(d, n, w, x, y, W)
        K.append(block)
        v = propagate(gates, np.kron(w[0], np.eye(d)[0]), np.ones(5)/sqrt(5))
        columns.append(v[:, None])
    G = block_diag(*K)
    V = block_diag(*columns)
    close(G @ V, 0.)
    # The extra bank label never participates in the comparison.
    levels = (np.array([1, 0, 2])[:, None]+np.arange(n)[None, :]).ravel()
    F = np.diag(np.tile(np.repeat(levels, d), 8*d*d))
    phi, psi, r = (operator(d, rng)[:, 0] for _ in range(3))
    m = n*n*d
    J = F + a*(G+private(0, pin(phi), m)+private(1, pin(psi), m))
    R = np.array([[0., -1j], [1j, .6]])
    J = np.kron(J, np.eye(2))+np.kron(np.eye(len(J)), R)
    V = np.kron(V, r[:, None])
    c = np.repeat(np.tile(np.array(WORDS)[:, 2], d*d), n*n)
    for case in range(4):
        if case == 0:
            # A reference-coupled local effect can have strict inequality.
            test = []
            for _ in range(2):
                B = operator(2*d, rng)
                test.append((B*rng.random(2*d)) @ B.conj().T)
            M = np.array(test)
        else:
            f = (rng.random((2, d)) if case == 1 else
                 construct(d, .1, case == 3, False)[:, :, 0])
            M = np.array([np.diag(np.repeat(row, 2)) for row in f])
        T = block_diag(*M[c])
        packet = np.kron(np.eye(d), r[:, None])
        response = np.array([np.diag(packet.conj().T @ B @ packet).real for B in M])
        err = norm(T @ J-J @ T)/abs(a)
        cross = abs(response[1, :, None]-response[0, None, :]).max()
        assert err >= cross-1e-11
        if case:
            close(err, cross)
        lag = np.subtract.outer(np.arange(d), np.arange(d)).ravel() % d
        close(np.diag(V.conj().T @ T @ V), (4*response[0, 0]+response[1, lag])/5)
    print(f"full dimension {len(J)}  all eight flag words  independent two-level reference")


def write_norm(d, rng):
    W = comparison(d, offsets(d, d+1))
    for _ in range(3):
        f, g = rng.random((2, d))
        before, after = (np.tile(v, (d+1)**2) for v in (f, g))
        jump = W*(after[:, None]-before[None, :])
        close(np.linalg.norm(jump, 2), abs(g[:, None]-f[None, :]).max())


if __name__ == "__main__":
    generator = np.random.default_rng(892271)
    matrix(generator)
    print("scores in pointer-only, flag-visible order")
    for ticks in (2, 3, 4, 5, 6):
        trial(ticks)
        write_norm(ticks, generator)
    print("PASS: full law, monitor tables, grouping, scores and binary contrasts")
