"""Stationary six-level example in SYMMETRY. Compare a direct six-dimensional
calculation with the phase formula. No ancilla or random tilt is used in the
direct calculation. The mixed state is represented by its two weighted columns.
"""
from itertools import product
from math import cos, sqrt

import numpy as np
from numpy.linalg import norm
from scipy.linalg import block_diag

from feedback import moment, projector as five, W as frame5, date as date5

# Basis A0,D0; A0,D1; A1,D0; A1,D1; b+; b-.
ident = np.eye(6)
upper = [0, 1, 4]
lower = [2, 3, 5]
D = np.diag([1, 1j, 1])
T = np.zeros((6, 6), dtype=complex)
T[np.ix_(lower, upper)] = T[np.ix_(upper, lower)] = D
other = D@frame5[upper, :3].conj()
F = np.zeros((6, 6), dtype=complex)
F[upper, :3], F[lower, 3:] = frame5[upper, :3], other
g, h = F[:, 0], F[:, 3]
mixed = F[:, [0, 3]]/sqrt(2)
spectrum = np.sqrt([0, 2, 3])
energies = np.r_[spectrum, sqrt(7)-spectrum]
H = (F*energies)@F.conj().T
assert norm(F.conj().T@F-ident) < 1e-14 and norm(T@T.conj()-ident) == 0
assert norm(T@H.conj()@T.conj().T+H-sqrt(7)*ident) < 1e-14
assert norm(T@g.conj()-h) < 1e-14


def setting(a, phases):
    u = (F*phases)@F.conj().T
    return u@block_diag(five(a), 0)@u.conj().T


def actual(a, t):
    # Factor the common phase before rounding the reflected frequencies.
    high = np.exp(-1j*t*spectrum)
    return setting(a, np.r_[high, np.exp(-1j*t*sqrt(7))*high.conj()])


def target(a, phi, xi=0):
    phases = np.array([1, -1, -1]) if xi else np.ones(3)
    return setting(a, np.r_[phases, (xi or 1)*np.exp(1j*phi)*phases])


def source(r):
    return mixed*np.sqrt([1+r, 1-r])


def score(a, blocks, r):
    y = target(a, 0)@source(r)
    assert abs(norm(y)**2-.25) < 1e-14
    states = [(y, 0., 1)]
    for k in blocks:
        new = []
        for x, phi, start in states:
            paths = [(x, start)]
            for _ in range(k):
                phi += .5*start/sqrt(k)
                p = target(a, phi)
                paths = [(q@r, sign) for r, _ in paths for q, sign in [(p, 1), (ident-p, -1)]]
            new.extend((r, phi, last) for r, last in paths)
        states = new
    value = total = 0.
    for r, phi, eta in states:
        for xi in [1, -1]:
            u = target(a, phi, xi)@r
            yes, no = norm(u)**2, norm(r-u)**2
            value += eta*xi*(yes-no)/2
            total += (yes+no)/2
    assert abs(total-.25) < 1e-13
    return value


def real_type(ops):
    """Kernel dimension for M conjugate(P)=P M, using column-major vec."""
    i = np.eye(len(ops[0]))
    sv = np.linalg.svd(np.vstack([np.kron(p.conj().T, i)-np.kron(i, p)
                                  for p in ops]), compute_uv=False)
    return np.count_nonzero(sv < 1e-10), sv[-2:]


def laws(ops, state):
    f = np.stack([*ops, *(ident-p for p in ops), ident])
    z = f@state
    for _ in range(2):
        z = f.reshape((len(f),)+(1,)*(z.ndim-2)+(6, 6))@z[None]
    return (abs(z)**2).sum(axis=(-1, -2))


def experiment():
    dates = np.random.default_rng(186).uniform(-500, 500, 15)
    ref = [actual(0, t) for t in dates]
    r, sv = real_type(ref)
    rr, ss = real_type([date5(0, t, False) for t in dates])
    assert (r, rr) == (1, 0)
    print("intertwiner kernel 6d, 5d", r, rr, "smallest singular values", sv, ss)
    v = np.column_stack([g, *(p@g for p in ref)])
    a = np.linalg.svd(np.vstack((v.real, v.imag)), compute_uv=False)
    assert a[10] > .02 and a[11] < 1e-13
    assert np.min(abs(F.conj().T@actual(0, 0)@g)) > .01
    print("rank 11, last nonzero singular value", a[10])
    base = laws(ref, g[:, None])
    assert np.max(abs(base-laws(ref, mixed))) < 1e-14
    for angle in [.1, .03, .01, .003]:
        ops = [actual(angle, t) for t in dates]
        opp = [actual(-angle, t) for t in dates]
        current = laws(ops, mixed)
        err = np.max(abs(base-current))/angle**2
        assert .005 < err < 6
        assert np.max(abs(current-laws(opp, mixed))) < 1e-14
        assert max(norm(T@p.conj()@T.conj().T-q) for p, q in zip(ops, opp)) < 1e-12
        print("actual calibration", angle, base.size, "max error / angle^2", err)
    errors = []
    for blocks, angle in product([[1], [1, 1], [3], [2, 3, 1], [1]*7, [6, 2], [9]],
                                 [0, .001, .01, .09, -.17, .25]):
        m = np.prod([moment(angle, k) for k in blocks])
        for r in [-1., -.37, 0., .05, .83, 1.]:
            predicted = cos(angle)**2/16*(1-m.real-r*m.imag)
            errors.append(abs(predicted-score(angle, blocks, r)))
    print("six-level trees", len(errors), "largest absolute residual", max(errors))
    assert max(errors) < 5e-14
    ratios = []
    for eps, r, n in product([.03, .001, .0001], [0., .01, .1, .6, 1.], [4, 32, 512, 4096]):
        tau = eps/(r+sqrt(eps))
        for blocks in [[n], [n//4]*4, [1]*n]:
            L = sum(sqrt(k) for k in blocks)
            a = min(tau/4, .25/L)
            assert 6*a*a+3*r*a <= eps
            phase = np.prod([moment(a, k) for k in blocks])
            value = cos(a)**2/16*(1-phase.real+r*phase.imag)
            ratios.append(value/min(1., eps*L+tau*tau*L*L))
    assert min(ratios) > 1.e-5
    print('normalized score shifts', len(ratios), min(ratios), max(ratios))


if __name__ == "__main__":
    experiment()

