"""Check the bounded-energy ordinary policy in BOUNDED-READOUT.md.

Compute physical four-level overlaps and unconditional densities.
Accumulate histories by current phase and parity of informative signs.
"""
from math import pi, sin, sqrt, expm1, log1p
import numpy as np
from reuse_horizon import basis, dag, prop, signs, policy


def step(positions, setting, first, th, m, ell):
    old = basis(th, 1)
    out = {}
    for (date, q), (rho, travel, cost) in positions.items():
        s = setting(q)
        new = date+s
        if abs(new) > 2*pi:
            new -= np.sign(new)*2*pi
        v = new-date
        # The basis overlaps depend on the relative sign alone.
        unitary = prop(m, ell, v)
        for r in signs:
            B = dag(unitary @ basis(th, r)) @ old
            x = B @ rho @ dag(B)
            dest = (round(new, 11), q*r if first else q)
            old_x, a, b = out.get(dest, (np.zeros_like(x), 0., 0.))
            out[dest] = (x + old_x, max(a, travel+abs(v)), max(b, cost+v*v))
    return out


def gather(positions):
    out = {}
    for (date, _), (x, travel, cost) in positions.items():
        old_x, a, b = out.get((date, 1), (np.zeros_like(x), 0., 0.))
        out[(date, 1)] = (x+old_x, max(a, travel), max(b, cost))
    return out


def run(sizes, th, m, L, gamma, read):
    detune = gamma/sqrt(L)
    ell = 2*m+1+detune
    pos = {(0., 1): (np.diag([1.+0j, 0j]), 0., 0.)}
    total = 0.
    for k in sizes:
        pairs, _ = policy(m, k, 'return')
        for s, v in pairs:
            pos = step(pos, lambda q: s, True, th, m, ell)
            pos = step(pos, lambda q: v, False, th, m, ell)
            total += abs(s)+abs(v)
        pos = step(pos, lambda q: 0 if q == 1 else pi, False, th, m, ell)
        pos = gather(pos)
        total += pi
        assert len(pos) <= 8
    rho = sum(x for x, _, _ in pos.values())
    assert abs(rho.trace()-1.) < 1.e-10
    assert max(travel for _, travel, _ in pos.values()) <= 3*total
    assert max(cost for _, _, cost in pos.values()) <= 3*total*4*pi
    rival, ref = 0., 0.
    p = sin(pi*detune)**2
    for (date, _), (x, _, _) in pos.items():
        v = 2*pi if date <= 0 else -2*pi
        assert abs(date+v) <= 2*pi+1.e-10
        B = dag(prop(m, ell, v) @ basis(th, 1)) @ basis(th, 1)
        C = dag(prop(m, ell, -v) @ basis(th, 1)) @ basis(th, 1)
        op = np.linalg.matrix_power(C @ B, read//2)
        if read % 2:
            op = B @ op
        rival += (x-op @ x @ dag(op)).trace().real
    analytic = -rho[1, 1].real*expm1(read*log1p(-p))
    assert abs(analytic-rival) < 1.e-10
    ref = -expm1(read*log1p(-sin(pi*sin(th/2)**2)**2))
    assert ell/(m+sin(th/2)**2) <= 3.
    return rho[1, 1].real, analytic-ref


def main():
    for sizes, m in [([1]*100, 32), ([2, 7, 25, 101]*6, 32),
                     ([100]*8, 52), ([1024, 1, 1, 1, 1, 1, 1], 104)]:
        K = sum(sqrt(k) for k in sizes)
        read = int(K/2)+2
        # First question, active blocks, corrections, and readout.
        L = 1 + sum(sqrt(2*k)+1 for k in sizes) + sqrt(read)
        assert read >= L/8
        for thetaK in (.1, 1.):
            at_zero, _ = run(sizes, thetaK/K, m, L, 0., read)
            pop, gap = run(sizes, thetaK/K, m, L, .05, read)
            print('pairs, M, L, K, theta*K, S² at resonance, detuned S², ordinary gap, scaled gap',
                  sum(sizes), m, *[round(x, 9) for x in (L, K, thetaK, at_zero, pop)],
                  gap, gap/(thetaK**2))
            assert pop > .8*at_zero and gap > 8.e-6*thetaK**2


if __name__ == '__main__':
    main()

