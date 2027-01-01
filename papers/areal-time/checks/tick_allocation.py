"""Tests of the two-resource comparison at fixed tick tolerance.

These use only the limiting angular experiment. A stationary point of
a squared-cost problem need not be a global root-cost optimum. None of
the tests assumes that implication.
"""
from math import acos, asin, cos, pi, sin, sqrt

import numpy as np

from angular_law import angles, modes, root, toeplitz
from long_grid import formula
from ticks import profile, success


def zero_contact(q, a, c):
    """Maximize a cos U+c F(U) using the contact slope 2cY=a."""
    left, right = 0., pi*q/(2*(q+1))
    for _ in range(55):
        b = (left+right)/2
        if 2*c*profile(q, b)[-1] > a:
            left = b
        else:
            right = b
    diff, z, _, _, y = profile(q, (left+right)/2)
    u0 = 2*asin(diff/2)
    assert abs(2*c*y-a) < 2.e-10*max(1., a)
    return u0, z


def stationary(q, m, phi, k, weight):
    # The cost is theta^2/2+k(1-cos alpha). The optimal output
    # polynomial at success one is different from the vector for a
    # finite accuracy multiplier.
    angle = angles(abs(phi), k)*np.sign(phi)
    delta = phi-angle
    g = .5*delta**2+2*k*np.sin(angle/2)**2
    if weight == 0.:
        _, vectors = np.linalg.eigh(toeplitz(m, g))
        vec = m @ vectors[:, 0]/sqrt(len(phi))
        z = 1.
    else:
        lam, vec = root(m, weight*g)
        z = np.linalg.norm(m.T.conj() @ vec)**2/len(phi)
        assert abs(z-weight*(abs(vec)**2 @ g)-lam) < 4.e-11
    prob = abs(vec)**2
    u = prob @ np.cos(angle)
    dist = sqrt(prob @ delta**2)
    a = k/dist
    speed = acos(u)
    assert np.max(abs(delta-k*np.sin(angle))) < 2.e-12
    assert abs(a*a*(prob @ np.sin(angle)**2)-1) < 4.e-11
    strict = a*sin(speed)-1
    assert strict > 0
    # Squared slack equals a^2 times the nonzero cosine variance.
    assert abs(strict*(2+strict)-a*a*(prob @ (np.cos(angle)-u)**2)) < 3.e-10
    assert z <= success(q, speed+dist)+2.e-11
    return u, dist, a, z


def compare():
    phi = (np.arange(4096)+.5)*2*pi/4096-pi
    for q in (1, 2, 3, 5, 9):
        m = modes(q, phi)
        min_slack, previous = np.inf, np.inf
        for k in (.08, .39, .82, 1.3, 2.5, 5., 10.):
            u, d, a, _ = stationary(q, m, phi, k, 0.)
            if q == 1:
                r0, v0 = formula(k)
                assert abs(u-r0) < 3.e-7 and abs(d*d-v0) < 2.e-6
            # Move from high to low speed along the squared-cost curve.
            # Check that the same sign of the slope holds on this branch.
            assert d+acos(u) > pi/(q+1)
            assert acos(u) < previous
            previous = acos(u)
            min_slack = min(min_slack, a*sin(acos(u))-1)
            for weight in (.23, 2., 11.):
                u, d, a, z = stationary(q, m, phi, k, weight)
                c = 1/(weight*d)
                u0, z0 = zero_contact(q, a, c)
                active, idle = a*u+c*z-d, a*cos(u0)+c*z0
                # Independent zero-price calculation uses the discrete well.
                for v in np.linspace(0., pi/(q+1), 17):
                    assert a*cos(v)+c*success(q, v) <= idle+1.e-10
                speed = acos(u)
                slack = a*(cos(speed)-cos(u0)+sin(u0)*(speed-u0))
                assert active-idle <= slack+(a*sin(u0)-1)*d+1.e-10
                if a*sin(u0) <= 1.:
                    assert active < idle
                min_slack = min(min_slack, a*sin(speed)-1)
        print(f"q={q:2}  minimum sampled a sin(B)-1={min_slack:.8g}")


if __name__ == "__main__":
    compare()
