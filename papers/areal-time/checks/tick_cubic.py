"""Numerical checks of the small-departure expansion in Section 18.

The lower comparison uses a dual multiplier 1/B with a one-dimensional
minimization bounded by chords in reciprocal radius. The brackets are
for the angular quadrature, without rounding error bounds. They do not
certify the continuum optimization.
"""
from functools import lru_cache
from math import cos, pi, sin, sqrt

import numpy as np

from angular_law import modes, price_matrix
from history_success import moments
from long_grid import formula


def fourth_matrix(q):
    n = np.abs(np.arange(q)[:, None]-np.arange(q))
    k = np.maximum(n, 1)
    return np.where(n == 0, pi**4/5,
                    (-1.)**n*(4*pi*pi/k**2-24./k**4))


def trial(phi, prob, radius, speed):
    # Keep the output angular law fixed. The first variation is
    # proportional to phi, with a nonlinear calibration for cos B.
    lo, hi = 0., 1.
    for _ in range(64):
        k = (lo+hi)/2
        if prob @ np.sin(k*phi/2)**2 < sin(speed/2)**2:
            lo = k
        else:
            hi = k
    k = (lo+hi)/2
    assert abs(prob @ np.cos(k*phi)-cos(speed)) < 5.e-14
    d = (1-k)*radius
    charge = 2*d+2*((1-k)*phi)**2/d
    assert abs(prob @ charge-4*d) < 2.e-12
    for t in np.linspace(0., 1., 9):
        wave = (sin((1-t)*speed)+sin(t*speed)*np.exp(1j*k*phi))/sin(speed)
        actual = prob*abs(wave)**2
        assert abs(actual.sum()-1) < 4.e-14
        assert actual @ charge <= 4*d+3.e-12
        if t == .5:
            assert actual @ charge < 4*d
    return d


def angular_minimum(phi, speed, s):
    """Unwrapped stationary angle on the positive half-circle."""
    x = phi*(speed/(s+speed))
    for _ in range(8):
        x -= (speed*(x-phi)+s*np.sin(x))/(speed+s*np.cos(x))
    assert np.max(abs(speed*(x-phi)+s*np.sin(x))) < 2.e-13
    assert min(x) > 0 and max(x) < pi
    return 2*np.sin(x/2)**2/speed+(phi-x)**2/(2*s)


def bracket(nodes, weights, q, radius, speed, candidate, tol):
    # Near the angular branch change at s/B = 1, evaluate by bisection
    # instead of Newton. Elsewhere Newton converges quickly for large s/B.
    basis = modes(q, nodes)
    charge = 2*sin(speed/2)**2/speed

    @lru_cache(None)
    def value(s):
        if s >= 2*speed:
            g = angular_minimum(nodes, speed, s)
        else:
            from angular_law import angles
            a = angles(nodes, s/speed)
            g = 2*np.sin(a/2)**2/speed+(nodes-a)**2/(2*s)
        t = basis.T.conj() @ ((weights*g)[:, None]*basis)
        return np.linalg.eigvalsh(t.real)[0]

    # For small s monotonicity of the potential in 1/s suffices.
    left, right = radius/4, pi
    assert value(left)-charge > candidate
    best = value(radius-speed)+(radius-speed)/2-charge
    intervals = [(left, radius-speed), (radius-speed, right)]
    while intervals:
        l, r = intervals.pop()
        vl, vr = value(l), value(r)
        slope = (vl-vr)/(1/l-1/r)
        constant = vl-slope/l
        point = min(r, max(l, sqrt(2*max(0., slope))))
        lower = constant+point/2+slope/point-charge
        if lower < best-tol:
            mid = (l+r)/2
            assert l < mid < r
            best = min(best, value(mid)+mid/2-charge)
            intervals.extend(((l, mid), (mid, r)))
        assert value.cache_info().currsize < 400
    return best-tol, best


def exact_single(speed):
    left, right = 1., 6./speed
    for _ in range(60):
        mid = (left+right)/2
        if formula(mid)[0] > cos(speed):
            right = mid
        else:
            left = mid
    return sqrt(formula((left+right)/2)[1])


def reliable(nodes, weights):
    for q in (1, 2, 3, 5, 9, 15):
        eig, vec = np.linalg.eigh(price_matrix(q))
        axis = vec[:, 0]
        radius = sqrt(eig[0])
        moment = axis @ fourth_matrix(q) @ axis
        kappa = (moment/radius**4-1)/24
        prob = weights*abs(modes(q, nodes) @ axis)**2
        assert abs(prob.sum()-1.) < 5.e-13
        prob /= prob.sum()
        assert abs(prob @ nodes**2-eig[0]) < 2.e-13
        assert abs(prob @ nodes**4-moment) < 2.e-12
        assert kappa > 0.
        if q == 1:
            assert abs(kappa-1/30) < 1.e-14
        last = np.inf
        for speed in radius*np.array([.0625, .03125, .015625]):
            upper = trial(nodes, prob, radius, speed)
            lo, hi = bracket(nodes, weights, q, radius, speed, upper,
                             speed**3*kappa*1.e-5)
            assert lo < hi <= upper+2.e-12
            if q == 1:
                actual = exact_single(speed)
                assert lo-3.e-12 < actual < upper+3.e-12
            # Lower and upper comparisons narrow around the cubic term.
            coeff = (radius-speed-np.array([upper, lo]))/speed**3
            err = max(abs(coeff/kappa-1))
            assert err < last*.38, (q, speed, last, err)
            last = err
        assert last < .003
        print(f"q={q:2}  K/24={kappa:.9f}  numerical bracket "
              f"[{coeff[0]:.9f}, {coeff[1]:.9f}]")


def partial(nodes, weights):
    # For a single accepted tick, use the known exact-history
    # optimal amplitude at a nontrivial success probability.
    for width in (.4, 1., 2.):
        radius, success, _ = moments(width)
        rho = 1/(width**2+nodes**2)**2
        prob = weights*rho/(weights @ rho)
        assert abs(prob @ nodes**2-radius**2) < 1.e-13
        assert abs((weights @ np.sqrt(rho))**2/(weights @ rho)-success) < 2.e-13
        kappa = ((prob @ nodes**4)/radius**4-1)/24
        speed = .01*radius
        price = trial(nodes, prob, radius, speed)
        assert abs((radius-speed-price)/(speed**3*kappa)-1) < .001
        print(f"q=1  p={success:.8f}  trial K/24={kappa:.9f}")


if __name__ == "__main__":
    for size in (150, 224):
        points, w = np.polynomial.legendre.leggauss(size)
        print(f"Half-circle nodes={size}")
        phi = (points+1)*pi/2
        reliable(phi, w/2)
        partial(phi, w/2)
