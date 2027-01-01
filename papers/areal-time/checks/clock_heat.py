"""Synthetic checks of the conditional heating calculation on one history.

No field systems are assumed independent for the load check. The local
test uses the first full WKB reference, with its amplitude derivative.
"""
from __future__ import annotations

import numpy as np


def pilot():
    # Inverse area runs from 1 to 2. The preliminary reading errs by
    # +/-t^3, clipped at the endpoints. Quadrature splits at clipping.
    x, w = np.polynomial.legendre.leggauss(144)
    for t in (1/4, 1/16, 1/64, 1/256, 1/1024):
        a = t**3
        warm = np.zeros(2)
        points = sorted({0., a, t, 1-a, 1.})
        for lo, hi in zip(points[:-1], points[1:], strict=True):
            d = lo+(hi-lo)*(1.+x)/2
            pilot_x = np.stack([(d-a).clip(0.), (d+a).clip(max=1.)])
            b = 1./(t+pilot_x)
            assert np.max(abs(b.mean(axis=0)-1/(t+d))) < t+1.e-10
            assert np.max((1/b).mean(axis=0)-t-d) < a+1.e-14
            mass = w*(hi-lo)/2
            warm += [mass @ b.mean(axis=0), (2*d*mass) @ b.mean(axis=0)]
        log = np.log1p(1./t)
        np.testing.assert_allclose(warm, [log, 2*(1-t*log)], atol=t, rtol=0)
        print(f"PASS t={t:9.7f}, normalized heat, uniform={warm[0]:.7f}, "
              f"linear density={warm[1]:.7f}")


def correlated():
    rng = np.random.default_rng(40433)
    for _ in range(200):
        n, k = rng.integers(2, 24, 2)
        p = rng.dirichlet(np.ones(n))
        t = 1./rng.integers(2, 100)
        b = 1./(t+rng.uniform(size=n)**2)
        # Positive correlation between occupation and conditional allowance.
        load = b[:, None]**3 * rng.lognormal(0., 2., (n, k))
        # Only the unconditional means, one per address, are capped.
        load *= 1.e-4/(p @ load)
        weights = rng.dirichlet(np.ones(k))
        charge = (p*b) @ ((1.+load) @ weights)
        assert charge <= p @ b+1.e-4/t+1.e-12
        # Noise is centered conditional on the ideal spectral value,
        # and its variance is also a function of the preliminary result.
        z = rng.standard_cauchy(size=n)
        noise = rng.normal(size=n)/np.sqrt(b)
        lhs = np.minimum(1., (z+noise)**2)/2+np.minimum(1., (z-noise)**2)/2
        assert np.all(lhs <= np.minimum(1., z*z)+noise*noise+1.e-12)
    print("PASS 200 correlated load and clipped-noise checks")


def cross(j, v, M):
    precision = np.hypot(1., v/(2*j))
    return (M/j-(v/j)**3/(8*precision**2))/precision


def cross_change(j, v, M, dv, dM):
    # Divided differences avoid subtracting nearly equal O(1/j) values
    # when the measurable effect is only O(dv/j^3).
    r, rp = np.hypot(1., v/(2*j)), np.hypot(1., (v+dv)/(2*j))
    dr = dv*(2*v+dv)/(4*j*j*(r+rp))
    u, up = v/r, (v+dv)/rp
    du = (dv-u*dr)/rp
    return (dM-M*dr/r)/(j*rp)-du*(u*u+u*up+up*up)/(8*j**3)


def alternatives():
    # The products are centered at one nearby slice, before the small
    # replacement of a reference by the optimum time-averaged center.
    low, shift_low, E = 1., .08, 1.e-5
    v, shift = 1.001, .082
    eps, tau = .25, np.sqrt(1.-.25**2/2)
    M = v*shift
    s = (2*shift+3)*v*v/8
    star = (2*shift_low+3)*low*low/8
    assert (1+eps**2/4)*(star/s)**2 > 1.008
    # Work directly with the exact cross, including subleading terms.
    for N in (4096, 16384, 65536):
        j = np.arange(1, N+1, dtype=float)
        w = j**6
        a = (j**2).sum()/(j**4).sum()
        d = -s*(j**-3-a/j)
        D = np.sqrt(E/(w @ (d*d)))
        part = j > N//32
        U = np.sum(w[part]*d[part]**2)/(w @ (d*d))
        assert U > .8
        center = cross(j, v, M)
        costs = []
        for side in (-1, 1):
            change = side*eps*D*d*part/U
            for sign in (-1, 1):
                delta = D*(side*eps+sign*tau)
                new_M = M+s*a*delta
                assert v+delta > low and new_M/(v+delta) > shift_low
                target = cross(j, v+delta, new_M)
                exact = cross_change(j, v, M, delta, s*a*delta)
                np.testing.assert_array_less(abs(target-center-exact)*j, 4.e-16)
                costs.append((w @ ((exact-change)**2))/E)
        predicted = 1.-eps**2/2+eps**2*(1.-U)/U
        np.testing.assert_allclose(costs, predicted, atol=6/N+4*D, rtol=0)
        assert max(costs) < 1-eps**2/4
        print(f"PASS N={N:6d}, WKB shift alternatives, max fraction={max(costs):.7f}, "
              f"linear prediction={predicted:.7f}")


if __name__ == "__main__":
    pilot()
    correlated()
    alternatives()
