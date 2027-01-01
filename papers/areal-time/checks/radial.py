"""Batch position and radial phase-space checks for joint preparations.

The two-dimensional quadrature integrates the probability law of the
actual radial packets in the manuscript. The independent comparator
uses Gaussian integrals over the original 2M-dimensional system.
"""
from __future__ import annotations

import numpy as np


def close(x, y, tol=2e-10):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def radial_moments(rng):
    # Disk coordinate z, with rho + i b = (1+z)/(1-z).
    t, weights = np.polynomial.legendre.leggauss(96)
    u = (1+t[:, None])/2
    angles = 2*np.pi*np.arange(256)/256
    z = np.sqrt(u)*np.exp(1j*angles)
    v = (1+z)/(1-z)
    rho, b = v.real, v.imag
    for m in (3, 4, 7, 16):
        # Superpose products, using the same component on the M copies.
        # This generally gives an entangled translation-invariant state.
        a = np.array([.62, .9, 1.1, 1.5])
        phase = np.array([.26, -.52, .18, -.33])
        lam = a-1j*phase
        den = lam.conj()[:, None]+lam
        G = (2*np.sqrt(np.outer(a, a))/den)**m
        wavelet = (2*np.sqrt(rho[..., None]*a)/(v[..., None]+lam))**m
        measure = (m-1)*weights[:, None]/(2*len(angles)*(1-u)**2)
        for _ in range(6):
            c = rng.standard_normal(4)+1j*rng.standard_normal(4)
            c /= np.sqrt(np.vdot(c, G@c).real)
            gram = G*np.outer(c.conj(), c)
            pp = gram*2/den
            p = pp.sum().real
            r = (pp*(1j*lam)).sum().real
            q = (pp*np.outer(lam.conj(), lam)).sum().real
            inv = (gram*den/(2*(m-1))).sum().real
            assert p*q-r**2 >= 1-1e-11
            for shear in (-2, -.4, .18, .75):
                assert (m-1)**2*inv <= m*(q-2*shear*r+shear**2*p)+1e-11
            prob = measure*np.abs(wavelet@c)**2
            close(prob.sum(), 1)
            estimate = np.array([(prob/rho).sum(), (prob*b/rho).sum(),
                                 (prob*(rho+b*b/rho)).sum()])
            close(estimate, (m/(m-2))*np.array([p, r, q]))
    print("24 radial superpositions passed normalization, all three moments and Hardy")


def objective(shifts, halfwidth, w):
    # Compute the best common log gain for each row independently.
    lo, hi = shifts.min(axis=-1), shifts.max(axis=-1)
    for _ in range(60):
        center = (lo+hi)/2
        z = shifts-center[:, None]
        residual = z-np.clip(z, -halfwidth, halfwidth)
        grad = np.sum(w*np.sinh(residual/2), axis=-1)
        lo, hi = np.where(grad > 0, center, lo), np.where(grad > 0, hi, center)
    return np.sum(w*(2*np.sinh(residual/4))**2, axis=-1)


def positions(rng):
    count = 0
    for n in (2, 8, 23):
        j = np.arange(1, n+1, dtype=float)
        for p in (0, 1, 4, 6):
            w = j**p
            H = rng.uniform(2, 12)
            # Irregular relative tolerances include exact, overlapping and separated intervals.
            for h in (np.zeros(n), rng.uniform(0, .07, n), .2/j**2, np.full(n, 5.0)):
                def price(left, distance):
                    diffs = .5*np.log1p(distance[:, None]/(4*j*j+left[:, None]))
                    return objective(diffs, h, w)

                x, y, a, b, t = rng.uniform(size=(5, 256))
                x, y = H*x, H*y
                P = price((H-x)*a, x)
                Q = price((H-y)*b, y)
                d = np.sqrt((1-t)*x*x+t*y*y)
                endpoint = price(H-d, d)
                if h.max() > 1:
                    assert (P == 0).all() and (Q == 0).all()
                for left, right in ((price(H-x, x), P), (price(H-y, y), Q),
                                    (endpoint, (1-t)*P+t*Q)):
                    assert np.all(left <= right+2e-11*(1+right))
                count += len(t)
    print(f"{count} mixtures passed endpoint and convexity checks with unequal gain bounds")


if __name__ == "__main__":
    seed = np.random.default_rng(439811)
    radial_moments(seed)
    positions(seed)
