"""Numerical checks of the path problem after reduction to real frequencies.

The normal shift likelihood is an input here. These are not simulations of the
Gowdy field, the infinite-dimensional limit, or the prior over preparations.
"""
from math import pi, sqrt
import numpy as np


def personick(theta, p, d):
    """Spectral solution of ML + LM = 2N on the support of M."""
    dt = theta[:, None]-theta
    m = np.sqrt(np.outer(p, p))*np.exp(-.5*(dt/d)**2)
    n = (-1j/d**2)*dt*m
    mu, u = np.linalg.eigh(m)
    assert mu.min() > -1.e-12 and abs(mu.sum()-1.) < 1.e-12
    w = u.T.conj() @ n @ u
    # Enforce the Hermitian symmetry before dividing by small eigenvalues.
    w = .5*(w+w.T.conj())
    den = mu[:, None]+mu[None, :]
    coeff = np.divide(2*w, den, out=np.zeros_like(w), where=den > 1.e-13)
    l = u @ coeff @ u.T.conj()
    assert np.max(abs(m @ l+l @ m-2*n)) < 1.e-11
    assert np.max(abs(l-l.T.conj())) < 1.e-11
    l = .5*(l+l.T.conj())
    risk = d**(-2)-np.trace(m @ l @ l).real
    assert risk >= 1./(d*d+4.*theta**2 @ p)-2.e-10
    return risk, l


def measure(theta, p, d, l):
    """Integrate the ordinary outcome risk of the spectral measurement."""
    dv = .004/d
    v = np.arange(-2500, 2501)*dv
    prior = d*dv/np.sqrt(2*pi)*np.exp(-.5*(d*v)**2)
    ans, u = np.linalg.eigh(l)
    signal = np.sqrt(p)*np.exp(-1j*np.outer(v, theta))
    prob = abs(signal @ u.conj())**2
    assert np.max(abs(prob.sum(axis=1)-1)) < 1.e-11
    return np.sum(prior[:, None]*(ans-v[:, None])**2*prob)


def bayes():
    rng = np.random.default_rng(8144)
    for m in (2, 5, 9):
        for d in (.3, 1., 1.6):
            theta = rng.normal(size=m)
            p = rng.dirichlet(np.ones(m))
            risk, l = personick(theta, p, d)
            assert abs(risk-measure(theta, p, d, l)) < 1.e-10
            k = m//2
            mixture = 0.
            for s in (slice(0, k), slice(k, None)):
                weight = p[s].sum()
                mixture += weight*personick(theta[s], p[s]/weight, d)[0]
            assert risk < mixture+1.e-10
            if m == 2:
                a = (theta[0]-theta[1])**2/d**2
                assert abs(d*d*risk-1.+4.*p.prod()*a*np.exp(-a)) < 1.e-12
    print("Prior integration, optimal observable, binary formula and convexity passed")
    for d, r in ((.7, 1.3), (1., .35), (1.7, .7)):
        target = 1./(d*d+4*r*r)
        theta = np.linspace(-8., 8., 129)*r
        p = np.exp(-.5*(theta/r)**2)
        p /= p.sum()
        val, _ = personick(theta, p, d)
        print(f"normal law d={d:g} r={r:g} finite={val:.10f} target={target:.10f}")
        assert abs(val-target) < 1.e-9


def derivative():
    # A path on a circle of normalized nonnegative amplitudes.
    prev = 0.
    for n in (5, 20, 100, 500, 2500):
        t = np.linspace(0., 1., n+1)
        z = .3+.15*np.cos(2*pi*t)
        root = np.column_stack((np.cos(z), np.sin(z)))
        path = root*root
        val = np.sum(np.diff(root, axis=0)**2)*n
        target = .045*pi*pi
        assert prev < val <= target
        prev = val
        # Mixing paths with a constant law cannot increase action.
        mixed = .4*path+.6*np.array([.1, .9])
        assert np.sum(np.diff(np.sqrt(mixed), axis=0)**2)*n < .4*val
        # Merging frequencies cannot increase action either.
        split = np.column_stack((path[:, 0], path[:, 1]*t, path[:, 1]*(1.-t)))
        assert np.sum(np.diff(np.sqrt(split), axis=0)**2)*n >= val
    assert abs(val-target) < 1.e-6
    print(f"partition action={val:.9f} integrated derivative={target:.9f}")


if __name__ == "__main__":
    bayes()
    derivative()
