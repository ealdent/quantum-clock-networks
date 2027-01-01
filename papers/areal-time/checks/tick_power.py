"""Tests of the power-mean limit in Section 19.7 and Appendix G.

The time weights are checked by solving the finite-dimensional dual
equations by iteration on a uniform midpoint grid, then by comparing
the power means of normalized paths at their measured speeds.
"""
from math import atan, log, log1p, pi, sin, sqrt
import numpy as np

from tick_fraction import motion, unit_grid

D = pi/sqrt(3)
V = pi**2/15


def critical(z, variance):
    b = 2*atan(z)
    lam = 4*b*z
    # Evaluate (z-atan(z))/(4*z^2*atan(z)) avoiding cancellation.
    if z < .125:
        j = z/(4*atan(z))*sum((-z*z)**i/(2*i+3) for i in range(10))
    else:
        j = (2*lam-4*b*b)/lam**2
    return b, lam, j, sqrt(1+4*variance*j)


def parameters(sigma, variance=V):
    lo, hi = 0., 1.+sigma*variance/D
    for _ in range(76):
        z = (lo+hi)/2
        b, lam, j, m = critical(z, variance)
        if lam*m < 4*variance*sigma/D:
            lo = z
        else:
            hi = z
    ent = log(b*(1+z*z)/(2*z))-2+b/z
    assert abs(lam*m*D/(4*variance*sigma)-1) < 1.e-12
    return m+D*ent/sigma, z, b, lam, j, ent


def refined_grid(sigma):
    # Reflect the half interval. A logarithmic mesh resolves endpoint
    # widths of order 1/sigma even for large powers.
    u, weights = unit_grid(120)
    a = log1p(sigma/2)
    t = np.expm1(u*a)/sigma
    return t, weights*(2*a/sigma)*np.exp(u*a)


def quadrature(sigma):
    slope, z, b, lam, j, ent = parameters(sigma)
    t, w = refined_grid(sigma)
    den = np.cos(b*t)+z*np.sin(b*t)
    g = 2*np.log1p(z*np.sin(b*t)-2*np.sin(b*t/2)**2)/lam
    dg = (z*np.cos(b*t)-np.sin(b*t))/(2*z*den)
    rho = b*(1+z*z)/(2*z*den**2)
    assert abs(w.sum()-1) < 1.e-13
    assert abs(w @ rho-1) < 1.e-13
    assert abs(w @ (rho*np.log(rho))-ent) < 2.e-12
    assert abs(w @ dg**2/j-1) < 2.e-11
    assert abs(w @ (rho*g)/j-1) < 2.e-11
    assert abs(log(w @ np.exp(-lam*g))+ent+lam*j) < 1.e-12
    return slope, t, w, g, dg


def midpoint(sigma, variance, n=8192):
    # Discrete Green kernel min(t,s)-t*s. Prefix sums avoid an n*n matrix.
    t = (np.arange(n)+.5)/n
    rho = np.ones(n)
    for _ in range(1200):
        left = np.cumsum(rho*t)
        right = np.cumsum((rho*(1-t))[::-1])[::-1]-rho*(1-t)
        g = ((1-t)*left+t*right)/n
        m = sqrt(1+4*variance*np.mean(g*rho))
        target = np.exp(-4*variance*sigma*g/(D*m))
        target /= np.mean(target)
        if np.max(abs(target-rho)) < 1.e-11:
            break
        rho += .12*(target-rho)
    else:
        raise AssertionError("midpoint iteration did not converge")
    return m+D*np.mean(rho*np.log(rho))/sigma


def direct(angle, sigma, fixed_power=None):
    slope, t, w, g, dg = quadrature(sigma)
    x, prob = unit_grid(80)
    phi = x*pi
    lo, hi = 0., 1.
    for _ in range(56):
        r = (lo+hi)/2
        if prob @ np.sin(r*phi/2)**2 < sin(angle/2)**2:
            lo = r
        else:
            hi = r
    cost, speed, extra = motion(r*phi, prob, D*(1-r), angle,
                                t, g, dg, (1-r)*phi)
    total = sqrt(w @ speed)
    assert abs(w @ extra+angle**2-total**2) < 2.e-14
    power = fixed_power if fixed_power is not None else sigma/total
    largest = max(cost)
    value = largest*np.exp(log(w @ np.exp(power*np.log(cost/largest)))/power)
    return total, value, slope


def check():
    for variance in (.08, V, 1.6):
        prev = sqrt(1+variance/3)
        for sigma in (.05, .4, 2., 10., 45.):
            got = midpoint(sigma, variance)
            target = parameters(sigma, variance)[0]
            assert 1 < target < prev
            assert abs(got-target) < 1.e-6
            prev = target
            print(f"V={variance:.4f} sigma={sigma:5.2f} slope={target:.9f} midpoint={got:.9f}")

    for sigma in (.1, 2., 20., 1000., 1.e6):
        rates = []
        for angle in (.01, .005, .0025, .00125):
            total, price, target = direct(angle, sigma)
            rates.append((D-price)/total)
        extrap = 2*rates[-1]-rates[-2]
        assert abs(extrap-target) < 4.e-6
        print(f"sigma={sigma:g} slope={target:.9f} path={extrap:.9f}")

    for power in (1., 2., 4., 16.):
        rates = []
        for angle in (.001, .0005, .00025):
            total, value, _ = direct(angle, angle*power, power)
            rates.append((D-value)/total)
        extrap = 2*rates[-1]-rates[-2]
        assert abs(extrap-sqrt(1+V/3)) < 1.e-6

    for c in (1., 4., 20.):
        errors = []
        for angle in (.04, .02, .01, .005, .0025, .00125, .000625):
            sigma = c*log(1/angle)/angle**2
            total, price, slope = direct(angle, sigma)
            # The additive cubic gain is observable after removing the
            # exact first-order interpolation, even at very high k.
            coeff = (D-price-total*slope)/total**3
            errors.append(abs(coeff-1/30))
        assert errors[-1] < .00025 and errors[-1] < errors[0]
        assert all(y < x for x, y in zip(errors[-4:-1], errors[-3:]))
        assert abs(sigma*(slope-1)/D-log(V*sigma/(2*D))+1) < 2.e-5
        print(f"c={c:g} cubic after slope={coeff:.8f} expected={1/30:.8f}")


if __name__ == "__main__":
    check()
