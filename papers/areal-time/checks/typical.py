"""Synthetic checks for average risk on a single transported orbit.

The covariance comparison uses deterministic quadrature of compactly
supported densities under actual symplectic transformations. The angular
check compares the auxiliary radial readout to a dilation spectral value.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np


def dilation():
    with mp.workdps(50):
        worst = mp.mpf(0)
        for m, angular, spectral in [(4, 0, 0), (6, 3, -17), (17, 32, 120), (29, 59, 650)]:
            d = m+angular
            z = mp.mpf(spectral)
            q = z/(d-2)
            scale = mp.mpf(d-2)/(m-2)
            peak = mp.atan(q)

            def density(t):
                return ((mp.cos(t)/mp.cos(peak))**(d-2))*mp.exp(z*(t-peak))

            endpoints = sorted(set([-mp.pi/2, peak, mp.mpf(0), mp.pi/2]))
            mass = mp.quad(density, endpoints)
            mean = mp.quad(lambda t: mp.tan(t)*density(t), endpoints)/mass
            var = mp.quad(lambda t: (mp.tan(t)-q)**2*density(t), endpoints)/mass
            loss = mp.quad(lambda t: density(t)*(mp.atan(scale*mp.tan(t))
                            - mp.atan(z/(m-2)))**2, endpoints)/mass
            assert abs(mean-q) < mp.mpf("1e-38")
            assert abs(var-(1+q*q)/(d-3)) < mp.mpf("1e-38")
            assert loss <= 65*scale**2/(d-3)
            worst = max(worst, loss*(d-3)/scale**2)
            # Check the exponent sign by transforming a radial plane wave.
            exponent = (d+1j*z)/2
            for x in [mp.mpf("-.1"), mp.mpf(".1")]:
                mellin = (1+1j*x)**(-exponent)
                target = mp.exp(z*mp.atan(x))*(1+x*x)**(-mp.mpf(d)/2)
                assert abs(abs(mellin)**2/target-1) < mp.mpf("1e-38")
    print(f"Dilation kernel moments and angle bound pass, largest scaled loss {float(worst):.4g}")


def rotations():
    # Correlate every phase at t=0. The same amplitudes are used at all t.
    # The first averaged squared sum is computed by quadrature, the second
    # by orthogonality, the third by the analytic angular upper bound.
    for n in [12, 64, 256]:
        j = np.arange(1., n+1)
        t = np.arange(8192)[:, None]*np.pi/8192
        for p, nu in [(0, 1), (1, 1), (2, 2), (4, 3)]:
            h = j**(p/2-nu)
            r = np.sqrt(h/h.sum())
            angles = 2*j*t+np.pi/2
            basic = np.sin(angles)@r
            np.testing.assert_allclose(np.mean(basic**2), .5, atol=5.e-13)
            assert basic[0]**2 > 5*np.mean(basic**2)
            mixed = r+4.*(j == 3)+1.6*(j == 9)
            charge = np.sqrt(1+mixed**2)-1
            nonlinear = np.arctan(mixed*np.sin(angles)).sum(axis=1)
            assert np.mean(nonlinear**2) <= (np.pi**2/6)*charge.sum()
            shear = .5/j
            y = angles+.25/j
            reading = mixed*np.sin(y)+shear*(1+charge+mixed*np.cos(y))
            error = (np.arctan(reading)-np.arctan(shear)).sum(axis=1)
            assert max(abs(error-nonlinear)) <= 24*np.sqrt(charge.sum())
    print("Aligned phases, repeated higher harmonics, shear and phase remainders pass")


def overlap(n, nu, p, is_position):
    # f is proportional to (1-|x|^2)^3 on the unit disk. Integrate
    # in radius squared and angle with the exact density Jacobian.
    j = np.arange(1., n+1)
    h = (j**(p/2-nu)).sum()
    widths = .5*np.sqrt(j**(-nu-p/2)/h)
    delta = .05/h*j**(-nu)
    np.testing.assert_allclose((j**p)@(widths**2), .25, rtol=3.e-14)
    np.testing.assert_allclose((delta/widths)@(delta/widths), .01, rtol=3.e-14)
    angle = np.arange(96)*2*np.pi/96
    rad, weights = np.polynomial.legendre.leggauss(48)
    radius2 = .5+.5*rad[:, None]
    s = widths[:, None, None]
    x = s*np.sqrt(radius2)*np.cos(angle)
    y = s*np.sqrt(radius2)*np.sin(angle)
    w = np.sqrt(1+x*x+y*y)
    d = delta[:, None, None]
    if is_position:
        xp = x*np.cosh(d)+w*np.sinh(d)
        yp = y
        wp = w*np.cosh(d)+x*np.sinh(d)
    else:
        xp = x-d*y-d*d*(w+x)/2
        yp = y+d*(w+x)
        wp = w+d*y+d*d*(w+x)/2
    np.testing.assert_allclose(wp*wp-xp*xp-yp*yp, 1., atol=4.e-15)
    left = (1-radius2)**3
    right = np.maximum(0., 1-(xp*xp+yp*yp)/(s*s))**3
    affinities = (left*right*np.sqrt(wp/w)).mean(axis=-1)@(weights*3.5)
    assert (affinities <= 1.+1.e-10).all()
    joint = affinities.prod()
    assert 1-joint <= (1-affinities).sum()+1.e-10
    assert .93 < joint < .9999
    return joint


if __name__ == "__main__":
    dilation()
    rotations()
    for nu in [1, 2, 3]:
        for p in [2*nu-2, 2*nu-1, 2*nu]:
            values = [overlap(n, nu, p, nu == 2) for n in [4, 16, 64, 256]]
            print(f"nu={nu}, p={p}, joint affinities", np.round(values, 7))
