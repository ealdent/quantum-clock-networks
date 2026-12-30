"""Zero-mode timing test. Python 3, NumPy, SciPy.

Generate raw powers on a log-area grid with two real Bessel amplitudes.
The fourth-moment estimator sees only the blurred forward differences.
The grid undersamples fast oscillations at large area, so results here are
convergence checks, not validated error enclosures.
"""
from math import exp, log, pi
import numpy as np
from scipy.special import j0, y0, zeta
from scipy.signal import fftconvolve
from scipy.optimize import brentq


def blur_kernel(u, W):
    # Spectrum proportional to sin^4(pi E/W) on a translated interval of
    # width W. Removing the carrier has no effect on the probability.
    x = W*u/(2*pi)
    amp = (3*np.sinc(x)/8 + (np.sinc(x-1)+np.sinc(x+1))/4
           + (np.sinc(x-2)+np.sinc(x+2))/16)
    return W/(2*pi)*(128/35)*amp**2


def moments(u, y, step):
    return step*np.array([np.sum(y*u**j) for j in range(4)])


def simulate(k, beta, abc, W, h, n, cutoff):
    # Forward differencing commutes with the translation-invariant blur.
    # Apply it before convolution to avoid large edge artifacts at the
    # past boundary, where the unfiltered power diverges quadratically.
    u = np.arange(-24*n, 24*n+1)/n
    step = 1/n
    a, b, c = abc
    x = np.exp(u+beta)*k

    def power(r):
        j, y = j0(r), y0(r)
        return a*j*j+2*b*j*y+c*y*y

    y = power(x*exp(3*h))-3*power(x*exp(2*h))+3*power(x*exp(h))-power(x)
    w = blur_kernel(u, W)
    exact_var = 16*pi*pi/(7*W*W)
    assert abs(np.sum(w)*step-1) < 2e-7
    assert abs(np.sum(w*u*u)*step-exact_var) < 1e-4
    record = fftconvolve(y, w, mode="same")*step
    keep = abs(u) <= cutoff
    return moments(u[keep], record[keep], step)


def normalized(raw, h, var, skew=0):
    # Multiply the germ of the transform by an exponential with known
    # log derivatives. These are derivatives, not Taylor coefficients.
    r = np.euler_gamma-log(2)+1.5*h
    s = -(pi*pi+h*h)/4-var
    t = -zeta(3)-skew
    a, b, c, d = raw * (-pi*pi/(2*h**3))
    return np.array([a, b+r*a, c+2*r*b+(s+r*r)*a,
                     d+3*r*c+3*(s+r*r)*b+(t+3*r*s+r**3)*a])


def score(z, alpha):
    a, b, c, d = z
    return d+pi*pi*b+alpha*(3*c+pi*pi*a)+3*alpha*alpha*b+alpha**3*a


def read(raw, k, h, variance):
    z = normalized(raw, h, variance)
    r = brentq(lambda y: score(z, y), -50, 50)
    a, b, c, _ = z
    return exp(r)/k, np.array([(c+2*r*b+r*r*a)/pi**2+a/4,
                               -(b+r*a)/(2*pi), a/4])


def check():
    h = .75
    print("k W/pi grid cutoff true area | recovered area | max coefficient error")
    for k, t, abc, W in [(1, .65, (1.2, -.28, .7), pi),
                         (3, 1.9, (.9, .4, 1.6), 2*pi)]:
        for n, cutoff in ((1024, 7), (4096, 12), (16384, 20)):
            m = simulate(k, log(t), abc, W, h, n, cutoff)
            date, inferred = read(m, k, h, 16*pi*pi/(7*W*W))
            err = max(abs(inferred-abc))
            print(k, W/pi, n, cutoff, t, f"{date:.9f}", f"{err:.3g}")
        assert abs(date/t-1) < .002 and err < .003
        # Offset/covariance trade: preserve the first three integrals.
        a, b, c = abc
        q = .6
        shifted = (a-2*q*b+q*q*c, b-q*c, c)
        assert abs(shifted[0]*c-shifted[1]**2-(a*c-b*b)) < 1e-12
        alt = t*exp(q*pi/2)
        mm = simulate(k, log(alt), shifted, W, h, n, cutoff)
        print("other area", f"{alt:.7g}", "absolute gaps", np.abs(mm-m))
        assert max(abs(mm[:3]-m[:3])) < .003 and abs(mm[3]-m[3]) > .1


if __name__ == "__main__":
    check()
