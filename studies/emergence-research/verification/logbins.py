"""Four disjoint clock windows. Integrate the raw blurred powers directly.

The inverse is the explicit large-window approximation, not a fit of the
exact finite-window model. The three-bin alternative uses a linear solve.
"""
from math import pi, log
import numpy as np
from scipy.special import j0, y0
from scipy.signal import fftconvolve
from logclock import blur_kernel, read


def matrix(k, t, W, L, n):
    # Grid includes the kernel margin on both sides of the observed record.
    r = 24*n
    m = L*n
    grid = np.arange(-7*m//2-r, m//2+r+1)/n
    w = blur_kernel(np.arange(-r, r+1)/n, W)
    assert abs(w.sum()/n-1) < 1e-8
    x = k*t*np.exp(grid)
    j, y = j0(x), y0(x)

    def integrate(power):
        blurred = fftconvolve(power, w, mode="valid")/n
        assert len(blurred) == 4*m+1
        return [np.trapezoid(blurred[i*m:(i+1)*m+1], dx=1/n)
                for i in (3, 2, 1, 0)]

    return np.array([integrate(j*j), integrate(2*j*y), integrate(y*y)]).T


def estimate(bins, k, W, L):
    b0, b1, b2, b3 = bins
    jet = np.array([(b1-2*b2+b3)/L**3, (-5*b1+8*b2-3*b3)/(2*L**2),
                    (71*b1-70*b2+23*b3)/(12*L), 6*b0-57*b1/8+6*b2-15*b3/8])
    # 'read' uses the transform of the third forward difference.
    # Convert a Laurent jet by multiplying by [(exp(-s)-1)/s]^3.
    a, b, c, d = jet
    r = -1.5
    s = .25
    shifted = -np.array([a, b+r*a, c+2*r*b+(s+r*r)*a,
                         d+3*r*c+3*(s+r*r)*b+(3*r*s+r**3)*a])
    return read(shifted, k, 1, 16*pi*pi/(7*W*W))


def check():
    print("k, width, points/unit, true area, estimated area, log error, coefficient error")
    for k, t, abc, W in [(1, .65, np.array([1.2, -.28, .7]), pi),
                         (3, 1.9, np.array([.9, .4, 1.6]), 2*pi)]:
        for L, n in [(6, 2048), (12, 2048), (24, 2048), (24, 8192)]:
            B = matrix(k, t, W, L, n)
            bins = B@abc
            inferred, cov = estimate(bins, k, W, L)
            err = max(abs(cov-abc))
            print(k, L, n, t, f"{inferred:.9f}", f"{abs(log(inferred/t)):.3g}", f"{err:.3g}")
        assert abs(log(inferred/t)) < .0003 and err < .0004
        print("integrals, center first", bins)
        # Change the date and solve exactly for three raw coefficients
        # using the three past windows. Check the uncertainty condition.
        alt = t*1.2
        C = matrix(k, alt, W, L, n)
        m = np.linalg.solve(C[1:], bins[1:])
        assert m[2] > 0 and m[0]*m[2]-m[1]**2 > pi*pi/16
        err = abs(C@m-bins)
        print("other area", alt, "covariance", m, "absolute gaps", err)
        assert max(err[1:]) < 1e-6 and err[0] > .01


if __name__ == "__main__":
    check()
