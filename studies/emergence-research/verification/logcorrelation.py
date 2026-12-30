"""A biased log-area calibration from arbitrarily weak correlations.

Compare a product mixture and a correlated preparation of exactly the same
marginals up to the clock translation. Perform the convolution numerically
before summing the packets. These examples use finite-energy clock shapes.
"""
from math import pi
import numpy as np
from scipy.special import j0, y0
from logclock import blur_kernel


def check():
    r, step, W = .5, .8, pi
    n = np.arange(-80, 81)
    weights = (1-r)/(1+r)*r**abs(n.astype(float))
    positive = n > 0
    positive_mass = r/(1+r)
    assert abs(weights[positive].sum()-positive_mass) < 1e-13
    u = np.array([-4., -1., 0., 1., 4.])
    x = np.arange(-4800, 4801)/200
    kernel = blur_kernel(x, W)/200
    # Thermal radial measurements with Bessel coefficient matrix 2I.
    # At scale r the uncertainty inequality is still strict.
    assert (2*r)**2 > pi*pi/16

    def response(n):
        z = np.exp(u[:, None]+n*step-x)
        p = 2*(j0(z)**2+y0(z)**2)
        return p@kernel, (2*p**2)@kernel

    records = [response(j) for j in range(-80, 82)]
    means, squares = np.array(records).transpose(1, 0, 2)
    ref = weights@means[1:]
    print("offset gap, mixing probability, trace distance upper bound, mean gap, squared-power gap")
    for delta in (.1, .001, .00001):
        high = r+(1/r-r)/delta
        mix = np.where(positive, delta, 0.)
        first = r+(high-r)*mix
        second = r*r+(high**2-r*r)*mix
        corr = (weights*first)@means[:-1]
        prod2 = (weights@second)*(weights@squares[1:])
        corr2 = (weights*second)@squares[:-1]
        assert abs(weights@first-1) < 1e-13
        gap = max(abs(corr-ref))
        gap2 = max(abs(corr2-prod2))
        bound = weights@abs(mix-positive_mass*delta)
        assert bound <= delta and gap < 1e-11 and gap2 > 1
        print(step, delta, f"{bound:.7g}", f"{gap:.3g}", f"{gap2:.7g}")


if __name__ == "__main__":
    check()
