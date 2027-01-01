"""Low-energy dating with free reciprocal scales.

Deterministic Fourier inversion of the exact finite-band likelihood
ratio, and independent checks of the optimal reading spacings.
No numerical output is an interval certificate.
"""
from __future__ import annotations

from math import erf, erfc, exp, log, pi, sqrt
import mpmath as mp
import numpy as np

J = pi*(4*sqrt(2)-5)/8
A = pi/32
K = A/(2*J)


def information(x):
    z = (2*x)**2
    return z*z/((1+z)**2*(2+z))


def g(d):
    return erf(d/sqrt(8))


def dg(d):
    return exp(-d*d/8)/sqrt(2*pi)


def coherence(d):
    return exp(-K*d*d)


def test_probability(w, n, first, d, count, cutoff):
    last = -2*log(exp(-first/2)-d/(2*sqrt(w*J)))
    j = np.arange(1, n+1)/w
    k0, k1 = [(1+4*(j*exp(u))**2)**(-.5) for u in (first, last)]
    # The log likelihood ratio is offset + sum_i delta_i Z_i.
    delta = np.arctan(k1)-np.arctan(k0)
    offset = .5*np.sum(np.log1p(k0*k0)-np.log1p(k1*k1))
    sigma = np.linalg.norm(delta*np.sqrt(1+k0*k0))
    nodes, weights = np.polynomial.legendre.leggauss(count)
    ts = cutoff*(nodes+1)/(2*sigma)
    value = 0.
    for t, wt in zip(ts, weights):
        y = delta*t
        x = np.cosh(y)
        z = 1j*np.sinh(y)
        phase = np.exp(1j*t*offset)
        # CF of a reading is 1/(cosh(y)-i k sinh(y)).
        a, b = [phase/np.prod(x-k*z) for k in (k0, k1)]
        value += wt*(b-a).imag/t
    return value*cutoff/(2*pi*sigma)


def likelihood():
    print("J, J/A", J, J/A)
    check = mp.quad(information, [0, 1, mp.inf])
    assert abs(check-J) < 1e-14
    for cap in (.5, .9):
        d = sqrt(-log(cap)/K)
        errors = []
        for w in (32, 128, 512):
            n = 48*w
            s = test_probability(w, n, .2, d, 48, 11)
            t = test_probability(w, n, .2, d, 84, 14)
            assert abs(s-t) < 2e-9
            errors.append(abs(t-g(d)))
            print(f"coherence {cap}, w {w}, N {n}, TV {t:.9g}, "
                  f"full-band asymptote {g(d):.9g}")
        assert errors[-1] < .013


def root(fun, a, b):
    assert fun(a)*fun(b) <= 0
    for _ in range(65):
        mid = (a+b)/2
        if fun(mid)*fun(a) <= 0:
            b = mid
        else:
            a = mid
    return (a+b)/2


def spacing():
    def tangent(x):
        return 2*K*x*erfc(x/sqrt(8))-dg(x)

    star = root(tangent, .001, 6.)
    rstar = coherence(star)
    print(f"critical spacing {star:.10g}, coherence {rstar:.10g}")
    assert .4644 < rstar < .4645
    for x in np.linspace(0, 19, 4001):
        assert g(x) <= 1-(1-g(star))*coherence(x)/rstar+1e-14

    def dcost(x):
        return -2*K*x*coherence(x)

    # Independently solve for a two-contact upper support with a fixed
    # larger spacing. Recover the resource budgets from the mixture.
    y = 5.
    def slope(x):
        return (dg(x)-dg(y))/(dcost(y)-dcost(x))

    def intercept(x):
        b = slope(x)
        a = dg(y)+b*dcost(y)
        return g(x)-g(y)+b*(coherence(x)-coherence(y))-a*(x-y)

    x = root(intercept, 1.2, 3.4)
    b = slope(x)
    a = dg(y)+b*dcost(y)
    assert min(a, b) > 0
    mix = .55
    L = mix*x+(1-mix)*y
    r = mix*coherence(x)+(1-mix)*coherence(y)
    value = mix*g(x)+(1-mix)*g(y)
    uniform = g(min(L, sqrt(-log(r)/K)))
    assert coherence(L) < r < rstar and value > uniform
    assert abs(value-g(x)-a*(L-x)+b*(r-coherence(x))) < 1e-13
    for z in np.linspace(0, 30, 20001):
        assert g(z) <= value+a*(z-L)-b*(coherence(z)-r)+1e-12
    print(f"spacings {x:.8g}, {y}, first fraction {mix}, length {L:.8g}, "
          f"coherence {r:.8g}, success {value:.8g} vs {uniform:.8g}")


if __name__ == "__main__":
    mp.mp.dps = 36
    likelihood()
    spacing()
    print("PASS dilation information, finite-band inversion and two-spacing support")
