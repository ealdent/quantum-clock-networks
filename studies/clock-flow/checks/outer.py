"""Cauchy means, outer factors, optimal noisy signals and the missing half-circle."""
import math

import numpy as np
from scipy.integrate import quad
from scipy.special import gammaln


def eta(k):
    x = k/(2*np.pi)
    return x*np.exp(2*(gammaln(x+.5)-gammaln(x+1)))


def factor(log_mod):
    a = np.fft.fft(log_mod)
    a[1:len(a)//2] *= 2
    a[len(a)//2+1:] = 0.
    return np.exp(np.fft.ifft(a))


def modular(k, n):
    t = np.arange(n)*(2*np.pi/n)
    # Values of the absolute weight and of the smooth quotient at its removable zero.
    vals = np.zeros(n)
    vals[1:] = abs(np.tanh(-.5*k*np.cos(t[1:]/2)/np.sin(t[1:]/2)))
    vals[0] = 1.
    q = vals/(2*abs(np.cos(t/2)))
    q[n//2] = k/4
    w = (1+np.exp(1j*t))*factor(np.log(q))
    assert abs(w.mean()-eta(k)) < 8.e-13
    assert np.max(abs(abs(w)-vals)) < 1.e-13
    assert np.linalg.norm(np.fft.fft(w)[n//2:])/n < 8.e-13
    return vals


def frontier(w, r):
    n = len(w)
    v = np.maximum(r, w)
    t = np.exp(np.log(v).mean())
    s = t/r
    D = np.mean((t/v)**2)-1.
    C = t/(s*s-1-D)
    p = factor(np.log(t/v))
    density = C*(s*s/p-p.conj())
    assert np.max(abs(density[w <= r])) < 5.e-12
    active = w > r
    assert abs(np.sum(abs(density[active])/w[active])/n-1) < 3.e-12
    moments = np.fft.ifft(density)
    measured = np.linalg.norm(moments[1:n//2])
    alpha = C*(s*s-1)
    eps = C*np.sqrt(D)
    assert abs(moments[0]-alpha) < 5.e-8
    assert abs(measured-eps) < 2.e-7
    assert abs(moments[0]-t-measured*np.sqrt(D)) < 2.e-7
    return eps, alpha


if __name__ == "__main__":
    for kappa in [.1, 1., np.pi, 2*np.pi, 12.]:
        log_integral = quad(lambda u: np.log(np.tanh(.5*kappa*np.tan(u))),
                            0, np.pi/2, epsabs=2.e-12, epsrel=1.e-12)[0]
        assert abs(np.exp(2*log_integral/np.pi)-eta(kappa)) < 2.e-12
        w = modular(kappa, 2**17)
        for r in [.06, .2, .5, .8]:
            frontier(w, r)

    n = 2**19
    kappa = 1.
    eps, alpha = frontier(modular(kappa, n), .001)
    c = 4/(np.pi*kappa)
    assert abs((alpha/eta(kappa)-1)/eps**(2/3)/(3*(c*c/2)**(1/3))-1) < .01

    # The semicircle factor has discontinuous boundary modulus. Use the
    # closed boundary formula p(z)=exp(2 log(r) arctan(z)/pi) on cos(t)>0.
    t = (np.arange(n)+.5)*(2*np.pi/n)
    z = np.exp(1j*t)
    allowed = np.cos(t) > 0
    for r in [.1, .35, .86]:
        p = np.exp(2*np.log(r)*np.arctan(z)/np.pi)
        assert np.max(abs(abs(p)-np.where(allowed, np.sqrt(r), 1/np.sqrt(r)))) < 4.e-10
        density = 2*r**1.5/(1-r*r)*(1/(r*p)-p.conj())
        assert abs(np.mean(abs(density))-1) < 1.e-11
        moments = np.fft.ifft(density)
        eps = np.linalg.norm(moments[1:n//2])
        assert abs(eps-np.sqrt(2)*r/(1+r)) < .0001
        assert abs(abs(moments[0])**2-2*np.sqrt(2)*eps+2*eps*eps) < .0002
    print("5 gamma identities, 21 weighted extremizers, small-noise exponent and 3 semicircle extremizers")
