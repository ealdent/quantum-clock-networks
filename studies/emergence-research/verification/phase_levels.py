"""Quadrature and matched-marginal checks for the level-gap criterion."""
from math import comb, exp, factorial, lgamma, log, pi, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.special import eval_hermite, j0, y0, j1, y1
from logclock import blur_kernel
from phase_lock import phase


def element(n, j):
    # Level n to level n+2j. DLMF Laguerre connection identity.
    l, r = divmod(n, 2)
    def h(i):
        return lgamma(i+r+.5)-lgamma(i+1)
    return (-1)**(j+1)*exp(.5*(h(l)-h(l+j)))/(2*j)


def direct(n, j):
    k = n+2*j
    normal = 2/sqrt(pi*2**(n+k)*factorial(n)*factorial(k))
    def value(x):
        return normal*eval_hermite(n, x)*eval_hermite(k, x)*exp(-x*x)*log(x)
    return quad(value, 0., 1., epsabs=2e-12)[0]+quad(value, 1., 16., epsabs=2e-12)[0]


def spectrum():
    m = 0.
    for n in range(12):
        for j in range(1, 13):
            e = element(n, j)
            m = max(m, abs(direct(n, j)-e))
            assert 4*j**3*e**4 <= 1+1e-12
    print("144 real Hermite integrals, maximum absolute residual", m)
    assert m < 2e-11


def higher(X=128.):
    # All displacement components have the same two populations.
    # Off-diagonals derived from the packet displacement, not from
    # the exact unknown slice. Take epsilon=X^-2.
    d = np.linspace(-.5, .5, 1537)[1:-1]
    f = np.exp(-1/(1-4*d*d))
    f /= f.sum()
    z = phase(j0, y0, X*np.exp(d))[0]
    t = np.linspace(-30., 30., 601)
    w = blur_kernel(t, pi)*(t[1]-t[0])
    assert abs(w.sum()-1) < 1e-9
    js = (1, 2, 3, 5, 9)
    off = []
    for j in js:
        coeff = sqrt(comb(2*j, j))/2**j*direct(0, j)
        assert abs(coeff-(-1)**(j+1)/(2*j)) < 1e-11
        u = z**j
        c = (u-f@u)/(2*(1+abs(f@u)))
        assert abs(f@c) < 1e-12 and max(abs(c)) <= .5+1.e-12
        off.append(coeff*c)
    v = np.zeros(len(js))
    for i in np.array_split(np.arange(len(d)), 12):
        x = X*np.exp(d[i, None]+t[None, :]/X**2)
        q = phase(j0, y0, x)[0].conj()
        p = phase(j1, y1, x)[0].conj()
        for a, j in enumerate(js):
            v[a] += 2*np.real((f[i]*off[a][i])@((p**j-q**j)@w))
    print("gap | largest invisible degree | fixed bias relative to product | limit")
    for j, bias in zip(js, v):
        expected = -1/j if j % 2 else 0.
        print(f"{2*j:3} {2*j-1:4} {bias: .9g} {expected: .9g}")
        assert abs(bias-expected) < .005


if __name__ == "__main__":
    spectrum()
    higher()
