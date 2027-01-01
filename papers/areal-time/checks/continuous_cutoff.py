"""Continuous clock, hard spectral limit. Dirichlet basis and mesh checks.

The eigenvalues are variational upper estimates of the minimum squared
speed, not certified enclosures. Use high precision for the exponentially
small tail, whose quadratic form is the difference of large matrices.
"""
from functools import lru_cache
from math import pi
import mpmath as mp
import numpy as np


@lru_cache(None)
def basis(n, odd, digits):
    # Fourier moduli on the positive half-line, for the squared norm
    # on the whole line. Individual basis signs are immaterial.
    p = mp.pi
    a = [p*(j+1 if odd else j+mp.mpf(".5")) for j in range(n)]
    # Integrals of |frequency| in the sine or cosine Dirichlet basis.
    # Partial fractions, then shift by the basis wavenumber to get
    # the finite part integral of sin(x)^2 / x.
    v = [(mp.log(2*t)-mp.ci(2*t))/2 for t in a]
    d = mp.matrix(n)
    for i, s in enumerate(a):
        d[i, i] = 2*(s*mp.si(2*s)-1)/p
        for j in range(i):
            t = a[j]
            d[i, j] = d[j, i] = 4*s*t/p*(v[i]-v[j])/(t*t-s*s)
    return a, d


@lru_cache(None)
def gauss(k, digits):
    return mp.gauss_quadrature(k, "legendre")


def price(c, n, odd=False, k=64, digits=40, shape=False):
    with mp.workdps(digits):
        c = mp.mpf(c)
        a, d = basis(n, odd, digits)
        m = mp.diag([s*s+c*c for s in a])-2*c*d
        # Remove the central band of (|frequency|-c)^2.
        if c:
            ft = mp.matrix(k, n)
            t, w = gauss(k, digits)
            for i in range(k):
                x = (1+t[i])*c/2
                b = 2*(mp.sin(x) if odd else mp.cos(x))*(c-x)*mp.sqrt(w[i]*c/(2*mp.pi))
                for j, s in enumerate(a):
                    ft[i, j] = b*s/(s*s-x*x)
            m -= ft.T*ft
        if not shape:
            return mp.eigsy(m, eigvals_only=True)[0]
        assert not odd and c > 0
        eig, coeff = mp.eigsy(m)
        # Compare in time with the normalized Gaussian of width c^(-1/2).
        x, w = np.polynomial.legendre.leggauss(224)
        f = np.cos(x[:, None]*np.array(a, dtype=float)) @ (
            np.array(coeff[:, 0].tolist(), dtype=float).ravel()*(-1.)**np.arange(n))
        gauss_time = (float(c)/pi)**.25*np.exp(-float(c)*x*x/2)
        norm = np.dot(w, f*f)
        assert abs(norm-1) < 2.e-12
        return eig[0], np.sqrt(max(0., 2-2*abs(np.dot(w*f, gauss_time))))


def leading(c):
    return 4*mp.sqrt(mp.pi*c)*c*c*mp.exp(-2*c-8*mp.catalan/mp.pi)


def edge_response(c):
    t, w = np.polynomial.legendre.leggauss(42)
    x, w = c*t, w*c

    def kernel(a, b):
        return np.sinc((a[:, None]-b)/pi)/pi

    v = np.sqrt(w)
    lam, g = np.linalg.eigh(kernel(x, x)*np.outer(v, v))
    top = lam[-1]
    border = kernel(np.array([-c, c]), x) @ (v*g[:, -1])
    J = pi/(2*np.sqrt(top))*np.dot(border, border)
    coef = 3*(J/2)**(2./3.)
    ratios = []
    for u in (1.e3, 1.e5, 1.e7):
        # Resolve the boundary layer by a tangent change of variable.
        scale = np.sqrt(top/u)
        z = np.arctan(2/scale)*(t+1)/2
        r = c+scale*np.tan(z)
        h = w/c*scale*np.arctan(2/scale)/2/np.cos(z)**2
        y, mass = np.r_[-r, x, r], np.r_[h, w, h]
        matrix = kernel(y, y)*np.sqrt(np.outer(mass, mass))
        excess = np.maximum(abs(y)-c, 0)**2
        _, vectors = np.linalg.eigh(matrix-u*np.diag(excess))
        psi = vectors[:, -1]
        cost = np.dot(psi*psi, excess)
        gain = psi @ matrix @ psi-top
        ratios.append(gain/(cost**(1./3.)*coef))
    assert abs(ratios[-1]-1) < .008
    assert abs(ratios[-1]-1) < abs(ratios[0]-1)
    print(f"band {c:g}  base={top:.8f}  B^(2/3) coefficient={coef:.8f}  "
          f"numerical/predicted={ratios[-1]:.6f}")


def mesh():
    n, p, c = 180, 7., 1.65
    rng = np.random.default_rng(615553)
    theta = np.array([-c, -.26, .5, c])
    phi = np.linspace(-pi, pi, 2*n, endpoint=False)
    j = np.arange(n)
    cols = rng.normal(size=(n, 4))+1j*rng.normal(size=(n, 4))
    cols /= np.linalg.norm(cols, axis=1, keepdims=True)
    out = cols*np.exp(-1j*np.outer(j, theta)/p)
    coeff = np.exp(1j*np.outer(phi, j)) @ out
    law = abs(coeff)**2/(n*len(phi))
    assert abs(law.sum()-1) < 1.e-14
    speed = (np.linalg.norm(np.diff(cols, axis=0))**2+2)*p*p/n
    chord = (2*p*np.sin((phi[:, None]-theta/p)/2))**2
    assert abs(np.sum(chord*law)-speed) < 2.e-12
    paid = np.maximum(2*p*abs(np.sin(phi/2))-c, 0)**2
    assert np.max(paid[:, None]-chord) < 1.e-12
    R = p**(1./3.)
    low = abs(p*phi) <= R
    assert np.max(np.maximum(abs(p*phi[low])-c, 0)**2-paid[low]) <= R**4/(2*p*p)
    G = np.linalg.qr(rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4)))[0]
    answers = np.array([0, 31, 80, 142])
    F = (coeff @ G)*np.exp(-1j*np.outer(phi, answers))
    sampled = np.exp(1j*np.outer(j-n, phi)) @ F/len(phi)
    for i, y in enumerate(answers):
        rows = y-(j-n)
        keep = rows < n
        assert np.max(abs(sampled[keep, i]-(out @ G)[rows[keep], i])) < 2.e-12


def main():
    mesh()
    assert abs(float(price(0, 8))-(pi/2)**2) < 1.e-14
    a = float(mp.si(mp.pi)-2/mp.pi)
    step = 1.e-5
    slope = (pi/2-float(mp.sqrt(price(step, 16))))/step
    assert abs(slope-2*a/pi) < 1.e-5
    print(f"small-band speed saving per unit bandwidth={slope:.7f}")
    for c in (.6, 1., 2.):
        edge_response(c)
    # Precision and dimension checks have different meanings. The n=48
    # result still has a one-sided truncation error at large bandwidth.
    previous = 5.
    distance = 3.
    for c in (2, 4, 8, 16, 32):
        a = price(c, 24, digits=52, k=84)
        b, err = price(c, 48, digits=52, k=84, shape=True)
        ratio = float(b/leading(c))
        assert 0 < b <= a and 1 < ratio < previous
        assert err < distance
        print(f"band {c:2d}  squared speed={float(b):.9g}  "
              f"ratio to leading={ratio:.5f}  Gaussian L2 error={err:.5f}", flush=True)
        previous, distance = ratio, err
    assert previous < 1.25 and distance < .2
    refined = price(32, 24, digits=62, k=100)
    assert abs(float((a-refined)/a)) < 1.e-13
    print("sample interpolation and spectral concentration checks OK")


if __name__ == "__main__":
    main()
