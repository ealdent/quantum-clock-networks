"""A low-excitation clock-wave superposition tracking the Bessel phase.

Use a finite Fourier grid as a quadrature approximation to a smooth
positive-energy preparation. The score evaluated here is UNCLIPPED.
All matrix elements exist in the two-dimensional wave subspace.
"""
from math import pi, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.special import j0, y0, j1, y1


def phase(f, g, x):
    h = f(x)+1j*g(x)
    return h/h.conj(), pi*x/2*abs(h)**2


def matrix_check():
    def integrand(x):
        return 2*np.exp(-x*x)*np.log(x)*(2*x*x-1)/sqrt(2*pi)
    c = quad(integrand, 0., 1., epsabs=1e-12)[0]+quad(integrand, 1., 12., epsabs=1e-12)[0]
    assert abs(c-1/sqrt(2)) < 1e-11
    x = np.geomspace(.001, 3e4, 4000)
    p, r = phase(j0, y0, x)
    q, s = phase(j1, y1, x)
    assert np.max(abs(.5*(p*(q.conj()-p.conj())).real+1/(r*s))) < 1e-10


def prepare(X, extent, n):
    grid = np.arange(-n//2, n//2)*(2*extent/n)
    x = X*np.exp(grid)
    g = np.exp(-.25*(grid/.16)**2)
    u, _ = phase(j0, y0, x)
    target = np.array([g, g*u])
    target /= np.linalg.norm(target)
    # Inverse FFT analyzes the convention exp(-i E lambda).
    # Apply a C-infinity low pass over [-8X,8X]. Translating both
    # bands by 9X makes the support positive. The carrier cancels.
    en = 2*pi*np.fft.fftfreq(n, 2*extent/n)
    assert en.max() > 8*X
    t = np.clip(abs(en)/(4*X)-1, 0, 1)
    def bump(z):
        return np.exp(-1/np.maximum(z, 1e-9))
    mask = bump(1-t)/(bump(t)+bump(1-t))
    actual = np.fft.fft(mask*np.fft.ifft(target))
    actual /= np.linalg.norm(actual)
    err = np.linalg.norm(actual-target)
    a, b = actual
    mass = abs(a)**2+abs(b)**2
    purity = np.linalg.norm(actual@actual.conj().T)**2
    # Test both a fixed reading and uniform v on [1,2]. The constant
    # diagonal terms of the two log quadratures cancel exactly.
    idx = abs(grid) < 1.6
    assert sum(mass[~idx]) < 1e-10
    z = x[idx]
    off = (a.conj()*b)[idx]
    def bias(v):
        q, rq = phase(j0, y0, z*v)
        p, rp = phase(j1, y1, z*v)
        return .5*np.log(rp/rq)@mass[idx]+np.real((p.conj()-q.conj())@off)
    fixed = bias(1.)
    def sweep(nodes):
        y, w = np.polynomial.legendre.leggauss(nodes)
        return sum(weight*bias(1.5+.5*v) for weight, v in zip(w, y))/2
    avg = sweep(160)
    assert abs(sweep(216)-avg) < 1.e-8
    return np.array([err, grid@mass, grid**2@mass, purity, fixed, avg])


def matched_marginals(X):
    # A classical displacement mixture. Use a smooth compact bump on
    # [-.5,.5]. The bounded-energy packet in logclock is rescaled by
    # X^-2. Packet translations are coherent within each pure component.
    from logclock import blur_kernel
    d = np.linspace(-.5, .5, 1025)[1:-1]
    p = np.exp(-1/(1-4*d*d))
    p /= p.sum()
    z, _ = phase(j0, y0, X*np.exp(d))
    avg = p@z
    c = (z-avg)/(2*(1+abs(avg)))
    assert abs(p@c) < 1.e-13 and np.max(abs(c)) <= .5+1.e-13
    y = np.linspace(-35, 35, 1401)
    w = blur_kernel(y, pi)*(y[1]-y[0])
    assert abs(w.sum()-1) < 1.e-10
    base, interference = 0., 0.
    for rows in np.array_split(np.arange(len(d)), 12):
        x = X*np.exp(d[rows, None]+y[None, :]/X**2)
        q, rq = phase(j0, y0, x)
        s, rs = phase(j1, y1, x)
        base += .5*p[rows]@(np.log(rs/rq)@w)
        interference += np.real((p[rows]*c[rows])@((s.conj()-q.conj())@w))
    print(f"matched X={X}, biases +, product, -", base+interference, base, base-interference)
    assert interference < -.93 and abs(base) < .002


def check():
    matrix_check()
    for x in (32, 128):
        matched_marginals(x)
    print("X | packet error | center | second moment | wave purity | fixed bias | swept bias")
    for X in (16, 32, 64, 128):
        row = prepare(X, 7., 8192)
        alt = prepare(X, 9., 16384)
        print(f"{X:4}", " ".join(f"{val: .9g}" for val in row))
        assert np.max(abs(alt-row)) < 1e-7
        err, center, second, purity, fixed, avg = row
        assert err < .002 and abs(center) < 1e-5
        assert abs(second-.16**2) < .00001 and .5-1e-12 < purity < .501
        assert abs(fixed+1) < .005 and abs(avg) < .05


if __name__ == "__main__":
    check()
