"""Long-clock success below vacuum resolution.

Check the continuum amplitudes by quadrature. Independently form finite
Gram matrices and test the square-root measurement against the Fourier
upper bound. All input phases belong to the limiting experiment.
"""
from math import atan, pi, sqrt
import numpy as np

FULL = pi/sqrt(3)


def moments(a):
    j = atan(pi/a)/(pi*a)
    m = (j+1/(pi*pi+a*a))/(2*a*a)
    return sqrt(j/m-a*a), j*j/m, 2*sqrt(j/m-a*a)*j


def parameter(s):
    assert 0 < s < FULL
    lo, hi = s, s+pi*sqrt(s/(FULL-s))
    for _ in range(65):
        a = (lo+hi)/2
        if moments(a)[0] < s:
            lo = a
        else:
            hi = a
    return (lo+hi)/2


def midpoint(size):
    return (np.arange(size)+.5)*(2*pi/size)-pi


def profiles():
    t = midpoint(1 << 17)
    params = np.geomspace(.01, 100., 501)
    x, y, slope = np.array([moments(a) for a in params]).T
    assert np.min(np.diff(x)) > 0 and np.min(np.diff(y)) > 0
    assert np.max(np.diff(slope)) < 0
    for e in (1., 2., 3., 4., 5., 6., 2*pi, 7.):
        a = parameter(e/4)
        s, p, m = moments(a)
        assert abs(s-e/4) < 1.e-12
        # Normalize numerically without using the formulas for either integral.
        raw = 1/(a*a+t*t)
        f = raw/np.sqrt(np.mean(raw**2))
        assert abs(np.mean(f)**2-p) < 1.e-10
        assert abs(np.mean((t*f)**2)-s*s) < 3.e-10
        assert np.min(p + m*(x-s) - y) > -1.e-10
        print(f"e={e:.7f}  a={a:.8f}  predicted success={p:.10f}")
    assert abs(moments(parameter(pi/2))[1]-.978368283280495) < 2.e-13


def finite(p, t, n):
    # Entry (j,k) is E exp(i(j-k)t). Use the actual positive square
    # root including off-diagonal entries for the finite receiver.
    offsets = np.arange(n)
    moments = np.exp(1j*np.outer(offsets, t)) @ p
    gram = np.where(offsets[:, None] >= offsets,
                    moments[np.abs(offsets[:, None]-offsets)],
                    moments[np.abs(offsets[:, None]-offsets)].conj())
    eigen, u = np.linalg.eigh(gram)
    assert np.min(eigen) > -5e-12
    root = (u*np.sqrt(np.maximum(eigen, 0))) @ u.T.conj()
    measured = float(np.mean(np.diag(root).real**2))
    # Compute the blurred angle moment exactly from the Fourier series
    # of angle squared. It truncates because the density has degree n-1.
    k = offsets[1:]
    blurred = pi*pi/3 + 4*np.sum((-1.)**k*(1-k/n)*moments[1:].real/k**2)
    assert 0 < blurred <= np.dot(p, t**2) + pi*pi/(2*n) + 2e-12
    return measured, float(blurred)


def compare():
    for e in (2., 4., 2*pi):
        a = parameter(e/4)
        s, pred, slope = moments(a)
        previous = 1.e10
        for n in (8, 32, 128, 256):
            t = midpoint(2*n)
            p = (a*a+t*t)**(-2)
            p /= np.sum(p)
            canonical = float(np.mean(np.sqrt(len(t)*p))**2)
            sqrt_success, second = finite(p, t, n)
            upper = (second+a*a)*atan(pi/a)/(pi*a)
            assert sqrt_success <= upper+1e-12
            assert canonical <= upper+1e-12
            assert upper <= pred + (second-s*s)*slope/(2*s) + 1e-12
            gap = abs(upper-pred)
            assert gap < .6*previous
            previous = gap
            print(f"e={e:.4g} n={n:3d}  flat={canonical:.8f}  "
                  f"square root={sqrt_success:.8f}  upper={min(1.,upper):.8f}")
        assert abs(canonical-pred) < 5e-6
        assert abs(sqrt_success-pred) < .005
        assert abs(upper-pred) < .01
    # Highly singular, unsymmetric, including an atom at the cut.
    extra = [(np.array([1.]), np.array([pi])),
             (np.array([.81, .03, .16]), np.array([-.8, .99, 2.7]))]
    for p, t in extra:
        for n in (2, 7, 50):
            measured, second = finite(p, t, n)
            for a in (.1, .7, 2., 20.):
                assert measured < (a*a+second)*atan(pi/a)/(pi*a)+1e-12


def neighbor():
    t = midpoint(1 << 16)
    for r in (.0, .2, .5, .84, .95, .999):
        b = 1/(1-r*np.cos(t))
        b /= np.sqrt(np.mean(b**2))
        assert abs(np.mean(b**2*np.cos(t))-r) < 1e-12
        assert abs(np.mean(b)**2-sqrt(1-r*r)) < 1e-12
    print("Zero leading energy, fixed mean neighbor overlap: passed")


if __name__ == "__main__":
    profiles()
    compare()
    neighbor()
