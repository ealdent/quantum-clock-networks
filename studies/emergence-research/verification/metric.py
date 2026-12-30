"""Finite-band log-metric variances in the two real Gowdy towers.

Independent numerical check using Bessel waves and an exact endpoint
primitive. The data are theoretical second moments, with no sampling noise.
"""
from math import pi, log, sqrt
import numpy as np
from scipy.special import hankel1
import mpmath as mp
from gowdy import transfer


def carrier(w):
    """Return U-iV, U+iV for U=sqrt(pi*w/2)*H_0(w), V=dU/dw.

    Above 64 use the asymptotic series solely to prevent subtractive
    cancellation in U+iV. No such expansion enters the limit proof.
    """
    high = w >= 64
    lo = w[~high]
    hi = w[high]
    r = 1/hi
    m = np.ones(hi.shape, dtype=complex)
    term = m.copy()
    small = np.zeros_like(m)
    for j in range(1, 15):
        term *= (j-.5)**2/(2*1j*j)*r
        m += term
        small -= 1j*j*r*term
    oscillation = np.exp(1j*(hi-pi/4))
    u = np.sqrt(pi/2*lo)*hankel1(0, lo)
    v = u/(2*lo)-np.sqrt(pi/2*lo)*hankel1(1, lo)
    x, y = [np.empty(w.shape, dtype=complex) for _ in range(2)]
    x[~high], y[~high] = u-1j*v, u+1j*v
    x[high], y[high] = oscillation*(2*m-small), oscillation*small
    return x, y


def primitive(k, s, t, start):
    """Coefficient of the creation pair in t*H + (qp+pq)/4."""
    if t == s:
        return -1/(16*k*s)
    c, d = start
    p, b = carrier(k*t)
    m = (np.conj(c)*p-d*np.conj(b))/2
    n = (np.conj(c)*b-d*np.conj(p))/2
    return k*t*m*n/4-(m+n)**2/(64*k*t)


def exact(k, s, z):
    (a, b), (c, d) = transfer(k, s, z).tolist()
    x, y = a+1j*b, c+1j*d
    return k*z*(x*x+y*y)/4-x*x/(16*k*z)


def raw(k, s, z):
    (a, b), (c, d) = transfer(k, s, z).tolist()
    x, y = a+1j*b, c+1j*d
    return k*(x*x+(y-x/(2*k*z))**2)/4


def benchmark():
    mp.mp.dps = 65
    s = mp.mpf('1.125')
    for t in (mp.mpf('0.5'), mp.mpf('2.25')):
        for k in (1, 3, 12, 80, 128, 129, 501, 1024, 250_001, 1_000_003):
            assert abs(mp.diff(lambda u: exact(k, s, u), t)-raw(k, s, t)) < mp.mpf('1e-50')
            a = np.array([float(k)])
            est = primitive(a, float(s), float(t), carrier(a*float(s)))[0]
            assert k*abs(est-complex(exact(k, s, t))) < 3e-10, (k, t, est)


def experiment(s, t, d, low, high):
    """Take two consecutive changes, and one delayed by a full return."""
    total, part, adjacent, echo, shifted = 0., 0., 0j, 0j, 0j
    chunk = 65_536
    for first in range(0, high, chunk):
        k = np.arange(first+1, min(first+chunk, high)+1, dtype=float)
        start = carrier(k*s)

        def end(z):
            return primitive(k, s, z, start)

        left = end(t)
        right = end(t+d)
        step = right-left
        total += (abs(step)**2).sum()
        part += (abs(step[k <= low])**2).sum()
        adjacent += (step.conj()*(end(t+2*d)-right)).sum()
        echo += (step.conj()*(end(t+pi+d)-end(t+pi))).sum()
        shifted += (step.conj()*(end(t+.71+d)-end(t+.71))).sum()
    v, w = total/pi**2, part/pi**2
    return (32*pi*t*t*v/abs(d), 16*pi*pi*t*t*w/(low*d*d),
            sqrt(w/low)/(8*v), pi*w/(2*low*v), adjacent/total,
            (t+pi)/t*echo/total, shifted/total)


def show():
    benchmark()
    print("Endpoint primitive matches exact Bessel derivative and stable implementation")
    print("s, t, d, M, N, cusp, low, area, width, adjacent/F, normalized echo, non-echo/F")
    for s, t, sign in [(1.125, .5, 1), (.75, 1.375, -1)]:
        for j in (6, 9, 12, 15):
            d = sign*2.**(-j)
            low, high = 2**(2*j//3), 2**(j+2+j//3)
            f, g, area, width, adj, echo, other = experiment(s, t, d, low, high)
            print(s, t, d, low, high, f"{f:.6f} {g:.6f} {area:.7f} {width:.8f}",
                  f"{adj:.6f} {echo:.6f} {other:.6f}")
        assert abs(f-1)<.009 and abs(g-1)<.017
        assert abs(area/t-1)<.018 and abs(width/abs(d)-1)<.025
        assert abs(adj-sign*2j*log(2)/pi)<.012
        assert abs(echo-1)<.006 and abs(other)<.006


if __name__ == "__main__":
    show()
