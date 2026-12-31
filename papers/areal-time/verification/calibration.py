"""Independent high-precision checks for the exact critical gain limit."""
from __future__ import annotations

import mpmath as mp

from vacua import transported


def log_precision(theta, k, exact):
    z = theta / k**2
    return mp.log(transported(z)[0]) if exact else mp.log1p(z/4)/2


def response(w):
    """Quadrature with log effective precision ratio w."""
    a = mp.exp(w)
    return mp.quad(lambda x: a*(1-x)/(a*(1-x)+x), [0, 1])


def critical(exact):
    eta, x = mp.mpf(".12"), mp.mpf("1.4")
    eps = lambda k: eta/k**2
    width = lambda k: mp.log1p(eps(k))-mp.log1p(-eps(k))
    log_r = lambda theta, k: log_precision(theta, k, exact)
    for k in (1, 3, 17, 101, 10001):
        # Equality of the full power laws at the separation 16 eta.
        y = x + 16*eta
        u = mp.tanh((log_r(y, k)-log_r(x, k))/2)
        assert 0 <= u <= eps(k)
        assert abs(log_r(y, k)-mp.log1p(u)-log_r(x, k)+mp.log1p(-u)) < mp.mpf("1e-69")
        # A separate pair of gains in each of the disjoint (k, 2k) blocks.
        y = x + 80*eta/3
        ratio = lambda z: log_r(z, k)-log_r(z, 2*k)
        f = (ratio(y)-ratio(x))/(width(k)+width(2*k))
        assert 0 < f <= 1
        u, v = [mp.tanh(f*width(j)/2) for j in (k, 2*k)]
        assert u <= eps(k) and v <= eps(2*k)
        w0 = ratio(x)+mp.log1p(v)-mp.log1p(-u)
        w1 = ratio(y)+mp.log1p(-v)-mp.log1p(u)
        assert abs(w0-w1) < mp.mpf("1e-69")
    name = "Hankel" if exact else "instantaneous"
    print("PASS symmetric two-label masks for", name)
    for wide in (False, True):
        scale, predicted = (48, 8*eta) if wide else (64, 40*eta/3)
        for sign in (-1, 1):
            # At the stipulated opposing endpoint gains the bias approaches
            # the corresponding signed limit. This uses the actual integral.
            for k in (101, 1001, 10001):
                ell = 2*k*k if wide else 2*k
                w = log_r(x, k)-log_r(x, ell)+mp.log1p(sign*eps(ell))-mp.log1p(-sign*eps(k))
                value = scale*k*k*(response(w)-mp.mpf(".5"))-x
                assert abs(value-sign*predicted) < 20/k**2
            print(f"  {'wide ' if wide else 'fixed'} k={k}, bias {float(value): .9f}, limit {float(sign*predicted): .9f}")


if __name__ == "__main__":
    with mp.workdps(110):
        critical(False)
        critical(True)
