"""Check the coefficient in the large-action asymptotic in Appendix C.

Direct quadrature of finite-width preparations. This tests the upper bound
and the predicted scaling, not optimality or physical realizability.
"""
from math import log, pi, sqrt
import numpy as np
from squared_error import allocated


def kernel(p=32):
    # Compact H1 amplitudes g proportional to (1-z^2/k^2)^p.
    k = sqrt(4*p+3)
    u, weight = np.polynomial.legendre.leggauss(128)
    z = k*u
    prob = weight*(1.-u*u)**(2*p)
    prob /= prob.sum()
    score = -2*p*u/(k*(1.-u*u))
    ig = prob @ (score*score)
    assert abs(prob @ z**2-1.) < 1.e-12
    assert abs(ig-p*(2*p+.5)/(k*k*(2*p-1))) < 1.e-12
    return z, prob, score, ig


def check(alpha, precision, w=2.):
    z, prob, score, ig = kernel()
    t0 = max(0., 2.*log(alpha)/(3.*w))
    eps = precision**(-1.5) if t0 > 0. else 0.
    assert t0+eps < 1.
    grid, weights = np.polynomial.legendre.leggauss(80)
    times = []
    dt = []
    # Integrate the switch and the ordinary part separately.
    for left, right in ((t0, t0+eps), (t0+eps, 1.)):
        if right > left:
            times.extend(left+.5*(1.+grid)*(right-left))
            dt.extend(.5*(right-left)*weights)
    t = np.array(times)
    dt = np.array(dt)
    d2 = np.exp(-w*t)
    a = 2.*allocated(np.sqrt(d2), alpha)
    assert np.all(a > 0.) and np.all(a*a >= d2)
    assert abs(4.*a/(d2+a*a)**2-alpha).max() < 1.e-12
    den = 3.*a*a-d2
    v = 2.*w*a*d2/den
    k = den/(4.*a*a*(d2+a*a)**2)
    k2 = 3.*sqrt(alpha)/(8.*a**2.5)-alpha*d2/(4.*a**3)
    assert abs(k-k2).max() < 1.e-12
    big_s = dt @ (np.sqrt(k)*v)
    s = np.sqrt(big_s*ig*v/np.sqrt(k))
    dd = 6.*a*v+w*d2
    dlv = v/a-w-dd/den
    dlk = dd/den-2.*v/a-2.*(2.*a*v-w*d2)/(a*a+d2)
    dls = .5*(dlv-.5*dlk)
    # A fixed H1 bump for adjusting the price away from any switch.
    start = .5*(1.+t0)
    turn = np.maximum(t-start, 0.)/(1.-start)
    bump = np.sin(pi*turn)**2
    dbump = pi*np.sin(2.*pi*turn)/(1.-start)
    active = np.ones_like(t)
    if eps:
        active = np.sin(.5*pi*np.minimum(1., (t-t0)/eps))**2
    radius = a[:, None]+np.outer(s/precision, z)
    assert radius.min() > 0.
    q = .25*(2.*np.sqrt(radius/alpha)-d2[:, None])
    assert q.min() > 0.
    target = dt @ (2.*a)
    weight = np.outer(dt*active, prob)
    price = np.sum(weight*(radius+4.*q/radius))
    delta = (target-price)/np.sum(weight*4.*bump[:, None]/radius)
    q += (delta*bump)[:, None]
    assert q.min() > 0.
    price = np.sum(weight*(radius+4.*q/radius))
    assert abs(price-target) < 1.e-12
    # Compute the derivative at fixed A before integrating over z.
    dq = .25*w*d2+delta*dbump
    lr = -np.outer(precision*v/s, score)-np.outer(dls, .5+z*score)
    action = np.sum(weight*(lr*lr+.125*(dq[:, None]/q)**2))
    if eps:
        action += .25*pi*pi/eps
    loss = (active*((1./(d2[:, None]+4.*q)) @ prob)
            +(1.-active)/d2-1./(d2+a*a))
    # Use the exact nonnegative gaps of the augmented objective so that
    # two O(1) risks need not be subtracted to recover an O(C^-2) gap.
    h2 = d2+a*a
    y = np.sqrt(radius/a[:, None])
    shift = np.outer(s/precision, z)/(a[:, None]*(1.+y))
    radial = shift**2*(a[:, None]**2*y*(y+2.)-d2[:, None])/(y*h2[:, None])**2
    variance = (4.*delta*bump[:, None])**2/(
        (y*h2[:, None])**2*(d2[:, None]+4.*q))
    dark = a*a*(a*a-d2)/(d2*h2*h2)
    assert radial.min() >= 0. and dark.min() >= 0.
    diff = dt @ (active*((radial+variance) @ prob)+(1.-active)*dark)
    assert abs(diff-dt @ loss) < 1.e-13
    ratio = 4.*action*diff/big_s**2
    assert ratio > 0.
    print(f"alpha={alpha:g} e={target:.6f} switch={t0:.4f} "
          f"C={sqrt(action):.4f} C^2 gap={action*diff:.9f} "
          f"limit={.25*big_s**2:.9f} ratio={ratio:.6f}")
    return ratio, 4.*ig


if __name__ == "__main__":
    for price in (.5, 3., 12.):
        values = [check(price, p) for p in (100, 1600, 6400, 102400, 1638400)]
        err = np.abs(np.subtract(*np.array(values).T))
        assert np.all(np.diff(err) < 0.) and err[-1] < .005
