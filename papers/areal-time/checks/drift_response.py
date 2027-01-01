"""Small-speed directions in Appendix D on a midpoint grid.

The discrete derivative cost uses the Hellinger distance between full laws at
neighboring locations, including the Gaussian width, with no linearization.
"""
from math import sqrt
import numpy as np
from squared_error import root


def primitive(f):
    """The centered primitive on interior edges, with endpoints zero."""
    return np.cumsum(f-f.mean())[:-1]/len(f)


def integral(g):
    """A mean-zero antiderivative on the cell centers."""
    a = np.cumsum(np.concatenate(([0.], g)))/(len(g)+1)
    return a-a.mean()


def action(p, q):
    # The two components have disjoint radii. At the positive radius,
    # the inner product of normal square roots is (2*s*s'/(q+q'))^0.5.
    x = np.diff(np.sqrt(q))**2/(q[:-1]+q[1:])
    dist = -2.*np.expm1(.5*np.log1p(-x))
    return len(p)*np.sum(np.diff(np.sqrt(p))**2+np.diff(np.sqrt(1.-p))**2
                         + np.sqrt(p[:-1]*p[1:])*dist)


def compare(e, n=8000):
    d2 = np.exp(-2.*(np.arange(n)+.5)/n)
    l0 = 1./d2

    def contact(r):
        l = 1./(d2+4.*r*r)
        return (l0-l-8.*r*r*l*l).mean() >= 0.

    star = root(contact, .01, 1.)
    r = max(.25*e, star)
    rho = .25*e/r
    l = 1./(d2+4.*r*r)
    f = primitive(l-l0)
    g = primitive(l*l)
    weights = rho*(1.-rho)*f @ f/n
    widths = 32.*rho*r**4*g @ g/n
    coeff = sqrt(weights+widths)
    a = integral(f/coeff)
    b = integral(-4.*g/coeff)
    assert abs((rho*(1.-rho)*a*(l-l0)-8.*rho*r**4*b*l*l).mean()+coeff) < 1.e-12
    baseline = (1.-rho)*l0+rho*l
    print(f"e={e:.6f} rho={rho:.6f} 2T={2.*coeff:.8f} "
          f"width contribution to T^2={widths/(weights+widths):.4%}")
    errors = []
    for eps in (.002, .0002, .00002, .000002):
        p = rho+2.*eps*rho*(1.-rho)*a
        q = r*r+4.*eps*r**4*b
        q += (rho*r*r-np.mean(p*q))/rho
        assert 0. < p.min() <= p.max() <= 1. and q.min() > 0.
        assert abs(np.mean(p*(2.*r+2.*q/r))-e) < 1.e-12
        speed = sqrt(action(p, q))
        risk = (1.-p)*l0+p/(d2+4.*q)
        gain = (baseline-risk).mean()/speed
        errors.append(abs(1.-gain/(2.*coeff)))
        if eps == .000002:
            print(f"  measured gain per speed={gain:.8f} ratio={gain/(2*coeff):.7f}")
    assert np.all(np.diff(errors) < 0.)
    assert errors[-1] < .001
    return 2.*coeff, 4.*star


if __name__ == "__main__":
    _, threshold = compare(.2)
    for budget in (.57*threshold, threshold, 1.6*threshold, 2.):
        coarse, _ = compare(budget)
        fine, _ = compare(budget, 16000)
        assert abs(coarse-fine) < 2.e-8
