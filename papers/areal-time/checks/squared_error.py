"""Stress checks for the continuous squared-error argument.

Use direct matrix polar decomposition with a synthetic smooth phase,
independent of the Hankel flow. This checks the error-tail mechanism
and constants, not the semiclassical approximation.
"""
from math import exp, pi, sqrt
import numpy as np


def timing():
    rng = np.random.default_rng(14353)
    for m in (2, 7, 30):
        for p in (1, 2, 5, 10):
            v = rng.normal(size=(m, 11))+1j*rng.normal(size=(m, 11))
            v *= rng.lognormal(size=(m, 1))
            v *= sqrt(m)/np.linalg.norm(v)
            y = rng.uniform(-1, m/p+1, v.shape[1])
            u2 = np.sum(np.abs((y-np.arange(m)[:, None]/p)*v)**2)/m
            diff = np.diff(v, axis=0, prepend=np.zeros((1, 11)),
                           append=np.zeros((1, 11)))
            d2 = p*p*np.linalg.norm(diff)**2/m
            assert 1. < d2*(4*u2+1/(p*p))
            for d in (.0, .3, 1., 2.4):
                q = exp(-.125*(d/p)**2)
                measured = 2*p*p*(1-q*np.vdot(v[1:], v[:-1]).real/m)
                assert abs(measured-q*d2-2*p*p*(1-q)) < 1e-11
                assert measured <= d2+d*d/4+1e-10
    print("Summation by parts, endpoint terms and Gaussian affinities passed")


def distorted(period, epsilon):
    # A Fourier integral measurement with a smooth, nonlinear phase.
    # The derivative perturbation can be small while the phase is large.
    h = 6./period
    delta = 2*pi/period
    n = int(10./delta)
    phi = np.arange(-n, n+1)*delta
    b = np.exp(-.5*phi**2)
    b /= np.linalg.norm(b)
    # Unperturbed squared error is 1/2 and input rms frequency is 1/sqrt(2).
    assert abs(np.linalg.norm(b*phi)**2-.5) < 1e-12
    y = (np.arange(8*n+4)/(8*n+4)-.5)*period

    def phase(t):
        z = h*np.atleast_1d(t)[:, None]
        return epsilon*np.sin(z*pi/3)*np.sin(1.8*phi)[None, :]/h

    u = np.exp(1j*(np.outer(y, phi)+phase(y)))/sqrt(len(y))
    s = u.T.conj() @ u
    lam, v = np.linalg.eigh(s)
    assert np.min(lam) > .6 and np.max(lam) < 1.5
    polar = u @ ((v/np.sqrt(lam)) @ v.T.conj())
    polar_err = np.max(abs(polar.T.conj() @ polar-np.eye(len(phi))))
    assert polar_err < 1.e-12
    x = period*np.array([0., .06, .127, .213])
    signal = b*np.exp(-1j*(np.outer(x, phi)+phase(x)))
    corrected = np.abs(polar @ signal.T)**2
    bare = np.abs((np.exp(1j*np.outer(y, phi))/sqrt(len(y))) @ signal.T)**2
    assert np.max(abs(corrected.sum(axis=0)-1)) < 1.e-12
    e2 = (y[:, None]-x)**2
    mse = (e2*corrected).sum(axis=0)
    naive = (e2*bare).sum(axis=0)
    tail = (e2*corrected*(e2 > 36)).sum(axis=0)
    print(f"P={period:3d} phase={np.max(abs(phase(x))):.3f}  "
          f"raw max={naive.max():.5f} polar max={mse.max():.5f}  "
          f"polar square loss past six steps={tail.max():.4g}")
    return np.max(abs(mse-.5)), naive.max(), tail.max()


def experiment():
    # Phase error grows like the square root of the period.
    results = np.array([distorted(p, .45/sqrt(p)) for p in (40, 80, 160, 320)])
    assert np.all(np.diff(results[:, 0]) < 0.)
    assert np.all(np.diff(results[:, 1]) > 0.)
    assert results[-1, 1] > 1.
    assert np.max(results[:, 2]) < 1.e-5
    assert results[-1, 0] < .06

def f(t):
    return 1./(1.+t*t)


def contact(y):
    kappa = (sqrt(5.)-1.)/2.
    if y*y >= kappa:
        return y*(1-y*y), 0.
    t = sqrt(1.+1./y**2)-1.
    return y*t*t, sqrt(max(0., (t*t+t-1)/(t+2)))


def root(test, lo, hi):
    """Find the switch from false to true."""
    for _ in range(75):
        mid = (lo+hi)/2.
        if test(mid):
            hi = mid
        else:
            lo = mid
    return .5*(lo+hi)


def optimal(a, d):
    """Scaled excitation and departure are both strictly positive."""
    if a < 1.:
        y0 = root(lambda y: y-contact(y)[0] >= a, sqrt(1./3.), 1.)
        if d < contact(y0)[0]:
            def b2(y):
                c, x = contact(y)
                rho = a/(y-c)
                return (1.-rho)*x*x + rho*c*c
            y = root(lambda y: b2(y) <= d*d, y0, 1.)
            c, x = contact(y)
            rho = a/(y-c)
            return y, c, x, rho
    return a+d, d, 0., 1.


def envelope():
    y_grid = np.linspace(sqrt(1./3.), 1., 1001)
    cs, xs = np.array([contact(y) for y in y_grid]).T
    assert (np.diff(cs) < 0.).all() and (np.diff(xs) <= 0.).all()
    assert (xs <= cs+1.e-13).all()
    t = np.linspace(0., 5., 5021)
    for y, c, x in zip(y_grid[1:-1], cs[1:-1], xs[1:-1]):
        lam = 2*y*f(y)**2
        mu = lam/(2*c)
        target = f(y)+lam*(y-c)+mu*c*c
        v = np.minimum(c, t)
        assert abs(f(x)+mu*x*x-target) < 2.e-15
        assert (f(t)+lam*(t-v)+mu*v*v-target).min() > -1.e-13
    for a in (.04, .25, .45, .6, .95, 1., 1.5):
        for d in (.002, .05, .2, .4, .8):
            y, c, x, rho = optimal(a, d)
            assert 0 < rho <= 1 and 0 <= x <= c <= y
            assert abs(rho*(y-c)-a) < 1.e-14
            assert abs(rho*c*c+(1.-rho)*x*x-d*d) < 1.e-14
            risk = (1.-rho)*f(x)+rho*f(y)
            lam = 2*y*f(y)**2
            mu = lam/(2*c)
            v = np.minimum(c, t)
            lower = (f(t)+lam*(t-v-a)+mu*(v*v-d*d)).min()
            assert lower+1.e-13 >= risk >= lower-1.e-6
            if rho < 1.:
                assert risk < f(a+d)
            if a == .25:
                print(f"A={a:g} D={d:g} rho={rho:.6f} x={x:.6f} "
                      f"c={c:.6f} y={y:.6f} risk={risk:.6f} single={f(a+d):.6f}")


def allocated(d, alpha):
    out = np.zeros_like(d)
    on = d**(-3) > alpha
    z = d[on]
    low, high = .5*z, np.full_like(z, (1./(2*alpha))**(1./3.))
    for _ in range(64):
        mid = .5*(low+high)
        test = 8.*mid/(z*z+4.*mid*mid)**2 >= alpha
        low, high = np.where(test, mid, low), np.where(test, high, mid)
    out[on] = .5*(low+high)
    return out


def varying():
    # Work at a fixed multiplier, so the target mean is obtained without
    # having to invert the jumps of a finite midpoint quadrature.
    t = (np.arange(2400)+.5)/2400.
    d = np.exp(-t)
    for alpha in (12., 3., .5, .02):
        r = allocated(d, alpha)
        assert np.min(np.diff(r)) >= 0.
        risk = (1./(d*d+4.*r*r)).mean()
        # Independent mixtures must pay at least the minimum averaged
        # Lagrangian. Linear interpolation error is at most spacing^2/8
        # times sup |R''|, and |R''| <= 8/d^4. It is increasing beyond maxi.
        maxi = max(1., (1./(2*alpha))**(1./3.))
        grid = np.linspace(0., maxi, 20001)
        vals = []
        for rr in np.array_split(grid, 50):
            vals.extend((1./(d[:, None]**2+4.*rr**2)).mean(axis=0)
                        + alpha*(rr-r.mean()))
        cert = min(vals)-(d**(-4)).mean()*(maxi/20000.)**2
        assert cert > risk
        print(f"alpha={alpha:g} e={4*r.mean():.6f} active={(r>0).mean():.4f} "
              f"variable={risk:.6f} independent>={cert:.6f} (midpoints)")


if __name__ == "__main__":
    timing()
    envelope()
    varying()
    experiment()
