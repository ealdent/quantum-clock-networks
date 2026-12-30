"""Independent matrix checks for DYNAMICS, ESTIMATOR and OPERATOR.
Use finite ladders with both boundaries, and large instances by exact scalar formulas.
"""
from math import ceil, exp, expm1, pi, sin, sqrt

import numpy as np
from numpy.linalg import norm, eigh, eigvalsh
from scipy.linalg import expm
from scipy.optimize import brentq

rng = np.random.default_rng(881493)
op = lambda x: norm(x, 2)


def unit(x):
    return x / norm(x)


def rand(*s):
    return rng.normal(size=s) + 1j*rng.normal(size=s)


def split(n, h):
    """One column for each accepted direction, including the top boundary."""
    w = np.r_[1., np.full(n, h)]
    ix = np.add.outer(np.arange(n+1), np.arange(n+1))
    a = np.eye(2*n+1)[ix] * np.sqrt(w[:, None, None]*w[None, :, None])
    return a / np.sqrt(np.sum(a**2, axis=(0, 1)))


def apply(s, v):
    return np.einsum("ai,bj,ijr->abr", v, v, s, optimize=True)


def gram(s, t):
    return np.einsum("ijr,ijk->rk", s.conj(), t, optimize=True)


def miss(s, t):
    rem = t - (s.reshape(-1, s.shape[2])@gram(s, t)).reshape(t.shape)
    return op(rem.reshape(-1, t.shape[2]))


def leg(s, v):
    return np.einsum("ijr,i->rj", s.conj(), v)


def outer(x):
    return x.conj().T@x


def realdiag(m):
    assert op(m-m.conj().T) < 1e-10
    return m.diagonal().real


def weighted(t, omega):
    # B_{X,omega}, X = t t*
    return np.einsum("ijr,lj,klr->ik", t, omega, t.conj(), optimize=True)


def clip(a, beta):
    vals, q = eigh(a)
    z = np.maximum(0., vals-beta)
    return (q * z**2)@q.conj().T, sum(z**3)


def finite(n, h, theta):
    d = n+1
    g = np.eye(d)[0]
    s = split(n, h)
    a = outer(leg(s, g))
    base = np.r_[1., 1/(2+np.arange(n)*h)]
    assert op(a-np.diag(base)) < 1e-13
    u = unit(np.r_[0., rand(n)])
    for w in (u, np.eye(d)[-1], unit(np.r_[0., np.ones(n)])):
        x = leg(s, w).conj().T@leg(s, g)
        b = outer(leg(s, w))
        assert norm(x) <= 1 and norm(x.diagonal()) < 1e-12 and norm(b) <= 6
        predicted = sum(abs(w[1:])**2*(base[1:]**2 +
                        h*(np.cumsum(base[:0:-1]**2)[::-1]-base[1:]**2)))
        assert abs(predicted-norm(x)**2) < 2e-13

    # Unitary perturbations mixing the ground, spacing and interior levels.
    z = rand(d, d)
    z = (z+z.conj().T)/2
    z /= op(z)
    v = expm(1j*theta*z)
    hp = h*(1+theta/3)
    sh = split(n, hp)
    sprime = apply(sh, v)
    eta = miss(s, sprime)
    f = v[:, 0]
    ap = outer(leg(sprime, f))
    di = norm(f[1:])
    assert op(ap-a) < eta+di+1e-12
    m = np.maximum(base, np.r_[1., 1/(2+hp*np.arange(n))])
    t2, t3, t4 = [np.sum(m**j) for j in (2, 3, 4)]
    # Use the smaller of h, hp on the primed side for the bound.
    assert (t3-2*sqrt(t2)-6*sqrt(t4))*di <= eta*((t2+1)/2+2*sqrt(t2))+1e-11
    omega = ap@ap
    assert norm(weighted(sprime, omega)@f-f*np.trace(omega@ap)) < 3e-12
    assert op(weighted(sprime, omega)-weighted(s, omega)) <= (
        eta*(np.trace(omega).real+op(omega))/2+2e-12)
    idx = np.arange(n)
    coeff = np.sqrt(2*idx)*abs(sqrt(hp)-sqrt(h))/np.sqrt((2+idx*h)*(2+idx*hp))
    assert abs(miss(s, sh)-max(coeff)) < 3e-14

    # Noisy effect, positive combination of two different comparisons.
    beta = .31
    noisy = np.concatenate((sqrt(.15)*s, sqrt(.85)*sprime), axis=2)
    x = unit(g+.35*u)
    o0, _ = clip(a, beta)
    last = -1.
    for _ in range(6):
        k = outer(leg(noisy, x))
        o, obj = clip(k, beta)
        assert obj >= last-1e-12
        last = obj
        b = weighted(noisy, o)
        assert abs(x.conj()@b@x - np.trace(o@k)) < 8e-13
        tot, old = np.trace(o).real, np.trace(o0).real
        assert norm(o-o0) <= (sqrt(tot)+sqrt(old))*op(k-a)+5e-13
        e = norm(b@x-x*(x.conj()@b@x))
        assert beta*tot*norm(x[1:]) <= (.85*eta*(tot+op(o))/2 + norm(o-o0)
                                       +6*norm(x[1:])*sqrt(tot)+e+1e-12)
        x = eigh(b)[1][:, -1]

    # Now align the ground. Compress only to totals <= n, while computing
    # comparison errors against the full (2n+1)-column projection.
    z[0] = z[:, 0] = 0
    v = expm(1j*theta*z)
    delta = miss(s, apply(s, v))
    t = rng.uniform(-9., 8.)
    x = h*np.arange(d)
    U = np.diag(np.exp(-1j*t*x))
    M = U.conj().T@v@U@v.conj().T
    D = M-np.eye(d)
    L = np.diag(np.sqrt(base))
    full = apply(s, M)
    G = gram(s, full)[:d, :d]
    kappa = miss(s, full)
    assert kappa <= 2*delta+3e-12
    assert max(op(M@L-L@G), op(L@M-G@L)) <= kappa+2e-12
    assert op(np.sqrt(L)@(M-G)@np.sqrt(L)) <= kappa+3e-12
    ehigh = x > 4
    dh = np.where(ehigh[:, None] & ehigh[None, :], D, 0.)
    r = op(D-dh)
    if ehigh.any():
        w = np.where(ehigh, x-np.sqrt(x), 0.)
        ss = s[:, :, :d]
        psi = gram(ss, (w[:, None, None]+w[None, :, None])*ss)
        p = (2*w[1:]+2*h*(w.cumsum()[1:]-w[1:]))*base[1:]
        assert norm(realdiag(psi)[1:]-p) < 5e-12
        assert np.all(6*(w[ehigh]-realdiag(psi)[ehigh]) >= 1/np.sqrt(base[ehigh]))
        high = np.diag(np.where(ehigh, 1/np.sqrt(np.maximum(1., w)), 0.))
        assert op(high@dh@high) <= 6*(kappa+3*r)+1e-12
    graph = op(D@L@L)
    assert graph <= 8*kappa + 19*r+2e-12
    return graph/((1+abs(t))*delta), op(np.sqrt(L)@(M-G)@np.sqrt(L))/kappa


def step(n, h):
    # Positive root in (h/2,h) for Nh>=2 and fine spacing.
    return brentq(lambda r: expm1(h*r)/h+expm1(-n*h*r), .5, 1.,
                  xtol=5e-16, rtol=1e-15)*h


def lower(h, p, t, eta, balanced):
    hp = h*(1+eta)
    n = ceil((4+4*pi/(abs(t)*eta))/h)
    l, lp = (step(n, h), step(n, hp)) if balanced else (h, hp)
    assert .5*h <= l <= h and .5*(hp-h) <= lp-l <= 4*(hp-h)
    j = round(pi/(abs(t)*(lp-l))) if p <= 2 else ceil(1/h)
    assert 1 <= j <= n
    w = min(.5, .73/(j*l)**p)
    trace = 2*sqrt(w*(1-w))*abs(sin(.5*t*j*(lp-l)))
    # Find the actual largest angle on the grid.
    k0 = 2/sqrt(hp*h)
    peak = max(sqrt(2*k)*abs(sqrt(hp)-sqrt(h))/sqrt((2+k*h)*(2+k*hp))
               for k in (int(k0),ceil(k0)))
    assert peak <= eta and .23 < peak/eta < .26
    return trace, peak


def run():
    errors = [finite(n, h, t) for n in (5, 11, 22, 32) for h in (.03, .25, .85)
              for t in (1e-6, .013, .26)]
    print("Full comparisons,", len(errors), "cases, largest graph and defect ratios",
          np.max(errors, axis=0))
    for h in (.0002, .0001, 1e-6, 2**-24):
        for n in (ceil(2/h), ceil(2.1/h), ceil(3.6/h), ceil(90/h)):
            st = step(n, h)
            assert .5 < st/h < 1
            der = -expm1(-n*st)/(exp(st)-n*h*exp(-n*st))
            assert .5 < der < 4
        # Lower sums through nh=2, also sufficient for each larger ceiling.
        size = ceil(2/h)
        a = np.array([1., 1., 1.])
        for start in range(0, size, 500000):
            y = 1/(2+h*np.arange(start, min(start+500000, size)))
            a += np.array([np.sum(y*y), np.sum(y**3), np.sum(y**4)])
        m2, m3, m4 = a
        rhs = ((m2+1)/2+2*sqrt(m2))/(m3-2*sqrt(m2)-6*sqrt(m4))
        assert 0 < rhs < 14
        print("spacing", h, "coefficient in (12) at span 2", round(rhs, 7))

    slopes = []
    for h in (1e-4, 1e-7):
        for p in (.5, 1., 1.8, 2., 3., 8.):
            for t in (.3, -1., 4.5):
                for bal in (True, False):
                    results = np.array([lower(h, p, t, 2.**-k, bal) for k in range(7, 23)])
                    s = np.polyfit(np.log(results[-6:, 1]), np.log(results[-6:, 0]), 1)[0]
                    slopes.append(abs(s-min(1., p/2)))
    assert max(slopes) < .0025
    print("Finite lower families", len(slopes), "max slope error", max(slopes))


if __name__ == "__main__":
    run()

