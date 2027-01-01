"""An energy-limited history chosen before the unknown area is read.

Independent quadrature of the normal binary risk and its convex envelope.
Test the charge-zero angular preparation with direct Bessel moments
and the free propagation used in the short-time proof. The discarded
quadratic potential is bounded analytically in the paper. These numbers
are floating point checks only.
"""
from __future__ import annotations

from math import cos, erfc, exp, pi, sin, sqrt
import numpy as np
import mpmath as mp

from early import moments


def normal(d, n):
    """Return the risk and its derivative, with energy in H units."""
    x, a = np.polynomial.legendre.leggauss(n)
    axis, quadrature = [], []
    edges = [0., .2, 1., 3., 6., 12+d/2]
    for lo, hi in zip(edges[:-1], edges[1:], strict=True):
        z = lo+(hi-lo)*(x+1)/2
        p = np.exp(-.5*(z-d/2)**2)
        q = np.exp(-.5*(z+d/2)**2)
        axis.extend(z)
        quadrature.extend(a*(hi-lo)/2*(p+q)/sqrt(2*pi))
    z = np.array(axis)
    w = np.array(quadrature)
    assert abs(w.sum()-1) < 3e-14
    b = np.cosh(z*d/2)**(-2)
    v = np.tanh(z*d/2)

    def curve(e):
        c, s = cos(e/4), sin(e/4)
        g = np.hypot(v*c, s)
        q = .5*np.dot(w, b*c*c/(1+g))
        slope = -.125*s*c*np.dot(w, b/g) if e > 0 or d > 0 else -.125
        return q, slope
    return curve


def contact(d, n):
    curve = normal(d, n)
    q0, slope = curve(0.)
    assert abs(q0-.5*erfc(d/sqrt(8))) < 8e-15
    assert abs(slope) < 1e-13
    lo, hi = .0001, 2*pi
    for _ in range(70):
        e = (lo+hi)/2
        q, slope = curve(e)
        if e*slope < q-q0:
            lo = e
        else:
            hi = e
    q, slope = curve(hi)
    assert abs(q-q0-hi*slope) < 1e-14
    tangent = slope
    for e in np.linspace(0, 2*pi, 1501):
        qe, dq = curve(e)
        assert qe >= q0+e*tangent-1e-13
        if e >= hi:
            assert dq >= slope-1e-13
            slope = dq
    return np.array((hi, q0, q, curve(hi/2)[0], (q0+q)/2))


def hull():
    for e in np.linspace(0, 2*pi, 50):
        assert abs(normal(0., 36)(e)[0]-(1-sin(e/4))/2) < 1e-14
    for d in (.2, .5, 1., 2., 4., 6.):
        a = contact(d, 56)
        b = contact(d, 88)
        assert np.max(abs(a-b)) < 3e-10
        star, bare, whole, half, mix = b
        assert bare > half > mix > whole > 0
        print(f"d={d:3g} contact={star:.9f} vacuum={bare:.8f} "
              f"single={half:.8f} tagged={mix:.8f} at half contact")


def angular(e, L, n):
    # h=w^(-1/2); only the low angular subsystem is read in this test.
    x = mp.exp(-L)
    _, q, chi, _ = moments(x)
    b = float(x*q)
    ell = float(chi/b)
    h = exp(-L/2)
    scale = L/h
    R2 = b*scale*e/2
    s = pi/4
    y, weights = np.polynomial.legendre.leggauss(n)
    f = (1+np.cos(pi*y))/sqrt(3)
    df = -pi*np.sin(pi*y)/sqrt(3)
    assert abs(weights@(f*f)-1) < 1e-14
    # j=2 has one quantum, free of the sign of the angular momentum.
    cost = 4.
    for sign in (-1., 1.):
        t = sign*s/L+y/L**2
        r2 = R2*np.exp(2*t)
        # For psi=F(log r) exp(i ell R^2 log r + i m angle)/r,
        # keep both the derivative of 1/r and the angular kinetic term.
        kinetic = ((L**2*df-f)**2+(4+(ell*R2*np.expm1(2*t))**2)*f*f)/r2
        cost += (weights@(b*kinetic+r2/b*f*f)-2)/2
    # Translate both branches onto the same radial packet and cancel
    # the known carrier phases, then trace over the radial factor.
    diff = h*R2*np.exp(2*y/L**2)*np.sinh(2*s/L)
    cross = weights@(f*f*np.exp(-1j*diff))
    risk = .5-.25*abs(1-cross)
    return np.array((cost/scale, risk, abs(cross)))


def packets():
    for e in (1., pi, 2*pi):
        limit = np.array((e, .5*(1-sin(e/4)), 1.))
        errors = []
        for L in (16, 32, 64, 128, 256):
            result = angular(e, L, 64)
            assert np.max(abs(angular(e, L, 92)-result)) < 1e-11
            errors.append(np.max(abs(result-limit)))
            print(f"e={e:.6f} log w={L:3d} cost/scale={result[0]:.8f} "
                  f"angular error={result[1]:.9f} visibility={result[2]:.9f}")
        assert errors[-1] < .004 and errors[-1] < .1*errors[0]


def partial(d, s, n):
    """Support the two-coordinate envelope at two distinct coherences."""
    curve = normal(d, n)

    def loss(t):
        return curve(2*pi-4*t)[0]

    def grad(t):
        return -4*curve(2*pi-4*t)[1]

    lam = grad(s)

    def exposed(t):
        beta = lam/cos(t)
        # At the free contact the derivative in r=sin(v) is beta.
        lo, hi = t, pi/2-1.e-9
        for _ in range(57):
            mid = (lo+hi)/2
            if grad(mid)/cos(mid) < beta:
                lo = mid
            else:
                hi = mid
        u = (lo+hi)/2
        a = loss(s)+lam*(t-s)-beta*sin(t)
        b = loss(u)-beta*sin(u)
        return b-a, u, beta, a

    lo, hi = s+.01, 1.55
    assert exposed(lo)[0] > 0 and exposed(hi)[0] < 0
    for _ in range(59):
        mid = (lo+hi)/2
        if exposed(mid)[0] < 0:
            hi = mid
        else:
            lo = mid
    t = (lo+hi)/2
    diff, u, beta, a = exposed(t)
    assert abs(diff) < 1e-13 and 0 < s < t < u < pi/2-1e-6
    assert abs(grad(u)/cos(u)-beta) < 1e-10
    # For each residual angle v, optimize over initial angles >= v.
    for v in np.linspace(0., pi/2, 1201):
        w = max(t, v)
        assert loss(v) >= a+beta*sin(w)-lam*(w-v)-1e-13
    r = .5*(sin(t)+sin(u))
    e = 2*(t-s)
    mix = .5*(loss(s)+loss(u))
    plain = loss(np.arcsin(r)-e/4)
    assert mix < plain and abs(mix-(a+beta*r-lam*e/4)) < 1e-14
    return np.array((sin(t), sin(u), r, e, plain, mix))


def two_contacts():
    for s in (.8, .9, 1.):
        a = partial(1., s, 56)
        b = partial(1., s, 92)
        assert np.max(abs(a-b)) < 2e-9
        print("coherences, mean r, e, plain, mixed:", np.round(b, 8))


def grid_laws():
    """Test the nonnegative remainder on rotated and mixed grids."""
    for m in (2, 3, 4, 7, 12):
        angles = (2*np.arange(m)-m+1)*pi/m
        sigma = pi*sqrt((1.-m**(-2))/3)
        assert abs(np.mean(angles**2)-sigma**2) < 2e-14
        for rot in (0., .043, .83, 1.72):
            wrapped = (angles+rot+pi) % (2*pi)-pi
            z = np.exp(1j*np.outer(np.arange(m), wrapped))/sqrt(m)
            assert np.max(abs(z@z.conj().T-np.eye(m))) < 1e-13
            x = np.cos(wrapped)
            # Cancellations of the rational interpolant, before integration.
            for t in (.01, .11, .5, .8, 2.):
                a = np.cosh(t)
                p = (1+(-1)**m*np.cos(m*wrapped))/(1+np.cosh(m*t))
                delta = np.mean((1-p)/(a+x))-np.mean(1/(a+np.cos(angles)))
                assert abs(delta) < 2e-11
            if rot != 0:
                assert np.mean(wrapped**2) > sigma**2
        # Direct quadrature of the remainder for a nontrivial translated grid.
        def excess(x):
            c = mp.cos(x)
            def f(t):
                return 2*t*mp.sinh(t)/((mp.cosh(t)+c)*(1+mp.cosh(m*t)))
            return (1+(-1)**m*mp.cos(m*x))*mp.quad(f, [0, .4, 2, mp.inf])

        with mp.workdps(25):
            remainder = sum(excess(float(x)) for x in wrapped)/m
        assert abs(float(remainder)-np.mean(wrapped**2)+sigma**2) < 3e-13
        # Eq. (7.5). Mix translated grids, add full turns, vary the
        # two quadratures and put part of Y across the P direction.
        phase = np.stack((angles, angles+.34, angles+2.1))
        phase[1, ::2] += 2*pi
        phase[2, 1::2] -= 2*pi
        wrapped = (phase+pi) % (2*pi)-pi
        weights = np.array([.3, .2, .5])[:, None]/m
        mean = lambda x: float(np.sum(weights*x))
        for k in range(1, m):
            assert abs(np.sum(weights*np.exp(1j*k*phase))) < 5e-14
        X = 1.5*sigma
        Y = 4*phase**2/X + .4*np.cos(phase)**2
        E = X+mean(Y)
        discrepancy = mean(1+np.cos(m*(phase+pi)))
        penalty = .5*(m**(-2)-(m+1)**(-2))*discrepancy
        total = ((X-E/2)**2/4 + mean(X*Y/4-phase**2)
                 + mean(phase**2-wrapped**2) + penalty)
        margin = E**2/16-sigma**2-total
        assert margin > 0 and abs(margin-mean(wrapped**2)+sigma**2+penalty) < 1e-12
        print(f"grid m={m}, threshold {4*sigma:.8f}, "
              f"rotated remainder {float(remainder):.9g}")


if __name__ == "__main__":
    mp.mp.dps = 55
    hull()
    packets()
    two_contacts()
    grid_laws()
