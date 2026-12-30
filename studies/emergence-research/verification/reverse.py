"""Finite energy rules and tail checks for ENERGY, REVERSE and HIDDEN.

Requires NumPy, SciPy and mpmath. No input data or network access.
"""
from math import pi, exp, log, factorial, comb
import mpmath as mp
import numpy as np
from numpy.linalg import solve
from scipy.optimize import minimize_scalar, brentq
from scipy.special import roots_legendre, zeta, gammaln, logsumexp
from scipy.linalg import toeplitz, eigh_tridiagonal

from zoom import gauss

TAU = 2*pi


def canonical(f, phase):
    """Circle rule with given positive-definite moments f and prescribed phase."""
    n = len(f)-1
    degree = np.arange(n+1)
    v = np.exp(1j*phase*degree)
    z = solve(toeplitz(f), v)
    mass = 1/np.vdot(v, z).real
    roots = np.roots(z.conj()[::-1])
    np.testing.assert_allclose(abs(roots), 1, atol=1e-9)
    atoms = np.r_[np.exp(1j*phase), roots]
    p = solve(atoms[None, :]**degree[:, None], f)
    assert min(p.real) > 0 and max(abs(p.imag)) < 1e-9
    np.testing.assert_allclose(p[0], mass, atol=1e-9)
    y = (phase-np.angle(atoms)) % TAU
    y[0] = 0.
    # Directly check the backward amplitudes.
    matched = np.exp(-1j*degree[:, None]*(y-phase)) @ p.real
    np.testing.assert_allclose(matched, f, atol=1e-9)
    return y, p.real


def dual(y, p):
    """Extreme trigonometric minorant of the angular cost."""
    j = np.arange(1, len(y))

    def data(x):
        a = np.outer(x, j)
        return np.column_stack([np.ones(len(x)), np.cos(a), np.sin(a)])
    da = np.outer(y[1:], j)
    derivative = np.column_stack([np.zeros(len(j)), -j*np.sin(da), j*np.cos(da)])
    coeff = solve(np.vstack([data(y), derivative]), np.r_[y, np.ones(len(j))])
    grid = np.linspace(0, TAU, 4001)
    residual = grid-data(grid) @ coeff
    assert np.min(residual) > -2e-9
    np.testing.assert_allclose(p @ data(y) @ coeff, p @ y, atol=1e-9)


def finite_rules():
    rng = np.random.default_rng(4389)
    count = 0
    for n in range(1, 8):
        for _ in range(4):
            x = rng.uniform(0, TAU, 150)
            p = rng.dirichlet(np.ones(len(x)))
            f = np.exp(1j*np.outer(np.arange(n+1), x)) @ p
            for c in rng.uniform(0, TAU, 6):
                y, w = canonical(f, c)
                dual(y, w)
                assert y @ w <= ((c-x) % TAU) @ p + 1e-10
                count += 1
    # Independent one-gap minimization in the two-level occupation number.
    for r in (.18, .4, .62, .9):
        f = np.array([1, r+0j])

        def cost(c):
            y, w = canonical(f, c)
            return y @ w
        j = np.arange(101)*TAU/100
        i = np.argmin([cost(c) for c in j])
        optimum = minimize_scalar(cost, bounds=(j[i]-.08, j[i]+.08), method="bounded")
        p = 1-r*r

        def two(a):
            return a*(1-np.sqrt(max(0, 1-p/np.sin(a/2)**2)))/2
        direct = minimize_scalar(two, bounds=(2*np.arcsin(np.sqrt(p)), pi), method="bounded")
        np.testing.assert_allclose(optimum.fun, direct.fun, atol=5e-10)
    print(count, "canonical rules and dual checks, 4 independent one-gap minima")


def coalescing(n, h):
    """Exact rule for Exp(1) by tangent substitution, using its known Fourier moments."""
    a = h/2
    m = []
    for j in range(2*n+1):
        # sin(ax)^j cos(ax)^(2n-j), then divide by a^j.
        ans = sum((-1)**s*comb(j, s)*comb(2*n-j, t)/(1-mp.j*h*(n-s-t))
                  for s in range(j+1) for t in range(2*n-j+1))
        m.append((ans/(2**(2*n)*(mp.j*a)**j)).real)
    q = gauss(m[:-1])
    shortfall = m[-1]-sum(p*x**(2*n) for x, p in q)
    assert shortfall >= 0
    law = [(mp.atan(a*z)/a, p*(1+(a*z)**2)**n) for z, p in q]
    c = law[-1][0]
    law.append((mp.pi/h, shortfall*a**(2*n)))
    rival = [((c-x) % (2*mp.pi/h), p) for x, p in law]
    for j in range(n+1):
        b = sum(p*mp.exp(mp.j*j*h*(c-y)) for y, p in rival)
        assert abs(b-1/(1-mp.j*h*j)) < mp.mpf("1e-85")
    return sum(p*y for y, p in rival)


def zoom_rules():
    with mp.workdps(265):
        for n in range(1, 6):
            limit = gauss([mp.mpf(factorial(k)) for k in range(2*n)])[-1][0]-1
            prices = [coalescing(n, mp.mpf(10)**(-j)) for j in (2, 5, 10)]
            errors = [abs(p-limit) for p in prices]
            assert errors[-1] < errors[1] < errors[0] and errors[-1] < mp.mpf("1e-8")
            print(f"N={n} exact upper rule {mp.nstr(prices[-1], 10)}, "
                  f"limiting price {mp.nstr(limit, 10)}")


def alias():
    # Pareto exact alias objective uses the sum over every alias period.
    for p in (1.2, 2., 3., 5.):
        ratios = []
        for r in (1e4, 1e8, 1e16):
            c = brentq(lambda c: 1-p*r**(-p)*zeta(p+1, (1+c)/r), 0, r*.99)
            price = c-1/(p-1)+r**(1-p)*zeta(p, (1+c)/r)
            target = (p+1)*p**(-p/(p+1))*r**(1/(p+1))
            ratios.append(price/target)
        assert abs(ratios[-1]-1) < .005 and ratios[-1] > ratios[0]
        print(f"Pareto p={p} exact/leading at R=1e16 {ratios[-1]:.9f}")
    # Sine-weight concentration after exponential tilting, exact data form.
    for k in (5, 25, 125, 500):
        s = 2*k
        h = TAU*exp(-s/2)
        x = np.linspace(1.e-4, 6*s, 20001)
        logw = s*(np.log(x)+np.log(np.sinc(h*x/TAU)))-x
        weights = np.exp(logw-logsumexp(logw))
        assert np.dot(weights, (x/s-1)**2) < 2/s
        if k >= 25:
            assert abs(logsumexp(logw)+log(x[1]-x[0])-gammaln(s+1)) < 1e-9
    print("Exponential weighted laws verified")


def continuum(n):
    # Stieltjes recurrence for half-range Hermite, checked by integration by parts.
    t, w = roots_legendre(10*n+200)
    xmax = 2.6*np.sqrt(n)+6
    x = (t+1)*xmax/2
    q = np.sqrt(w*xmax/np.sqrt(pi))*np.exp(-x*x/2)
    a, b = [0.], []
    basis = []
    for j in range(n):
        basis.append(q)
        b.append(np.dot(x*q, q))
        v = (x-b[-1])*q-a[-1]*basis[max(0, j-1)]
        a.append(np.linalg.norm(v))
        q = v/a[-1]
    a, b = np.asarray(a), np.asarray(b)
    np.testing.assert_allclose(a[1:]**2+b*b+a[:-1]**2, np.arange(n)+.5, rtol=1e-9)
    np.testing.assert_allclose(a[1:n]+np.sqrt(b[1:]*b[:-1]),
                               np.arange(1, n)/(2*a[1:n]), rtol=1e-9)
    nodes, vectors = eigh_tridiagonal(b, a[1:n])
    s = nodes[-1]
    values = vectors[:, -1] @ np.asarray(basis)
    variance = np.dot(values**2, (x-s)**2)
    np.testing.assert_allclose(variance, (a[-1]*vectors[-1, -1])**2, rtol=1.e-8)
    alpha = 1/(4*n)
    ratio = np.prod(np.sinc(alpha*(x[:, None]-nodes[:-1])/TAU)**2, axis=1)
    mass = values**2*ratio
    assert mass.sum() > .95
    spread = np.dot(mass, (x/s-1)**2)/mass.sum()
    return s/np.sqrt(n), spread


def gaussian():
    checks = []
    for n in (8, 20, 50, 120, 240):
        ratio, spread = continuum(n)
        checks.append((ratio, spread))
        print(f"Gaussian n={n}, node/sqrt(n)={ratio:.6f}, weighted relative rms={np.sqrt(spread):.6f}")
    assert abs(checks[-1][0]-np.sqrt(8/3)) < .07
    assert np.all(np.diff(checks, axis=0)[:, 1] < 0)
    for s in (4, 12, 30, 60):
        x = np.arange(3*s+1, dtype=float)
        with np.errstate(divide="ignore"):
            logw = 2*np.sum(np.log(2*abs(np.sin((x[:, None]-np.arange(s))/(8*s)))), axis=1)
        assert np.isneginf(logw[:s]).all()
        p = np.exp(logw-x*x-logsumexp(logw-x*x))
        assert p[s] > .95
    print("Lattice filters annihilate lower levels; concentration checked")


if __name__ == "__main__":
    finite_rules()
    zoom_rules()
    alias()
    gaussian()
