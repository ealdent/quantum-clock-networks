"""Numerical stress tests of ALARM and RETURN. Only alarm_grid.py certifies
finite brackets. The checks here test analytic formulas and convergence."""
from math import cosh, pi, tanh

import numpy as np
from scipy.special import roots_legendre

from alarm_grid import OUT, json


def H(t):
    return 2*np.sinc(t/pi)-np.sinc(t/(2*pi))


def derivative(t):
    out = 2*np.cos(t)-np.cos(t/2)-H(t)
    ok = abs(t) > 1e-3
    return np.where(ok, out/np.where(ok, t, 1), -7*t/12+31*t**3/480)


def design(a, n):
    j = np.arange(1, n+1)
    w = 2*pi*j
    k = w[:, None]
    b = 0*w
    shift = 0*w
    # Coefficients of the endpoint response.
    base = H(w-a)+H(w+a)

    def matrix(F, t):
        return F(w+t+k)+F(w+t-k)

    def val(t, b):
        t = np.atleast_1d(t)
        return H(t)+b@(H(t+k)+H(t-k))

    r = 2*np.sin(a/2)**2
    for _ in range(12):
        q = r/(r+H(a)+base@b)
        for _ in range(8):
            shift = np.arcsin(q/(1-q)*(derivative(w+shift)+b@matrix(derivative, shift)))
        # Integrate V' from the original frequency to the corrected peak.
        # This avoids reducing a large angle modulo a near-integer turn.
        Y = 0*shift
        x, weights = roots_legendre(4)
        for u, wt in zip(x, weights, strict=True):
            t = shift*(u+1)/2
            Y += wt/2*(derivative(w+t)+b@matrix(derivative, t))
        b = (1-q)/q*2*np.sin(shift/2)**2-shift*Y

    assert max(abs(b)*j**2) < q and max(abs(shift)*j) < q
    assert abs((1-q)*np.cos(a)+q*val(a, b)[0]-(1-q)) < 1e-13
    assert max(abs((1-q)*np.cos(shift)+q*val(w+shift, b)-(1-q))) < 1e-13
    dual = np.linalg.solve(matrix(H, shift), -base)
    assert np.min(dual*j**2) > .01*a*a and np.max(dual*j**2) < .2*a*a
    spectrum = np.linspace(0, 1, 3001)
    profile = (np.cos(a*spectrum)+dual@np.cos(np.outer(w+shift, spectrum)))/(1+sum(dual))
    assert max(abs(profile[spectrum >= .5]-(1-q))) < .3*a*a/n
    assert min(profile) >= 1-q-.3*a*a/n
    assert min(profile[spectrum < .49]) > 1-q
    assert min(1+2*b@np.cos(k*spectrum)) >= 1-4*q
    return q


def scalar():
    # Mixture into excursions of both signs, grouped by 2j reversals.
    # Given the starting sign, the fraction with that sign is Beta(j+1,j).
    # Averaging the two starting signs gives Beta(j,j).
    from math import factorial
    nodes, weights = roots_legendre(100)
    for z in [.125, .7, 1., 2., pi, 5.]:
        t = np.r_[0., z, np.linspace(0., 50., 1001)]
        response = np.cos(t)
        W = weights*0
        for j in range(1, 30):
            r = (1-nodes*nodes)**(j-1)*weights
            W += z**(2*j)/factorial(2*j)*r/sum(r)
        response = (response+W@np.cos(np.outer(nodes, t)))/cosh(z)
        theory = np.cos(np.sqrt((t*t-z*z).astype(complex))).real/cosh(z)
        assert np.max(abs(response-theory)) < 2e-13
        assert abs(1-np.max(response[t >= z]**2)-tanh(z)**2) < 2e-13
        # Interpolate at the shifted peaks in (3), including the tail by a bound.
        j = np.arange(1, 20001)
        total = 1/z**2+2*sum(1/((pi*j)**2+z*z))
        assert abs(total*z*tanh(z)-1) <= 2*z*tanh(z)/(len(j)*pi*pi)


if __name__ == "__main__":
    scalar()
    assert len(json.loads(OUT.read_text())) == 7
    for a in [.25, .125, .0625, .03125, .015625]:
        q = design(a, 160)
        coeff = (q-.5*a**2+7*a**4/48)/a**6
        assert abs(coeff-1849/46080) < .014*a**2+2e-7
        print("a", a, "estimated mismatch", q/2, "sixth coefficient in q", coeff)
    print("target", 1849/46080)

