"""A common evolving field and the excitation cost of a spread of readings.

Use direct Bessel transfer at 110 digits to check the covariance formula.
Large-band tests use a separate asymptotic series, spot-checked against
direct transfer. These numerical checks are not uniform error proofs.
"""
from __future__ import annotations

from functools import lru_cache

import mpmath as mp
import numpy as np

from vacua import covariance, fundamental, gap, wkb


@lru_cache(maxsize=4096)
def direct(x, kind=1):
    """Instantaneous (1), massless (0) or derivative-retaining (2)."""
    x = mp.mpf(x)
    M = fundamental(x)
    T = M**-1
    r, b = wkb(1 if kind else 0, x)
    A = covariance(r, b if kind == 2 else 0)
    return T*A*T.T


def component(A):
    return mp.mpc((A[0, 0]-A[1, 1])/2, A[0, 1])


def centers():
    rng = np.random.default_rng(579)
    for _ in range(36):
        n = int(rng.integers(2, 6))
        w = [mp.mpf(x) for x in rng.exponential(1, n)]
        w = [x/mp.fsum(w) for x in w]
        j = int(rng.integers(1, 30))
        B = [direct(j*float(t)) for t in rng.uniform(.4, 7., n)]
        M = sum((x*b for x, b in zip(w, B, strict=True)), mp.zeros(2))
        d = mp.sqrt(mp.det(M))
        C = M/d
        D = mp.fsum(x*y*gap(a, b) for x, a in zip(w, B, strict=True)
                    for y, b in zip(w, B, strict=True))
        assert abs(1+D/2-d**2) < mp.mpf('1e-95')
        V = covariance(mp.mpf(rng.uniform(.2, 2.)), mp.mpf(rng.uniform(-2, 2)))
        V *= mp.mpf(rng.uniform(1., 3.))
        for W in [C, V]:
            price = mp.fsum(x*gap(a, W) for x, a in zip(w, B, strict=True))
            assert abs(price-(2*(d-1)+d*gap(C, W))) < mp.mpf('1e-95')
    print("PASS 36 direct Bessel clock laws, optimal and mixed trial covariances")


def polar_tests():
    # In the transported Hankel frame the radius has leading power j^(-d).
    for kind, d, c in [(0, 2, 1/8), (1, 3, 1/8), (2, 4, 3/16)]:
        for j in [32, 100, 1000, 10000]:
            for delta in ['0.0000001', '0.01', '0.25', str(mp.pi)]:
                s, t = mp.mpf(1), 1+mp.mpf(delta)
                x, y = direct(j*s, kind), direct(j*t, kind)
                z, u = component(x), component(y)
                a, b = abs(z), abs(u)
                assert abs(a*(j*s)**d/c-1) < 20/(j*s)**2
                assert abs(b*(j*t)**d/c-1) < 20/(j*t)**2
                ratio = abs((a-b)*j**d/(t**(-d)-s**(-d)))/c
                assert .85 < ratio < 1.15
                err = abs(mp.arg(u/z*mp.exp(-2j*j*(t-s))))/2
                assert err < 12*(t-s)/j
                D = gap(x, y)
                p = abs(z-u)**2-(mp.sqrt(1+a*a)-mp.sqrt(1+b*b))**2
                assert abs(p-D) < mp.mpf("1e-95")
                lead = 4*c**2*(s*t)**(-d)*mp.sin(j*(t-s))**2
                assert abs(j**(2*d)*D-lead) < 15*(t-s)**2
    print("PASS 48 radius and phase tests, including near-coincidence and separation pi")


def series(n=19):
    # Write sqrt(pi*x/2)*(J_0+iY_0)=exp(i*(x-pi/4))*a(1/x) and
    # solve the original mode equation recursively. Form the complex
    # traceless part before evaluation to cancel the order x^-2 terms.
    a = np.ones(n+1, dtype=complex)
    for i in range(n):
        a[i+1] = a[i]*(i+.5)**2/(2j*(i+1))
    deriv = np.r_[0., -np.arange(n+1)*a]
    poly = (np.r_[0., 0., np.convolve(a, a)/4] +
            2j*np.r_[np.convolve(a, deriv), 0.] + np.convolve(deriv, deriv))
    assert (poly[:3] == 0).all()
    return poly[3:n+1]


COEFF = series()


def zeta(x):
    x = np.asarray(x, dtype=float)
    u = 1/x
    r = np.hypot(1, u/2)
    z = (-np.exp(2j*(x-np.pi/4)) * u**3 *
         np.polynomial.polynomial.polyval(u, COEFF)/(2*r))
    for i in np.flatnonzero(x < 36):
        z[i] = complex(component(direct(float(x[i]))))
    return z


def base_cost(x, y, prob=.5):
    # Stable differences for tiny separations. Use the pair law identity.
    u, v = abs(x)**2, abs(y)**2
    dw = (u-v)/(np.sqrt(1+u)+np.sqrt(1+v))
    D = abs(x-y)**2 - dw**2
    assert (D >= 0).all()
    b = prob*(1-prob)*D
    return 2*b/(1+np.sqrt(1+b))


def scales():
    x = np.array([36., 37.5, 40., 100., 1300., 1.e5, 1.e6])
    exact = np.array([complex(component(direct(float(z)))) for z in x])
    np.testing.assert_allclose(zeta(x), exact, atol=0, rtol=2e-10)
    print("PASS high-mode expansion vs direct transfer through x=1e6")
    # Near t=1, equal marks, p=4. No tail correction in this check.
    j = np.arange(1, 2**20+1, dtype=float)
    a = zeta(j)
    for k in [5, 8, 11]:
        delta = 2.**(-k)
        price = np.sum(j**4 * base_cost(a, zeta(j*(1+delta))))
        predicted = np.pi*delta/128
        print(f"  p=4  h={delta:.9f}  cost/h={price/delta:.10g}  ratio={price/predicted:.9f}")
    assert .992 < price/predicted < 1.008
    print("PASS linear cusp for equal clock probabilities at p=4")


def narrow():
    # p=5,6. Shrink the clock separation at the predicted limiting
    # rates. Both costs approach positive constants, not zero.
    c5 = float(mp.quad(lambda x: mp.sin(x)**2 / x, [0, 1]))/64
    c6 = 1/192
    for k in [7, 10, 14, 17]:
        n = 2**k
        j = np.arange(1, n+1, dtype=float)
        a = zeta(j)
        f5 = np.sum(j**5 * base_cost(a, zeta(j*(1+1/n))))
        f6 = np.sum(j**6 * base_cost(a, zeta(j*(1+n**(-1.5)))))
        print(f"  N={n:6}   p=5 ratio={f5/c5:.9f}   p=6 ratio={f6/c6:.9f}")
    np.testing.assert_allclose([f5, f6], [c5, c6], rtol=6e-5, atol=0.)
    print("PASS bounded common-history costs at and above the critical exponent")


if __name__ == "__main__":
    with mp.workdps(110):
        centers()
        polar_tests()
        scales()
        narrow()
