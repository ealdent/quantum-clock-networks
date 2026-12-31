"""Raw canonical tests independent of the Lean algebra.

Integrate the dilation on the physical radial wavefunction, build the
canonical matrices before looking at their cross entry, and vary gains.
"""
from __future__ import annotations

import mpmath as mp
from vacua import covariance, gap, transported, wkb


def ref(name, v, j):
    z = v/j
    if name == "Hankel":
        return transported(z*z)
    if name == "instantaneous":
        return mp.sqrt(1+z*z/4), mp.mpf(0)
    return wkb(int(name), 1/z)


def observed(name, v, mu, j, gain):
    r, b = ref(name, v, j)
    M = mp.matrix([[mp.sqrt(gain), 0], [-mu*v/(j*mp.sqrt(gain)), 1/mp.sqrt(gain)]])
    A = M*covariance(r, b)*M.T
    assert abs(mp.det(A)-1) < mp.mpf("1e-72")
    return A


def integrate(A, d):
    """Exact two-dimensional radial integral, x = R^2 times measured precision."""
    r = 1/A[0, 0]
    beta = A[0, 1]*r
    def psi(x):
        return mp.sqrt(r/mp.pi)*mp.exp(-(r-1j*beta)*x/(2*r))

    return (mp.pi/r)*mp.quad(lambda x: mp.conj(psi(x))*d*psi(d*d*x), [0, 1, mp.inf])


def response(a, d):
    return mp.mpf(".5")+d*(d*d-1)*a/((1+d*d)**2 + (d*d-1)**2*a*a)


def test_probabilities():
    v = mp.mpf("1.73")
    for name in ("instantaneous", 1, 2, "Hankel"):
        for j in (5, 35):
            mu = mp.mpf(".25")
            for exp in (-18, 0, 18):
                A = observed(name, v, mu, j, mp.mpf(10)**exp)
                a = -A[0, 1]
                number = (1-mp.im(integrate(A, 2)))/2
                assert abs(number-response(a, 2)) < mp.mpf("1e-68")
                if exp == -18:
                    baseline = number
                assert abs(number-baseline) < mp.mpf("1e-68")
    print("PASS 24 radial-wavefunction quadratures over 36 power-gain decades")


def test_thresholds():
    x, y, a = mp.mpf("1.125"), mp.mpf("1.5"), mp.mpf(".375")
    for name in ("instantaneous", 1, 2, "Hankel"):
        kappa = int(name != "instantaneous")
        for j in (300, 3000, 30000):
            # Case 1. The raw momentum orders an actual first-order cross signal.
            P = observed(name, x, mp.mpf(".5"), j, 1)
            Q = observed(name, y, mp.mpf(".5"), j, 1)
            got = j*j*gap(P, Q)
            assert abs(got/((y-x)**2/4)-1) < 6/j**2
            # Case 2. One unknown shift absorbs the leading term, common gains.
            P, Q = observed(name, x, a/x, j, 1), observed(name, y, a/y, j, 1)
            got = j**4*gap(P, Q)
            assert abs(got/((y*y-x*x)**2/64)-1) < 20/j**2
            # Case 3. The two independent gains absorb the position scale too.
            P = observed(name, x, a/x, j, ref(name, x, j)[0])
            Q = observed(name, y, a/y, j, ref(name, y, j)[0])
            got = j**6*gap(P, Q)
            diff = (a*(y*y-x*x)+kappa*(y**3-x**3))/8
            assert abs(got/diff**2-1) < 150/j**2
            # Separate check on the two conditional probabilities in the estimator.
            p, q = [response(-observed(name, x, a/x, k, 1)[0, 1], 2)
                    for k in (j, 2*j)]
            t1 = (q-mp.mpf(".5"))/(2*j*j)
            t2 = (1-p+2*q)/3-mp.mpf(".5")
            factor = mp.mpf(50)*j**3/3
            theory = (a*x*x+kappa*x**3)/8+mp.mpf(9)*a**3/25
            assert abs(factor*t1-a) < 2/j**2
            assert abs(factor*t2-theory) < 20/j**2
        print(f"PASS {name!s:14}  j^6 D = {float(got):.9f}   limit = {float(diff**2):.9f}")
    for j in (1, 5, 100):
        for v in (x, y):
            A = observed("instantaneous", v, 0, j, ref("instantaneous", v, j)[0])
            assert mp.norm(A-mp.eye(2)) < mp.mpf("1e-74")
    print("PASS exact loss of all reference information at the half shift (instantaneous)")


def test_orbits():
    for x in (-2, mp.mpf(".1"), 0, mp.mpf(".73")):
        for y in (-1, mp.mpf(".2"), 0, mp.mpf("1.128")):
            def normalize(v):
                r = mp.sqrt(1+mp.mpf(v)**2)
                return mp.matrix([[r, -v], [-v, r]])
            A, B = normalize(x), normalize(y)
            c = mp.asinh(x)-mp.asinh(y)
            price = 2*(mp.cosh(c/2)-1)
            assert abs(mp.sqrt(4+gap(A, B))-2-price) < mp.mpf("1e-73")
            C = (A+B)/mp.sqrt(mp.det(A+B))
            assert max(abs(gap(P, C)-price) for P in [A, B]) < mp.mpf("1e-73")
    print("PASS optimal orbit costs and simultaneous equality for signed cross moments")


if __name__ == "__main__":
    with mp.workdps(110):
        test_probabilities()
        test_thresholds()
        test_orbits()
