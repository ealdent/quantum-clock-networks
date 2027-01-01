"""Numerical consequences of two opposite half-line reconstructions.

The rapidity wave functions below realize the boost and translation
laws. Their modular expectations test the scalar ruler. Locality of an
excitation and the entropy interpretation are separate hypotheses.
"""
import numpy as np
from numpy.linalg import eigvalsh, norm

PI = np.pi
I = np.eye(2)
E1 = np.diag([1., 0.])
E2 = np.ones((2, 2))/2


def close(a, b, tol=3.e-10):
    np.testing.assert_allclose(a, b, atol=tol, rtol=tol)


def heat_examples():
    for L in [1., 2., 4., 8., 16.]:
        w = 1/(24*L)
        C, D = 4*L*I+PI*E1, 4*L*I+PI*E2
        for p in np.geomspace(2/3, 3/2, 121):
            # Divide common heat factors out before comparing probabilities.
            A = I+np.expm1(-PI*p)*E1
            B = I+np.expm1(-PI/p)*E2
            slack = norm((A@B)@(B@A)-(B@A)@(A@B), 2)
            assert slack*np.exp(-8*L*(p+1/p-2)) < 1
            U = I+np.expm1(1j*PI*p)*E1
            V = I+np.expm1(-1j*PI/p)*E2
            R = U@V-V@U
            minimum = eigvalsh(R.conj().T@R)[0]
            close(minimum, (1-np.cos(PI*p))*(1-np.cos(PI/p)))
            assert minimum >= 1-1.e-12
            assert w*eigvalsh(p*C+D/p)[-1] < 1
        close(norm((I-2*E1)@(I-2*E2)-(I-2*E2)@(I-2*E1), 2), 2)
    # For the *same* two generators the multiplicative error is unbounded.
    # B A (B^{-1} e1) / (A B) at that vector can see the large ratio.
    for p in (4, 12, 40, 150):
        beta = np.exp(-PI/p)
        B = I+(beta-1)*E2
        x = np.linalg.solve(B, [1., 0.])
        A = np.diag([np.exp(-PI*p), 1.])
        # In exact arithmetic A B x = exp(-pi p)*e1.
        assert PI*p+np.log(norm(B@A@x)) > 2.8*p


def survival():
    rng = np.random.default_rng(20261225)
    for n in (2, 5, 13):
        for _ in range(40):
            def sample():
                X = rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))
                X = X@X.conj().T
                return X/norm(X, 2)
            A, B = sample(), sample()
            X = A@B
            Y = B@A
            delta = eigvalsh(X@Y-Y@X)[-1]
            assert delta > 0
            ts = np.logspace(-1, 5, 1000)
            price = 2*np.log1p(ts)/ts+delta*ts/2
            assert norm(X-Y, 2) <= np.min(price)
            # Check the intermediate regularized commutator with nontrivial spectra.
            r, s = np.exp(rng.uniform(0., 3.)), rng.uniform(-2., 2.)
            val, vec = np.linalg.eigh(A)
            F = (vec*(1/r+val)**(-1j*s))@vec.conj().T
            assert norm(F@B-B@F, 2) <= abs(s)*r*norm(X-Y, 2)+1.e-13


def ruler():
    theta = np.linspace(-10., 10., 4001)
    rng = np.random.default_rng(527)
    for _ in range(24):
        u, v = rng.uniform(-1, 1, size=2)
        center, width = rng.uniform(-.8, .8), rng.uniform(.2, .6)
        P = rng.uniform(.4, 2)*np.exp(theta)
        Q = rng.uniform(.4, 2)*np.exp(-theta)

        def psi(h):
            x = theta+h-center
            return np.exp(-.25*(x/width)**2+18j*x)

        x = psi(0.)
        den = np.vdot(x, x).real

        def boost(a, b):
            def value(h):
                y = np.exp(-1j*(a*np.expm1(h)*P-b*np.expm1(-h)*Q))*psi(h)
                return np.vdot(x, y).imag/den
            h = .0001
            return 2*PI*(8*(value(h)-value(-h))-value(2*h)+value(-2*h))/(12*h)

        z, l, r, y, d = [boost(*p) for p in [(0, 0), (1, 0), (0, 1), (u, v), (2*u, v/2)]]
        measured = [(z+y-2*d)/(3*(z-l)), (2*z-4*y+2*d)/(3*(z-r))]
        close(measured, [u, v], 2.e-8)
        close([(z-l)/(2*PI), (z-r)/(2*PI)], [abs(x)**2@P/den, abs(x)**2@Q/den], 2.e-8)
        a, b = rng.uniform(0, 2, size=(2, 8))
        defect = .5*np.sum((np.sqrt(a[:, None]*b)-np.sqrt(b[:, None]*a))**2)
        close(defect, a.sum()*b.sum()-np.sqrt(a*b).sum()**2)


if __name__ == "__main__":
    survival()
    heat_examples()
    ruler()
    print("120 positive kernel pairs, 605 massive fibers, 4 finite-ratio witnesses, 24 boost and interval tests")
