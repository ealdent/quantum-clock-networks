"""Independent checks of the comparison for moving clock-field states.

Use direct Hankel fundamentals, a finite-difference velocity of the
pullback map and full covariance matrices on small frequency bands.
No random simulation of clock data or asymptotic extrapolation.
"""
from __future__ import annotations

from functools import lru_cache

import mpmath as mp
import numpy as np

from vacua import covariance, fundamental, gap, params


def circle():
    with mp.workdps(110):
        for delta in [mp.mpf(0), mp.mpf("1e-18"), mp.mpf(".7")]:
            a = covariance(mp.mpf(".4"), mp.mpf("-.3"))
            b = covariance(mp.mpf(".4")+delta, mp.mpf("-.3")-delta)
            d = mp.sqrt(4+gap(a, b))
            if delta:
                p = 2*(a[0, 0]*b[1, 0]-a[1, 0]*b[0, 0])
                q = 2*(a[1, 0]*b[1, 1]-a[1, 1]*b[1, 0])
                r = a[0, 0]*b[1, 1]-a[1, 1]*b[0, 0]
                w = mp.matrix([[p, r], [r, q]])
                w /= mp.sqrt(-mp.det(w))
            else:
                w = mp.matrix([[0, 1], [1, 2*a[0, 1]/a[0, 0]]])
            for e in [d-2, mp.mpf(2), mp.mpf(20)]:
                c = (2+e)/d
                v = c*(a+b)/d+mp.sqrt(max(c*c-1, 0))*w
                assert abs(mp.det(v)-1) < mp.mpf("1e-80")
                for g in [a, b]:
                    assert abs(gap(g, v)-e) < mp.mpf("1e-80")
                    h, y = params(g)
                    frame = mp.matrix([[1, 0], [y, h]])/mp.sqrt(h)
                    rho, shift = params(frame**-1*v*(frame.T**-1))
                    # Compute the complex pair ratio from the oscillator
                    # width in each reference, independently of the cost.
                    z = rho-1j*shift
                    beta = (1-z)/(1+z)
                    assert abs(abs(beta)**2-e/(4+e)) < mp.mpf("1e-80")
    print("PASS common covariance and pair probabilities, including coincident references")


@lru_cache(maxsize=2000)
def frame(j, t, nu):
    m = fundamental(j*t)
    # Fix the phase so its large-j expansion begins at j*t.
    m *= rotation(mp.pi/4)
    if nu == 2:
        return m
    g = 1/(m*m.T)[0, 0]
    # Raw momentum uses mu=1/2. In the uncertain row M is fixed
    # and mu varies along the comparison only.
    M = 1/(2*t) if nu == 1 else mp.mpf(".19")
    return mp.matrix([[g, 0], [-M/j, 1]])*m/mp.sqrt(g)


def rotation(x):
    c, s = mp.cos(x), mp.sin(x)
    return mp.matrix([[c, s], [-s, c]])


def coord(x):
    return mp.mpc((x[0, 0]-x[1, 1])/2, x[1, 0])


def generators():
    with mp.workdps(115):
        t = mp.mpf("1.3")
        h = mp.mpf(".013")
        dt = mp.mpf("1e-34")
        z = mp.mpc(".3", "-.17")
        w = mp.sqrt(1+abs(z)**2)
        a = mp.matrix([[w+z.real, z.imag], [z.imag, w-z.real]])
        for nu in (1, 2, 3):
            v = 1/(t+h)
            leading = {1: 1j*v**2/2, 2: v**3/4,
                       3: -1j*(2*mp.mpf(".19")*v**3+3*v**4)/8}[nu]
            for j in [1, 5, 17, 60, 300, 1100]:
                def T(u):
                    return frame(j, t+u, nu)*rotation(-j*u)

                m = T(h)**-1
                c = m*(T(h+dt)-T(h-dt))/(2*dt)
                sym = 2*coord((c+c.T)/2)
                omega = (c[0, 1]-c[1, 0])/2
                assert abs(sym*j**nu*mp.exp(-2j*j*t)-leading)*j < 2
                assert abs(omega)*j < 2
                # Pull back the infinitesimal change of the output by the
                # original inverse transformation.
                n1, n2 = m*T(h+dt), m*T(h-dt)
                observed = coord(n1*a*n1.T-n2*a*n2.T)/(2*dt)
                assert abs(observed-(sym*w-2j*omega*z)) < mp.mpf("1e-55")
    print("PASS Hankel counterrotation, leading term and pulled-back velocity in every row")

def blocks(n, p, nu, delta, a):
    # Use coordinates multiplied by j^(p/2) and remove the center
    # phase by a unitary diagonal transformation. Real and imaginary
    # coordinates then have the same real Gaussian covariance.
    j = np.arange(1., n+1)
    d = j**(p/2-nu)
    S, L = d@d, d.sum()**2
    gamma = (1-a)/2
    Y = max(S, min(L, (L/delta)**(1/(1+gamma)))) if delta else L
    k = max(1., delta*Y**gamma)
    np.testing.assert_allclose(Y, max(S, L/k), rtol=1.e-13)
    b = int(np.ceil(k))
    if b > 1:
        assert b*b*Y**(a-1) <= 4.000001*delta**2
    ranges = [slice(i, min(i+b, n)) for i in range(0, n, b)]
    root = np.array([np.linalg.norm(d[r]) for r in ranges])
    u = root.sum()/root
    np.testing.assert_allclose((u*root**2).sum(), root.sum()**2)
    np.testing.assert_allclose((1/u).sum(), 1.)
    cost = 0.
    bound = np.zeros(9)
    for r, scale in zip(ranges, u, strict=True):
        y = (j[r]-r.start)/b
        # Sum the covariance series analytically.
        floor = d[r]**2+Y/j[r]**2
        matrix = np.diag(floor)+scale*np.outer(d[r], d[r])/(1.-np.outer(y, y)/2.)
        cost += 2*np.trace(matrix)
        np.linalg.cholesky(matrix)
        shifts = d[r, None]*np.exp(2j*np.outer(y, np.linspace(-1., 1., bound.size)))
        image = np.linalg.solve(matrix, shifts)
        bound += np.sum(image*shifts.conj(), axis=0).real
    assert cost <= 2*S+np.pi**2/3*Y+4.000001*root.sum()**2
    assert cost/Y < 40
    assert bound.max() <= np.exp(4*np.sqrt(2))
    return cost/Y, bound.max()


def second_order():
    # Integrate against a correlated Gaussian on the real/imaginary
    # coordinates of two modes. Whitening is not an isometry of the
    # usual derivative norm. The trace of the square is invariant.
    sigma = np.kron(np.array([[.05, .024], [.024, .018]]), np.eye(2))
    root = np.linalg.cholesky(sigma)
    inv = np.linalg.inv(sigma)
    r = np.array([[.19, .08], [-.12, .01]])
    omega = [.63, -.5]
    J = np.array([[0., 1.], [-1., 0.]])
    for order in [11, 19]:
        x, weight = np.polynomial.hermite_e.hermegauss(order)
        weights = np.prod(np.array(np.meshgrid(*[weight]*4)), axis=0).ravel()/(2*np.pi)**2
        z = np.array(np.meshgrid(*[x]*4)).reshape(4, -1).T@root.T
        velocity = np.zeros_like(z)
        trace = np.zeros(z.shape[0])
        second = np.zeros_like(trace)
        for index in [0, 1]:
            sl = slice(2*index, 2*index+2)
            h = z[:, sl]
            w = np.sqrt(1.+(h*h).sum(axis=1))
            velocity[:, sl] = w[:, None]*r[index]+omega[index]*h@J.T
            jac = np.einsum("a,ib->iab", r[index], h/w[:, None])+omega[index]*J
            trace += np.einsum("iaa->i", jac)
            second += np.einsum("iab,iba->i", jac, jac)
        score = (z@inv*velocity).sum(axis=1)-trace
        lhs = weights@(score**2)
        rhs = weights@((velocity@inv*velocity).sum(axis=1)+second)
        assert abs(weights@score) < 1.e-11
        assert abs(lhs-rhs) < (1.e-8 if order == 11 else 1.e-11)
    print(f"PASS Gaussian integration by parts with correlated inputs, discrepancy {lhs-rhs:.2g}")


if __name__ == "__main__":
    circle()
    generators()
    second_order()
    data = [blocks(n, p, nu, delta, a)
            for n in [1, 7, 33, 128, 193]
            for nu in [1, 2, 3]
            for p in [0, 2*nu-2, 2*nu-1, 2*nu+.3]
            for delta in [0., .01, 1., 5., 1000.]
            for a in [0., .43, 1.]]
    print(f"PASS {len(data)} block comparisons, maximum cost/Y and shift squared",
          np.round(np.max(data, axis=0), 7))
