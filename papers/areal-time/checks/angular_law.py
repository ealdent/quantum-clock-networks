"""Numerical checks of Section 18 in the angular experiment.

All phase integrations use deterministic quadrature. The checks compare
independent spectral and measurement formulas. A sampled support test
does not establish optimality on its own.
"""
from math import pi, sin, sqrt
import numpy as np

from history_success import midpoint, moments, parameter
from long_grid import formula


def price_matrix(q):
    k = np.abs(np.arange(q)[:, None]-np.arange(q))
    return np.where(k == 0, pi*pi/3, 2*(-1.)**k/np.maximum(1, k)**2)


def modes(q, phi):
    return np.exp(1j*phi[:, None]*np.arange(q))


def toeplitz(basis, g):
    return basis.T.conj() @ ((g/g.size)[:, None]*basis)


def prices():
    phi = midpoint(1 << 15)
    for q in (1, 2, 3, 4, 5, 9, 21, 81):
        matrix = price_matrix(q)
        values, u = np.linalg.eigh(matrix)
        cost = 4*sqrt(values[0])
        assert 8*sin(pi/(2*(q+1)))-1.e-12 < cost < 4*pi/q
        if q <= 3:
            exact = 4*sqrt(pi*pi/3+[0., -2., (1-sqrt(129))/4][q-1])
            assert abs(cost-exact) < 1.e-13
        # Form a density on the whole circle. Beyond q-1 every
        # coefficient is zero. The q accepted Fourier modes carry unit mass.
        wave = modes(q, phi) @ u[:, 0]
        prob = abs(wave)**2/len(phi)
        assert abs(prob.sum()-1.) < 1.e-12
        assert abs(prob @ (phi*phi)-values[0]) < 5.e-9
        assert max(abs(np.fft.fft(prob)[q:len(phi)-q+1])) < 2.e-13
        print(f"q={q:2}  price={cost:.9f}  rescaled={cost*q:.8f}")


def root(m, potential):
    # Solve the q by q system, using the same nodes for every candidate.
    lo, hi = 0., 1.
    for _ in range(55):
        lam = (lo+hi)/2
        value = np.linalg.eigvalsh(toeplitz(m, 1/(lam+potential)))[-1]
        if value > 1:
            lo = lam
        else:
            hi = lam
    lam = (lo+hi)/2
    eig, u = np.linalg.eigh(toeplitz(m, 1/(lam+potential)))
    assert abs(eig[-1]-1.) < 3.e-12
    field = (m @ u[:, -1])/(lam+potential)
    field /= np.linalg.norm(field)
    return lam, field


def accuracy():
    phi = midpoint(120)
    for q in (1, 2, 3, 5, 9):
        m = modes(q, phi)
        # Independent ambient eigenproblem for the acceptance projector
        # minus a multiplication operator. Include an asymmetric test.
        for g in (.2*(1-np.cos(phi)), .5*phi**2, (1-np.cos(phi))*(2+np.sin(phi))):
            lam, f = root(m, g)
            test = m @ m.T.conj()/len(phi)-np.diag(g)
            eig = np.linalg.eigvalsh(test)[-1]
            assert abs(lam-eig) < 2.e-12
            assert np.linalg.norm(test @ f-lam*f) < 2.e-12
            hit = np.linalg.norm(m.T.conj() @ f)**2/len(phi)
            assert abs(lam-hit+abs(f)**2 @ g) < 1.e-12
    phi = midpoint(1 << 16)
    for e in (.3, 1., 2., 4., 2*pi):
        a = parameter(e/4)
        radius, predicted, slope = moments(a)
        lam, f = root(modes(1, phi), slope*phi**2/(2*radius))
        observed = abs(f.sum())**2/len(f)
        assert abs(observed-predicted) < 2.e-9
        assert abs(lam+slope*radius/2-predicted) < 2.e-9
        assert abs(np.linalg.norm(phi*f)-radius) < 2.e-9
    print("Passed resolvent tests and the independent one-mark success curve")


def angles(x, k):
    l, r = np.zeros_like(x), x.copy()
    for _ in range(51):
        t = (l+r)/2
        ok = t+k*np.sin(t) <= x
        l = np.where(ok, t, l)
        r = np.where(ok, r, t)
    return (l+r)/2


def contacts():
    # Minimize half squared displacement plus k times (1 - cos input).
    # Uniform phi at q=1 recovers the independent closed form. Check
    # both the minimizing polynomial and the resulting input overlap.
    x = (np.arange(16384)+.5)*pi/16384
    for q in (1, 2, 3, 5):
        m = modes(q, x)
        prev = -1.
        for k in (.1, .75, 1., 1.25, 3., 10.):
            y = angles(x, k)
            g = .5*(x-y)**2+k*(1-np.cos(y))
            values, vecs = np.linalg.eigh(toeplitz(m, g).real)
            prob = abs(m @ vecs[:, 0])**2/len(x)
            r = prob @ np.cos(y)
            v = prob @ (x-y)**2
            assert abs(.5*v+k*(1-r)-values[0]) < 1.e-12
            assert r > prev
            prev = r
            if q == 1:
                r0, v0 = formula(k)
                assert abs(r-r0) < 9.e-8 and abs(v-v0) < 2.e-7
            if q == 2:
                assert np.max(abs(len(x)*prob-1-np.cos(x))) < 5.e-14
            z = np.random.default_rng(760+q).normal(size=(q, 64))
            z /= np.linalg.norm(z, axis=0)
            assert np.min(np.sum(z*(toeplitz(m, g).real @ z), axis=0)) > values[0]-2.e-14
    print("Passed angular coupling and polynomial tests")


def finite_windows():
    # Arbitrary complex columns broken down by answer and internal
    # coordinate. Fourier projection must have the claimed success.
    rng = np.random.default_rng(3920)
    for q, n in ((1, 18), (3, 31), (7, 9)):
        v = rng.normal(size=(n, 4, n))+1j*rng.normal(size=(n, 4, n))
        v /= np.linalg.norm(v)
        j = np.arange(n)
        y = np.arange(n)
        hit = (y[:, None] <= j) & (j < y[:, None]+q)
        phi = midpoint(6*n)
        raw = np.einsum('tj,yij->tyi', modes(n, phi), v)
        raw *= modes(n, phi).conj()[:, :, None]
        projected = np.einsum('tk,tyi->kyi', modes(q, phi).conj(), raw)/len(phi)
        success = np.linalg.norm(projected)**2
        assert abs(np.linalg.norm(v*hit[:, None, :])**2-success) < 1.e-13
        p = np.einsum('tk,kyi->tyi', modes(q, phi), projected)/sqrt(success)
        affinity = np.mean(np.linalg.norm(raw, axis=(1, 2))*np.linalg.norm(p, axis=(1, 2)))
        assert success <= affinity**2+1.e-12 <= 1.+2.e-12
    print("Passed arbitrary-column projection tests")


if __name__ == "__main__":
    prices()
    accuracy()
    contacts()
    finite_windows()
