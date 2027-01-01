"""Checks for Sections 20-21, spectral ceilings and joint optimality.

No claim about convergence of the full field experiment is inferred
from a finite quadrature. Gaussian log packets serve as smooth probes
of the radial differential operator in the transported axes.
"""
from math import pi, log1p, sqrt, cos, exp
from functools import lru_cache
import mpmath as mp
import numpy as np

from angular_law import modes, price_matrix


def finite_list():
    for m in (2, 3, 4, 9, 22, 51):
        phi = (2*np.arange(m)+1-m)*pi/m
        waves = modes(m, phi)/sqrt(m)
        assert np.max(abs(waves.conj().T @ waves-np.eye(m))) < 2.e-14
        s = waves[:, :-1]
        eig = np.linalg.eigvalsh(s.conj().T @ (np.cos(phi)[:, None]*s))
        assert abs(eig[0]+cos(pi/m)) < 2.e-14
        assert abs(max(abs(phi))-pi*(1-1/m)) < 2.e-14


def discrepancy():
    # Uniform atoms against uniform bins. Find a cyclic matching of
    # the bins minimizing the maximum distance of either endpoint.
    rng = np.random.default_rng(20270101)
    for n in (1, 4, 5, 27):
        for x in (np.zeros(n), np.arange(n)/n, np.sort(rng.random(n))):
            delta = x-np.arange(n)/n
            low, high = min(delta)-1/n, max(delta)
            lift = np.r_[x, x+1]
            arc = max((b-a+1)/n-(lift[b]-lift[a])
                      for a in range(n) for b in range(a, a+n))
            assert abs(high-low-arc) < 1.e-13
            shifts = np.linspace(-1, 1, 10001)[:, None]
            dist = np.maximum(abs(delta-shifts), abs(delta-1/n-shifts))
            assert abs(dist.max(axis=1).min()-arc/2) < .000101


def prolate(q, b):
    k = np.subtract.outer(np.arange(q), np.arange(q))
    return b/pi*np.sinc(b*k/pi)


def band_success():
    nodes, weights = np.polynomial.legendre.leggauss(76)
    for q in (1, 2, 3, 7):
        for b in (pi/5, 1.2, pi/sqrt(3), .95*pi):
            expect = np.linalg.eigvalsh(prolate(q, b))[-1]
            # Independent optimization on the sampled allowed arc,
            # followed by the projection onto q Fourier modes.
            waves = modes(q, b*nodes)*np.sqrt(b*weights[:, None]/(2*pi))
            val, vec = np.linalg.eigh(waves @ waves.conj().T)
            hit = np.linalg.norm(waves.conj().T @ vec[:, -1])**2
            assert abs(val[-1]-expect) < 2.e-13
            assert abs(hit-expect) < 2.e-13
            if q == 1:
                assert abs(hit-b/pi) < 2.e-14


def joint():
    x, wt = np.polynomial.legendre.leggauss(120)
    phi = x*pi
    for q in (1, 2, 3, 6, 12):
        vals, vectors = np.linalg.eigh(price_matrix(q))
        d = sqrt(vals[0])
        top = 2*d+2*pi**2/d
        rho = wt/2*abs(modes(q, phi) @ vectors[:, 0])**2
        assert abs(rho.sum()-1) < 1.e-13
        for ceiling in (4*pi, 4*pi+.2, (4*pi+top)/2, top, 1.2*top):
            a = max(2*d, (ceiling-sqrt(max(0., ceiling**2-16*pi**2)))/2)
            charge = a+4*phi**2/a
            frontier = a+4*d*d/a
            assert max(charge) < ceiling+1.e-13
            assert abs(charge @ rho-frontier) < 2.e-13
            # Direct search over log-uniform radii, including 2pi.
            radii = 2*pi*np.exp(np.linspace(-6, 1, 350001))
            ok = radii+4*pi**2/radii <= ceiling+1.e-13
            brute = min(radii[ok]+4*vals[0]/radii[ok])
            assert -1.e-12 < brute-frontier < .00015
            if q == 1 and ceiling == top:
                assert abs(rho @ (charge-frontier)**2-16*pi*pi/15) < 1.e-12
            if q == 1 and ceiling == 4*pi:
                assert abs(frontier-8*pi/3) < 1.e-13
        print(f"q={q:2d}  min mean={4*d:.8f}  edge there={top:.8f}  "
              f"min mean under 4pi={2*pi+2*d*d/pi:.8f}")


@lru_cache(None)
def axes(L, j):
    with mp.workdps(50):
        x = j*mp.exp(-L)
        u = mp.hankel2(0, x)
        v = -x*mp.hankel2(1, x)
        return float(mp.pi*abs(v)**2/2), float(-mp.pi*mp.re(u*mp.conj(v))/2)


def radial(L, j, a, theta, angular):
    # In the initial momentum r=|P| the unitary radial change acts
    # by multiplication by r before the change to log r. The scaled
    # residual of |Q|^2+|P|^2-2 is computed using the full Laplacian.
    b, chi = axes(L, j)
    eps = exp(-L/2)/L
    y, weight = np.polynomial.hermite.hermgauss(48)
    tau = .5*log1p(2*theta/(L*a))+y*sqrt(L)*eps
    r2 = a/b*np.exp(2*tau)
    k = chi*a/b
    g = -k*np.expm1(2*tau)
    fp = -y/sqrt(L)
    fpp = (y*y-1)/L
    n = round(angular/eps)*eps
    op = r2-2*eps+(g*g+n*n-eps**2+2j*k*eps+(2*eps-2j*g)*fp-fpp)/r2
    wt = weight/sqrt(pi)
    mean = wt @ op
    assert abs(mean.imag) < 1.e-11
    target = 0. if j == 2 else a/b+4*theta**2*b/a
    return j*mean.real, j*sqrt(wt @ abs(op-target)**2)


def radial_check():
    earlier = None
    for L in (24, 64, 256, 640, 1200):
        b1 = axes(L, 1)[0]
        one = radial(L, 1, b1*2*pi, .83*pi, .8/L)
        two = radial(L, 2, 1/sqrt(L), 0., -.4/L)
        five = radial(L, 5, axes(L, 5)[0]*.5, .16, 0.)
        errors = np.array([one[1], two[1], five[1]])
        if earlier is not None:
            assert np.all(errors < earlier)
        earlier = errors
        print(f"L={L:4d}  scaled RMS spectral residuals {errors}")
    assert max(earlier) < .14

def filling():
    # A common dilation envelope can retain coherence that would be
    # lost by leaving the padding oscillator unread. Work in its
    # leading phase representation at the initial mark.
    m = 17
    theta = (2*np.arange(m)+1-m)*pi/m
    eta = 4.e-4
    base = 2*pi+2*theta**2/pi
    extra = 4*pi-base
    x = .5*np.sqrt(eta*np.maximum(extra/5-eta, 0))
    total = base+5*(eta+4*x*x/eta)
    assert max(abs(total-4*pi)) <= 5*eta+1.e-13
    assert max(abs(x)) < sqrt(eta)
    L = 640
    a = eta*axes(L, 5)[0]
    center = .5*np.log1p(2*x/(L*a))
    sigma = exp(-L/2)/sqrt(L)
    # Normalized real Gaussian envelopes in log momentum. Their
    # Fourier intensity is independent of the envelope center.
    overlap = np.exp(-((center[:, None]-center[None, :])/sigma)**2/4)
    unread = overlap.mean()
    assert abs(unread-(2*m-1)/m**2) < 1.e-12
    for y in (.13, 3.7, 10.):
        phase = np.exp(1j*y*(center/sigma))
        for k in range(6):
            recovered = phase.conj()*phase*np.exp(-1j*k*x)
            assert np.linalg.norm(recovered-1)/sqrt(m) <= k*sqrt(eta)+1.e-14
    print(f"Fourier hit at one mark after tracing the filling mode {unread:.8f}")


if __name__ == "__main__":
    finite_list()
    discrepancy()
    band_success()
    joint()
    radial_check()
    filling()
