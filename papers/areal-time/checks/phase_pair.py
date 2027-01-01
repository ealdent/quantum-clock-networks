"""Two preparation phases. Deterministic quadrature and convex disk minimization.

The supporting inequalities, integrated minima and equality conditions
have separate Lean proofs. Here the limits and numerical values are tested.
"""
from math import pi, sqrt
from functools import lru_cache
import numpy as np


@lru_cache(None)
def gauss(n):
    return np.polynomial.legendre.leggauss(n)


def nodes(edges, n=64):
    t, w = gauss(n)
    l, r = np.array(edges[:-1])[:, None], np.array(edges[1:])[:, None]
    return ((l+r+(r-l)*t)/2).ravel(), ((r-l)*w/2).ravel()


def kernels(a, t, rho=0.):
    v = t/a
    theta = np.arctan2(a, t)
    h = (1+v*v)*theta
    k = 2*theta*h
    slope = 2*v*theta-1
    f = theta-v/(1+v*v)
    curvature = 2*f
    if rho:
        slope += rho*4*theta*(v*theta-1)
        curvature += rho*4*(f*f+1/(1+v*v)**2)
    grad = np.array([h+rho*k-v*slope, slope])
    return a*h, a*k, grad, np.array([-v, np.ones_like(v)]), curvature/a


def disk(s, rho=0., n=64):
    """At s=0 solve h+rho k. For s>0 optimize the rotating complex point."""
    if s == 0:
        edges = [0., .5, .8, .9, .95]+[1-10.**(-k) for k in range(2, 11)]+[1.]
        if rho >= 1.:
            pivot = sqrt(1-1/(6*pi*pi*rho*rho))
            radii = 2.**np.arange(-1, 25)/(36*pi*pi*rho**3)
            focus = np.r_[pivot-radii, pivot, pivot+radii]
            edges = np.unique(np.r_[edges, focus[(focus > 0) & (focus < 1)]])
    else:
        edges = np.linspace(0, 1, max(1, int(s/5)+1)+1)
    u, w = nodes(edges, n)
    scale = min(1., s)
    cs, sn = np.cos(s*u*u), np.sin(s*u*u)

    def rotate(x):
        return np.array([cs*x[0]+sn*x[1], -sn*x[0]+cs*x[1]])

    def evaluate(x):
        if s:
            a = cs*x[0]-sn*x[1]+2*np.sin(s*u*u/2)**2/scale
            t = cs*x[1]+sn*x[0]-sn/scale
        else:
            a, t = x[0], x[1]-u*u
        h, k, g, z, f2 = kernels(a, t, rho)
        gradient = rotate(g) @ w
        q = rotate(z)
        hessian = (q*(w*f2)) @ q.T
        return w@h, w@k, gradient, hessian

    if s >= .3:
        x = np.array([1., 0.])
    else:
        x = np.array([.11/(1+2.3*rho)**3, 1-.23/(1+2.3*rho)**2])
    for _ in range(70):
        h, k, grad, hess = evaluate(x)
        step = np.linalg.solve(hess, grad)
        if np.linalg.norm(step) < 3.e-14 and np.linalg.norm(grad) < 2.e-8:
            break
        for _ in range(44):
            y = x-step
            if 2*y[0] > scale*(y @ y):
                h1, k1, _, _ = evaluate(y)
                if h1+rho*k1 <= h+rho*k-.02*(grad @ step)+4.e-15:
                    x = y
                    break
            step *= .5
        else:
            raise AssertionError((s, rho, x, grad))
    assert np.linalg.norm(grad) < 2.e-7, (s, rho, x, grad)
    assert min(np.linalg.eigvalsh(hess)) > 0
    factor = scale/s if s else 1.
    return factor*h, factor*k, x


def chords():
    rng = np.random.default_rng(81726)
    for _ in range(250):
        t = rng.uniform(0., 2*pi*rng.uniform(1, 10), size=30)
        p = rng.dirichlet(np.ones(len(t)))
        z = np.exp(1j*t) @ p
        q = abs(1-z)**2/(2*(1-z.real))
        d = 2*np.arctan2(1-z.real, z.imag)
        assert abs(1-q+q*np.exp(1j*d)-z) < 2.e-15
        h, k, *_ = kernels(1-z.real, z.imag)
        assert abs(h-q*d) < 3.e-14 and abs(k-q*d*d) < 1.e-13
        assert h < p @ t and k < p @ (t*t)
        for j in (1, 2):
            slope = d**j*np.sin(d)/(1-np.cos(d))-j*d**(j-1)
            height = (d**j-slope*np.sin(d))/(1-np.cos(d))
            assert min(t**j-height*(1-np.cos(t))-slope*np.sin(t)) > -1.e-13


def limits():
    h, k, z = disk(0)
    x = 2*pi/sqrt(1/3+h)
    mean, var = 8*pi*pi/x, x*k
    assert max(abs(z-[.105743903284696, .769275861057903])) < 1.e-12
    assert abs(mean-11.814973063833) < 1.e-11 and abs(var-4.019802491079) < 1.e-11
    print(f"close alternatives   j0={h:.12f}  P(0+)={mean:.10f}  V*={var:.10f}")
    for s in (.00001, .001, .02, .1, .5, 1., 2., 5., 10., 40., 200., 1000.):
        j, l, _ = disk(s)
        j2, l2, _ = disk(s, n=96)
        assert max(abs(j-j2), abs(l-l2)) < 2.e-9
        assert 0 < j*s < pi/2
        if s < .1:
            assert abs(j-h) < .04*s and abs(l-k) < s
        if s > 10:
            ratio = (pi/2-j*s)*s
            assert abs(ratio-(pi*pi+4)/16) < 2./sqrt(s)
    # Independent scalar minimization of the finite-separation expression.
    for sep in (.00001, .005, .1, 1., 5., 20.):
        def cost(t):
            return 4*pi*pi/t+t*(1/3+disk(sep*t)[0])
        grid = np.linspace(2*pi, 2*pi*(3+sqrt(6)), 27)
        index = np.argmin([cost(t) for t in grid])
        lo, hi = grid[max(0, index-1)], grid[min(len(grid)-1, index+1)]
        for _ in range(43):
            a, b = (2*lo+hi)/3, (lo+2*hi)/3
            if cost(a) < cost(b):
                hi = b
            else:
                lo = a
        value = cost((lo+hi)/2)
        print(f"sigma={sep:.6f}  numerical minimum={value:.10f}")
        assert 4*pi/sqrt(3) < value < 4*pi
        if sep < .01:
            assert abs(value-mean) < 2*sep
        if sep >= 5:
            pred = 4*pi/sqrt(3)+pi/(2*sep)-(pi*pi+4)/(32*pi*sqrt(3)*sep**2)
            assert abs(value-pred) < .02*sep**(-2.5)


def fluctuation_curve():
    previous_v, previous_m = 10., 0.
    for rho in (0., .01, .1, 1., 4., 10., 25., 60.):
        h, k, z = disk(0, rho)
        h2, k2, z2 = disk(0, rho, n=96)
        assert max(abs(h-h2), abs(k-k2), max(abs(z-z2))) < 2.e-10
        x = 2*pi/sqrt(1/3+h+rho*k)
        mean, var = 4*pi*pi/x+x*(1/3+h), x*k
        assert var < previous_v and mean > previous_m
        if rho:
            assert previous_m+rho*previous_v > mean+rho*var
        previous_v, previous_m = var, mean
        ratio = (4*pi-mean)/(3*var**2/(4*pi))**(1/3)
        print(f"penalty={rho:6.2f}  V={var:.10f}  N={mean:.10f}  ratio={ratio:.7f}")
        if rho >= 10:
            assert abs(ratio-1) < 1/rho


if __name__ == "__main__":
    chords()
    limits()
    fluctuation_curve()
    print("complex chords, disk minima, fluctuation curve and both separations OK")
