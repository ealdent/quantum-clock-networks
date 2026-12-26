"""Scale, spectrum, ground curvature and response from the physical matrix."""
import numpy as np
from scipy.optimize import brentq

from resonance import bare, close, signs


def turns(t):
    return np.arctan2(1., t)


def ground_edge(p):
    """The positive root for N>=3 with b=1."""
    return brentq(lambda c: np.arctan2(p,c).sum()-np.pi, 0., 1., xtol=1.e-15)


def physical(p, t, b=1.):
    H = bare(b*t, b, range(len(p)-1))
    return H/np.sqrt(np.outer(p,p))


def evaluate(p, t, b):
    n = len(p)
    H = physical(p,t,b)
    D = np.diag(np.sqrt(p))
    P = np.eye(n)-np.outer(np.sqrt(p),np.sqrt(p))
    J = np.diag(t)+1j*signs(range(n))
    G = b*P @ D @ J @ D @ P
    close(G @ H, P)
    close(H @ G, P)
    close(G @ np.sqrt(p), 0)
    ev = np.linalg.eigvalsh(H)
    zero = np.argmin(abs(ev))
    close(ev[zero],0)
    ev = np.delete(ev,zero)
    levels = np.sort(1/ev)
    close(np.arctan2(1., t[None,:]-levels[:,None]/(p*b)).sum(axis=1),
          np.pi*np.arange(1,n))
    assert (ev[0]>0) == (turns(t).sum()<np.pi)
    c = ground_edge(p)
    # A normalized determinant gives the imaginary part of the same product.
    for v in [-.27,.034,.32]:
        reference = (np.prod(1+b*v*p*(t+1j))).imag / b
        close(np.linalg.det(H+v*np.eye(n))/np.prod(ev), reference)
    upper = max(abs(levels))/b
    assert upper >= c-1.e-8
    if ev.min()>0:
        assert upper>2*c
    return upper


def cyclic(p):
    # Half central angles, including the case where the center lies
    # outside the convex polygon and one arc is longer than a semicircle.
    j = np.argmax(p)
    assert p[j] < .5
    high = 1/p[j]

    def alpha(u):
        return np.arcsin(np.minimum(1.,p*u))

    if alpha(high).sum() >= np.pi:
        u = brentq(lambda z: alpha(z).sum()-np.pi, 0., high, xtol=1.e-15)
        a = alpha(u)
    else:
        u = brentq(lambda z: alpha(z).sum()-2*alpha(z)[j], 1.e-12, high, xtol=1.e-15)
        a = alpha(u)
        a[j] = np.pi-a[j]
    v = np.exp(2j*np.cumsum(np.r_[0,a]))/(2*u)
    close(a.sum(), np.pi)
    close(v[0],v[-1])
    close(abs(np.diff(v)),p)
    area4 = 2*np.sum((v[:-1].conj()*v[1:]).imag)
    close(area4,np.dot(p**2,1/np.tan(a)))
    return a,area4


def test_spectra(rng):
    cases, major = 0,0
    for n in range(3,14):
        for j in range(10):
            p = rng.uniform(.15,1.,n)
            p /= p.sum()
            c = ground_edge(p)
            t = rng.normal(size=n)
            b = rng.uniform(.4,2.)
            evaluate(p,t,b)
            a = rng.uniform(.01,1.,n)
            a *= rng.uniform(.43,.98)*np.pi/a.sum()
            t = 1/np.tan(a)
            evaluate(p,t,b)
            close(evaluate(p,(c+.01)/p,b),2*c+.01)
            if n%2:
                close(evaluate(p,np.zeros(n),b),c)
            if p.max()<.5:
                ang,area = cyclic(p)
                major += int(ang.max()>np.pi/2)
                assert np.dot(p*p,t)>area
                # The boundary is singular. Shift in the metric so
                # the projection has exactly the desired small eigenvalue.
                shift = 1.e-4
                edge = 1/np.tan(ang)+shift/p
                close(np.dot(p*p,edge)-area,shift)
                H = physical(p,edge,b)
                close(np.linalg.eigvalsh(H)[-1]*shift*b,1)
                cases += 1
    # A dominant reading can give the opposite curvature sign in a ground model.
    p = np.array([.7,.2,.1])
    angles = np.array([np.pi-.03,.018,.009])
    t = 1/np.tan(angles)
    assert np.dot(p*p,t)<0 and turns(t).sum()<np.pi
    evaluate(p,t,.9)
    print(f"PASS 110 probability profiles, {cases} cyclic witnesses ({major} major arcs), dominant counterexample")


def half(t,p,x):
    return turns(t+1/(p*x)).sum()


def test_obstruction(rng):
    trials = 0
    for n in [72,112,224,1024]:
        for j in range(120):
            p = rng.uniform(.94,1.,n)
            p /= p.sum()
            delta = p.max()
            a = rng.exponential(size=n)
            a *= rng.uniform(.03,.999)*np.pi/a.sum()
            if j%2:
                eps = p[0]*rng.uniform(.5,2.5)
                a[0] = 0
                a *= .9*eps/a.sum()
                a[0] = np.pi-eps
            t = 1/np.tan(a)
            x, y = half(t,p,1),half(t,p,2)
            assert a.sum() < np.pi and delta <= 1/64
            assert max(abs(2*x-2),abs(2*y-4))>.35
            if y <= .75*np.pi:
                assert x <= np.pi/(np.pi+1)+4*delta
            trials += 1
    # Defeat an attempted *single* positive-energy test by tuning one site.
    for n in [65,257,2049]:
        p = np.ones(n)/n
        a = np.zeros(n) + .1/n**2
        remainder = half(1/np.tan(a[1:]),p[1:],1.)
        a[0] = turns(1/np.tan(1.-remainder)-n)
        assert a.sum()<np.pi
        t = 1/np.tan(a)
        close(half(t,p,1),1.)
        assert half(t,p,2)>.75*np.pi
        if n==65:
            # Check positivity in physical coordinates for the tuned example.
            assert np.linalg.eigvalsh(physical(p,t))[1]>0
    for n in [65,129,257]:
        p = np.ones(n)/n
        c = 1/(n*np.tan(np.pi/n))
        close(ground_edge(p),c)
        # A nearly optimal ground sequence, and a two-sided sequence.
        H = physical(p,np.zeros(n))
        Q = physical(p,(c+1/n)/p)
        assert np.linalg.eigvalsh(H)[0]<0 and np.linalg.eigvalsh(Q)[1]>0
        for x in [1.,2.]:
            assert abs(half(np.zeros(n),p,x)-x) <= x**3/(3*n*n)
            close(half((c+1/n)/p,p,x),n*np.arctan(x/(n*(1+(c+1/n)*x))))
    print(f"PASS {trials} two-energy tests, 3 tuned single-energy false positives and 3 refinements")


if __name__ == "__main__":
    seed = np.random.default_rng(164941)
    test_spectra(seed)
    test_obstruction(seed)
