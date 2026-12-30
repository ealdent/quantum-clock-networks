"""Finite stationary price by a primal and dual computation.

Maximize at fixed q,t by Newton on the simplex, using the inverse
path Laplacian in difference coordinates. No new dependencies.
"""
from math import atanh, log, pi
import numpy as np
from scipy.optimize import brentq
from scipy.linalg import expm, eigvalsh
from scipy.special import entr, i1
from scipy.integrate import quad
from bypass import f, blocks


def cumulants(p, q, t):
    x, y = p[:-1]*q, p[1:]*(1-q)
    u = .5*np.log(x/y)
    d = np.hypot(t, u)
    s, c, z = np.sinh(d)/d, np.cosh(d), np.sqrt(x*y)
    A = z*(c+u*s)-x
    B = z*(c-u*s)-y
    C = .5*z*(t/d)**2*(c-s)
    g = (np.r_[A, 0]+np.r_[0, B])/p
    return A, B, C, g, (p@g)


def maximize(N, q, t):
    p = np.sin(np.arange(1, N+1)*pi/(N+1))**2
    p /= p.sum()
    for k in range(100):
        A, B, C, g, val = cumulants(p, q, t)
        if abs(g-val).max() < 2e-11*(1+val):
            break
        # Sum toward the center so cancellation does not amplify the endpoint residual.
        z = p*(g-val)
        cut = np.where(np.cumsum(p)[:-1] <= .5, np.cumsum(z)[:-1],
                       -np.cumsum(z[::-1])[-2::-1])
        d = -np.r_[0, np.cumsum(cut/C)]
        d -= p@d
        step = min(1., -.8/d.min())
        while step > 1e-11:
            candidate = p*(1+step*d)
            candidate /= candidate.sum()
            if cumulants(candidate, q, t)[4] >= val-2e-14*(1+val):
                p = candidate
                break
            step /= 2
    assert np.all(p > 0) and abs(p.sum()-1) < 2e-13
    assert abs(g-val).max() < 3e-10*(1+val), (N,q,t,abs(g-val).max(),val)
    assert abs(p@g-val) < 1e-12*(1+val)
    theta = A/(A+B)
    avg = A.sum()/val
    U = ((1-avg)*np.cumsum(A)-avg*np.r_[0, np.cumsum(B)[:-1]])
    assert (np.diff(theta) > -1e-9).all() and (U > 0).all()
    assert (U < 2*C).all()
    assert (C >= (2/3-1e-8)*A*B/(A+B)).all()
    hess = np.sum(U*U/C-2*U)/(q*(1-q))**2
    assert hess < 0
    Z, mean, info = blocks(p, q, t)
    assert abs(Z-1-val) < 1e-10*(1+val)
    return val, p, mean, hess, g.max(), info


def exact(N, v):
    t = brentq(lambda s: maximize(N,.5,s)[2]-v, atanh(v)/2, 2.1*atanh(v), xtol=2e-14)
    val, p, mean, _, ceiling, info = maximize(N, .5, t)
    bound = t*v-np.log1p(ceiling)
    assert abs(mean-v) < 1e-12
    assert abs(info-bound) < 6e-11
    assert max(abs(p-p[::-1])) < 1e-10
    if N == 2:
        assert abs(info-2*f(v)) < 5e-12
    if N <= 20:
        # Independent direct matrix exponential and entropy of its two partial traces.
        tau = np.repeat(p/2, 2)
        D = np.zeros((2*N,2*N))
        for j in range(N-1):
            D[2*j,2*j+3] = D[2*j+3,2*j] = 1
        U = expm(np.diag(np.log(tau))+t*D)
        assert abs(U.trace()-1-val) < 1e-12*(1+val)
        U /= U.trace()
        X = U.reshape(N,2,N,2)
        assert abs((D@U).trace()-v) < 1e-12
        assert np.max(abs(X.trace(axis1=1,axis2=3)-np.diag(p))) < 1e-10
        assert np.max(abs(X.trace(axis1=0,axis2=2)-np.eye(2)/2)) < 1e-10
        assert abs(entr(p).sum()+log(2)-entr(eigvalsh(U)).sum()-info) < 1e-10
    return t, info, info-bound


def integral():
    for z in (-3, -1, 0, 1, 3):
        for t in (.05, .3, 1, 3, 7):
            p = np.array([np.exp(z), np.exp(-z)])
            A, B, C, _, _ = cumulants(p, .5, t)
            def weight(s):
                b = 2*t*np.sqrt(s*(1-s))
                return t*t*.5*np.exp(z*(2*s-1))*2*i1(b)/b
            for fun, value in ((lambda s: s,A[0]),(lambda s:1-s,B[0]),(lambda s:s*(1-s), C[0])):
                w = quad(lambda s: weight(s)*fun(s), 0., 1.,epsabs=1e-12,epsrel=1e-12)[0]
                assert abs(w-value) < 1e-12*(1+value)


if __name__ == '__main__':
    integral()
    count = 0
    for N in (2,3,4,5,9,14,32):
        for q in (.2,.4,.5,.6,.8):
            for t in (.2,.9,2.5,4.):
                a, p, _, curvature, _, _ = maximize(N,q,t)
                b = maximize(N,1-q,t)[0]
                assert abs(a-b) < 2e-12*(1+a)
                if q != .5:
                    assert a < maximize(N,.5,t)[0]
                step = .00025
                L, R = [maximize(N,u,t)[0] for u in (q-step,q+step)]
                diff = (L-2*a+R)/step**2
                assert abs(curvature-diff) < 2e-5*abs(curvature)+1e-8
                count += 1
    print("Hessian vs differences", count)
    Nset = (2, 3, 4, 5, 8, 12, 16, 32, 64, 128, 256)
    errors = []
    for v in (.15, .35, .5, .75, .9, .99):
        old = 2.
        for N in Nset:
            t, info, gap = exact(N, v)
            assert f(v) < info < old
            old = info
            errors.append(abs(gap))
            if v == .5:
                print("N", N, "t", round(t, 8), "bits", round(info/log(2), 10))
    print("PASS: 75 integrals and", len(errors), "optima, max dual gap", max(errors))

