"""Tolerance in ticks, Sections 14 and 17 of history-reader.tex.

Check the increment measurement on complex Gram matrices, the finite
well against a Dirichlet-box eigensolver, and the continuum comparison.
These are tests of the limiting experiments, not Gowdy simulations.
"""
from math import cos, pi, sin, sqrt
import numpy as np

from continuous_clock import angle, well


def profile(q, b):
    """Difference norm, accepted mass, slope, intercept and multiplier."""
    d = b/q
    u = sin(d)**2
    x = (sin(b)/cos(d))**2
    xp = (q*sin(2*b)/sin(2*d)+x)/(1-u)
    y = (1-x)/(4*u)
    diff = 2*u*sqrt(xp/(1-x+u*xp))
    return diff, x+y*diff**2, 2*y*diff, x, y


def success(q, speed):
    if speed == 0:
        return 0.
    if speed >= pi/(q+1):
        return 1.
    d = 2*sin(speed/2)
    l, r = 0., pi*q/(2*(q+1))
    for _ in range(64):
        b = (l+r)/2
        if profile(q, b)[0] < d:
            l = b
        else:
            r = b
    return profile(q, (l+r)/2)[1]


def bounds():
    for q in (1, 2, 3, 8, 17, 83, 450):
        end = pi*q/(2*(q+1))
        bs = end*np.linspace(.0002, .9998, 2000)
        ds, ps, slopes, xs, ys = np.array([profile(q, b) for b in bs]).T
        assert np.min(np.diff(ds)) > 0.
        assert np.max(np.diff(slopes)) < 0.
        assert np.min(np.diff(ps)) > 0.
        for j in range(0, len(bs), 29):
            assert np.max(ps-(ps[j]+slopes[j]*(ds-ds[j]))) < 1.e-12
            assert np.max(ps-(xs[j]+ys[j]*ds**2)) < 1.e-12
            assert ps[j]*cos(pi/(2*q))**2 < well(angle(q*ds[j]/2))[1]+1.e-12
        if q == 1:
            assert np.max(abs(ps-ds*np.sqrt(1-ds**2/4))) < 1.e-12
        print(f"q={q:3}  threshold={pi/(q+1):.8f}  "
              f"success at half threshold={success(q, pi/(2*(q+1))):.10f}")


def independent_eigenvectors():
    for q in (1, 2, 3, 6, 11):
        for factor in (.63, .79, .97):
            end = pi*q/(2*(q+1))
            d, p, _, x, y = profile(q, end*factor)
            pad = max(36, 20*q)
            keep = np.pad(np.ones(q), pad)
            off = y*np.diag(np.ones(len(keep)-1), k=1)
            values, vectors = np.linalg.eigh(np.diag(keep-2*y)+off+off.T)
            wave = vectors[:, -1]
            assert abs(values[-1]-x) < 2.e-12
            assert abs(np.dot(keep, wave**2)-p) < 3.e-11
            assert abs(np.linalg.norm(np.diff(wave, prepend=0., append=0.))-d) < 3.e-11
            assert abs(wave[:-1] @ wave[1:]-(1-d*d/2)) < 3.e-11
        t = np.arange(1, q+1)
        compact = np.sin(t*pi/(q+1))*sqrt(2/(q+1))
        assert abs(compact[:-1] @ compact[1:]-cos(pi/(q+1))) < 2.e-15
    print("Passed independent box eigenproblems and compact endpoint check")


def reading(v, q):
    """One coordinate per forbidden pair, followed by the span increments."""
    n = v.shape[1]
    gram = v.T.conj() @ v
    a, b = np.triu_indices(n, k=q)
    pad = np.zeros((len(a), n), dtype=complex)
    k = np.arange(len(a))
    u = np.sqrt(np.abs(gram[a, b]))
    pad[k, a] = u
    pad[k, b] = -gram[a, b]/np.where(u == 0., 1., u)
    augmented = np.vstack((v, pad))
    assert np.max(abs((augmented.T.conj() @ augmented)[a, b])) < 1.e-13
    bound = np.sum(np.abs(pad)**2, axis=0)
    test, _ = np.linalg.qr(augmented)
    out = test[:v.shape[0], :].T.conj() @ v
    i, j = np.indices((n, n))
    hit = (i <= j) & (j < i+q)
    missed = gram.diagonal().real-np.sum(hit*np.abs(out)**2, axis=0)
    assert min(missed) > -1.e-12
    assert max(missed-bound) < 1.e-12
    return max(missed), max(bound)


def measurements():
    rng = np.random.default_rng(1946)
    n = 24
    for q in (1, 2, 3, 7):
        v = np.zeros((n+q-1, n), complex)
        for i in range(n):
            v[i:i+q, i] = rng.normal(size=q)+1j*rng.normal(size=q)
        v /= np.linalg.norm(v, axis=0)
        assert reading(v, q)[0] < 1.e-12
        for eps in (1.e-8, 1.e-4, .02):
            common = rng.normal(size=(2, n))+1j*rng.normal(size=(2, n))
            error, bound = reading(np.vstack((v, sqrt(eps)*common)), q)
        print(f"q={q}  maximum column loss={error:.9f}  upper bound={bound:.9f}")


if __name__ == "__main__":
    bounds()
    independent_eigenvectors()
    measurements()
