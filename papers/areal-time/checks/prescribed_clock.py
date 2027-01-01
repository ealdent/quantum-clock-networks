"""Finite exact-marginal clock calculations, Sections 11 and 12.

No assumption that a square-root measurement is optimal. Complex
matrices are Gram matrices with subnormalized columns. The raw field
transport and the asymptotic reduction are outside these checks.
"""
from math import pi, sqrt
import numpy as np


def assert_close(x, y, tolerance=1e-11):
    assert np.max(np.abs(np.subtract(x, y))) < tolerance


def decisions(f):
    d, u = np.linalg.eigh(f)
    assert d.min() > -1e-11
    root = (u*np.sqrt(d.clip(min=0))[None, :]) @ u.T.conj()
    assert_close(root.T.conj() @ root, f)
    probabilities = np.abs(root)**2
    error = probabilities.sum(axis=0)-probabilities.diagonal()
    g = np.abs(f)
    np.fill_diagonal(g, 0.)
    d = np.diag(f).real
    assert np.min(probabilities.diagonal()*(d*d+(g*g).sum(axis=0))-d**3) > -1e-10
    assert np.max(2*error-np.linalg.norm(g, axis=0)) < 1e-10
    return error


def random_increments(m, rng):
    t, s, c = 4, 5, 3  # tags, angles per tag, vector dimension
    h = rng.normal(size=(t, s, c, m)) + 1j*rng.normal(size=(t, s, c, m))
    h *= np.exp(rng.normal(size=(t, s, 1, m)))
    h[0, :, :, :m//2] = 0.
    h[1, :, :, m//2:] *= 1e-5
    h /= np.linalg.norm(h.reshape(-1, m), axis=0)
    r = h.conj().swapaxes(2, 3) @ h
    angles = rng.uniform(-pi, pi, size=(t, s))
    angles[0] = 0.
    a = 2*np.sqrt(np.sum(angles**2*np.trace(r, axis1=2, axis2=3).real, axis=1)
                  / np.trace(r.sum(axis=1), axis1=1, axis2=2).real)
    e = np.zeros_like(angles)
    e[1:, :] = a[1:, None]+4*angles[1:, :]**2/a[1:, None]
    return r, angles, a, e


def rotate(r, theta):
    d = np.exp(-1j*theta[..., None]*np.arange(r.shape[-1]))
    return (d.conj()[..., :, None]*r*d[..., None, :]).sum(axis=1)


def gaussian(f, z):
    """Integrate measurement losses at each observed value by a grid."""
    observed = np.linspace(z.min()-9., z.max()+9., 721)
    amp = np.exp(-.25*(observed[:, None]-z[None, :])**2)/(2*pi)**.25
    assert_close(np.trapezoid(amp**2, observed, axis=0), 1.)
    err = np.array([sum(decisions(x[:, None]*f0*x[None, :]) for f0 in f)
                    for x in amp])
    return np.trapezoid(err, observed, axis=0)


def arbitrary():
    m = 11
    rng = np.random.default_rng(189426)
    i = np.arange(m)
    k = np.abs(i[:, None]-i[None, :])
    r, theta, _, e = random_increments(m, rng)
    for d in (0., .5, 1.7):
        z = 2*m*d*(1-np.exp(-i/(2*m)))
        g = r.sum(axis=(0, 1))
        f = rotate(r, theta)
        assert_close(np.diag(g), 1.)
        assert_close(np.diag(f.sum(axis=0)), 1.)
        c = np.einsum("tsii,ts->i", r, e).real
        assert np.max(np.abs(g-f.sum(axis=0))-k*(c[:, None]+c[None, :])/8) < 1.e-11
        err = gaussian(f, z)
        q = np.exp(-.125*(z[:, None]-z[None, :])**2)
        visible = np.abs(f).sum(axis=0)
        np.fill_diagonal(visible, 0.)
        assert np.max(q*visible-np.sqrt(err[:, None])-np.sqrt(err[None, :])) < 1.e-10
        assert np.max(2*err-(q*visible).sum(axis=0)) < 1.e-10
        print(f"unequal weights  d={d:.2f}  price={c.mean():.5f}"
              f"  mean error={err.mean():.6f}  maximum={err.max():.6f}")


def windows():
    m = 21
    i = np.arange(m)
    k = np.abs(i[:, None]-i[None, :])
    r, theta, a, e = random_increments(m, np.random.default_rng(442))
    g, f = r.sum(axis=(0, 1)), rotate(r, theta)
    for n in (1, 2, 5, 8, 35):
        x = np.linspace(-pi, pi, 4096, endpoint=False)
        weights = np.abs(np.exp(1j*np.outer(x, np.arange(n))).sum(axis=1))**2/(n*len(x))
        assert_close(weights.sum(), 1.)
        # Independently evaluate phases, expected indicator of sharing a
        # block, and the closed triangular taper.
        t = np.maximum(1-k/n, 0.)
        d = np.exp(-1j*np.outer(x, i))
        assert_close(d.T.conj() @ (weights[:, None]*d), t)
        block = (i+np.arange(n)[:, None])//n
        prob = np.mean(block[:, None, :] == block[:, :, None], axis=0)
        assert_close(prob, t)
        s = pi/sqrt(2*n)
        phi = np.angle(np.exp(1j*(theta[:, :, None]+x)))
        radius = np.minimum(a+2*s, 2*pi)[:, None]
        price = radius+4*(phi**2 @ weights)/radius
        assert np.max(price-e-4*s) < 1.e-10
        assert_close(g*weights.sum(), g)
        assert_close(rotate(r, theta)*prob, f*t)
        visible = np.abs(f).sum(axis=0)
        bound = sum(np.diag(visible, h).sum() for h in range(1, n))
        loss = sum(decisions(x*t) for x in f)
        assert loss.sum() <= bound+1e-11
        assert np.max(2*loss-(visible*(0 < k)*(k < n)).sum(axis=0)) < 1.e-10
    print("Fourier smearing, random blocks, extra price and error bounds passed")

def stationary():
    # Finite atomic laws. Uniform source midpoints assigned to the
    # target masses in circular order. Shift to center the displacements.
    for alpha, counts in [([0.], [1024]), ([-pi/3, pi/3], [512, 512]),
                          ([-2.9, -1.1, .8, 2.3], [131, 5, 701, 187])]:
        target = np.repeat(alpha, counts)
        size = len(target)
        phi = (np.arange(size)+.5)*(2*pi/size)-pi+target.mean()
        theta = phi-target
        assert np.max(np.abs(theta)) < pi
        # Exact average for the uniform law within each midpoint cell.
        cost2 = np.mean(theta**2)+(pi/size)**2/3
        m = 65
        marks = np.arange(m)
        v = np.exp(-1j*np.outer(target, marks))/sqrt(size)
        gamma = v.T.conj() @ v
        u = np.exp(-1j*np.outer(theta, marks))*v
        assert_close(u.T.conj() @ u, np.eye(m))
        eig, basis = np.linalg.eigh(gamma)
        assert len(alpha) == np.count_nonzero(eig > 1.e-9)
        # Recover an extension from these finite Gram vectors alone.
        a = (np.sqrt(eig[-len(alpha):])*basis[:, -len(alpha):]).T.conj()
        shift = a[:, 1:] @ np.linalg.pinv(a[:, :-1])
        assert_close(shift.T.conj() @ shift, np.eye(len(alpha)))
        assert_close(shift @ a[:, :-1], a[:, 1:])
        z, q = np.linalg.eig(shift)
        p = np.abs(q.T.conj() @ a[:, 0])**2
        for length in (m, 2049, 32769):
            k = np.arange(1, length)
            moment = (z[:, None]**k*p[:, None]).sum(axis=0)
            if length == m:
                assert_close(moment, gamma[0, 1:])
            series = 2*np.sum(np.abs(moment)**2/k**2)
            assert -1.e-11 < cost2-series < 2/(length-1)
        print(f"atom count={len(alpha)}  cost={4*sqrt(cost2):.8f}"
              f"  Fourier lower at {length}={4*sqrt(series):.8f}")


def almost_repeated():
    # Alternating two labels hides unit lag-two coherence. Periods
    # exceeding the taper width, however, can be read perfectly.
    m = 73
    i = np.arange(m)
    k = np.abs(i[:, None]-i[None, :])
    t = np.maximum(1-k/9, 0.)
    for period in (2, 10):
        g = (k % period == 0).astype(float)
        loss = decisions(g*t)
        if period == 2:
            assert np.min(loss) > .05
        else:
            assert_close(loss, 0.)
    # A single bad pair can be diluted in mean error.
    g = np.eye(m)
    g[0, 1] = g[1, 0] = 1.
    loss = decisions(g*t)
    assert loss.mean() < .01 < .2 < loss.max()
    print("Repeated records and the distinction between mean and maximum error passed")


if __name__ == "__main__":
    arbitrary()
    windows()
    stationary()
    almost_repeated()
