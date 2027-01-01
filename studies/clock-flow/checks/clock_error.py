"""Measure narrow pulse errors on the calibrated axis without grid loss."""
import numpy as np

from calibration import close, spectral, circle, phase

A = (1+np.sqrt(5))/2


def train(n):
    t = 1/(40*n**2)
    slope = 1-1/n
    # One period, all breakpoints, both coordinates.
    j = np.arange(-n+1, n)
    a = (n-np.abs(j))*t
    m = j*A
    x = (m[:, None]+a[:, None]*np.array([-1., -.5, 0., .5, 1.])) % 1
    y = x+slope*a[:, None]*np.array([0., -.5, 0., .5, 0.])
    order = np.argsort(x.ravel())
    u = np.r_[x.ravel()[order], 1.]
    v = np.r_[y.ravel()[order], 1.]
    assert u[0] == v[0] == 0.
    assert np.all(np.diff(v) > 0.)
    assert np.all(np.diff(u) > 0.)
    assert np.min(np.diff(v)/np.diff(u)) > .99/n

    def lift(b, s=u, z=v):
        return np.floor(b)+np.interp(np.mod(b, 1.), s, z)

    def displaced(b):
        return lift(lift(b, v, u)+A)

    close(lift(-u), -v)
    close(lift(u+1), v+1)
    close(lift(A), A)
    close(lift(v, v, u), u)
    close(lift(np.array([0, 1])), [0, 1])
    d = np.max(v-u)
    close(d, slope*n*t/2)
    # All breakpoints of f(f^{-1}(y)+A) in one period, including
    # the preimages of the second change of slope.
    z = np.unique(np.r_[v, lift((u-A) % 1)])
    delta = displaced(z)-A-z
    assert np.max(abs(delta)) <= t+1.e-12
    du, dv = delta[:-1], delta[1:]
    zr = (z[:-1]+z[1:])/2
    close(displaced(zr)-A-zr, (du+dv)/2)
    integral = np.dot(np.diff(z), (du*du+du*dv+dv*dv)/3)
    exact = 4*slope**2*t**3*(1/12+(n-1)*(slope/3+1/4))
    assert abs(integral/exact-1) < 1.e-6
    assert 0 < 6*integral <= 240*n*t**3
    return d, integral, displaced


def projected(f, n):
    _, y = circle(n)
    actual = phase(f(y))
    residual = actual-phase(y+A)
    h = spectral(residual)
    error = np.linalg.norm(h[n//2:])
    total = np.linalg.norm(h)
    assert .3*total < error < .9*total
    return error


def main():
    data = []
    for n in (2, 4, 8, 16, 32, 64, 96, 128, 256, 512, 1024):
        d, j, p = train(n)
        data.append((n, d, j))
        if n in (4, 8, 16, 32):
            lo, hi = (projected(p, m) for m in (2**18, 2**20))
            assert abs(lo/hi-1) < .025
            assert .09 < d/hi**.4 < .14
    n, d, j = np.array(data).T
    assert np.allclose(d*n, (1-1/n)/80)
    assert np.ptp((n**5*j)[-4:]) < .05*np.mean((n**5*j)[-4:])
    fit = np.polyfit(.5*np.log(j[-6:]), np.log(d[-6:]), 1)[0]
    assert abs(fit-.4) < .005
    print("11 continuous warps up to N = 1024, exact segment energies, four independent Fourier projections")


if __name__ == "__main__":
    main()
