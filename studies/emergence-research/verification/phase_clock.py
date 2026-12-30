"""Synthetic tests for the separate and same-trial log clocks.

No sampled evidence is needed to check the sign of the displacement.
Integrate the full conditional Gaussian readouts using two different
noise laws. A third calculation uses highly anisotropic oscillators.
"""
from math import exp, log, pi, sqrt
import numpy as np
from scipy.special import exp1, j0, y0, j1, y1, spence
from scipy.integrate import quad
from logclock import blur_kernel


def e1exp(z):
    # E1(exp z). Tiny arguments give -gamma-log(x) up to order x.
    return np.where(z < -36., -np.euler_gamma-z, exp1(np.exp(np.clip(z, -36, 10))))


def radial(m, R):
    # Clip a shifted log unit exponential. Edge is the ramp over the
    # final unit of dynamic range on either side.
    lo = e1exp(-R-m)
    hi = e1exp(R-m)
    value = -R + lo-hi
    edge = (1-lo+e1exp(1-R-m)) + (e1exp(R-1-m)-hi)
    assert np.min(edge) > -1e-11 and np.max(edge) < 1+1e-11
    return value, np.maximum(0., edge)


def joint(m, R):
    # Ratio of absolute independent standard normals. Integrate its
    # log tail via the inverse tangent integral Im Li_2(i exp(-z)).
    def loss(z):
        return 2/pi * spence(1-1j*np.exp(-np.abs(z))).imag
    return np.clip(m, -R, R)-loss(R-m)+loss(R+m)


def check_noise():
    for m in (-5., -.7, .5, 4., 9.):
        R = 4.
        c, edge = radial(m, R)
        for fn, want in [(lambda z: np.clip(z, -R, R), c),
                        (lambda z: np.clip(abs(z)+1-R, 0., 1.), edge)]:
            val = quad(lambda z: fn(z+m)*exp(z-exp(z)), -45, 6,
                       points=[-m+q for q in (-R, 1-R, R-1, R)], epsabs=1e-11)[0]
            assert abs(val-want) < 1e-9
        val = quad(lambda z: np.clip(z+m, -R, R)/(pi*np.cosh(z)), -45, 45,
                   points=[-m-R, -m+R])[0]
        assert abs(val-joint(m, R)) < 1e-9


def log_factors(logx):
    # No phase information is needed in the isotropic state. For x
    # above 1e5 the Nicholson bound permits replacing log rho by zero
    # with an absolute error below 4e-11.
    mask = logx < log(1.e5)
    x = np.exp(logx[mask])
    out = []
    for f, g in ((j1, y1), (j0, y0)):
        v = np.zeros_like(logx)
        v[mask] = np.log((pi/2)*x*(f(x)**2+g(x)**2))
        out.append(v)
    return out


def packet_laws(lam):
    # Each row is an offset density times the integration step. The
    # high component occurs only at positive shifts in the first case.
    r, step, delta = .5, .8, 1e-5
    high = r+(1/r-r)/delta
    weights = np.zeros((2, 2, len(lam)))
    for n in range(-80, 81):
        p = (1-r)/(1+r)*r**abs(n)
        for state, mixing in enumerate((delta*(n > 0), delta*r/(1+r))):
            v = p*blur_kernel(lam-step*(n+state), pi)*(lam[1]-lam[0])
            weights[state, 0] += (1-mixing)*v
            weights[state, 1] += mixing*v
    mean = weights.sum(axis=1)@lam
    moment = weights.sum(axis=1)@(lam**2)
    expected = 16/7+2*r*step**2/(1-r)**2+np.array([0., step**2])
    assert max(abs(mean-[0., step])) < 2e-9
    assert max(abs(moment-expected)) < 2e-7
    assert max(abs(weights.sum(axis=(1, 2))-1)) < 2e-10
    return weights, (r, high)


def forward(n, lam, weights, scales, nodes):
    v, w = np.polynomial.legendre.leggauss(nodes)
    U = n+2*log(n+1)
    logx = U+np.log(1.5+.5*v[:, None])+lam[None, :]
    dp, dq = log_factors(logx)
    # Order p minus order q. Log input to a power readout uses the
    # conditional variance, whereas a joint shot uses log amplitudes.
    means, alarms = [], []
    for s in scales:
        p, a = radial(log(2*s)+lam+dp, n)
        q, b = radial(log(2*s)-lam+dq, n)
        means.append(w@(p-q)/4)
        alarms.append(w@(a+b)/2)
    D = np.sum(weights*np.array(means), axis=(1, 2))
    edge = np.sum(weights*np.array(alarms), axis=(1, 2))
    J = weights.sum(axis=1)@(w@joint(lam+.5*(dp-dq), 2*n)/2)
    return np.array([D, edge, J])


def check_false_date():
    lam = np.linspace(-50, 50, 5001)
    weights, scales = packet_laws(lam)
    print("K | separate 0, .8 | edge sums | joint 0, .8")
    for n in (2, 4, 8, 16, 32, 64):
        v = forward(n, lam, weights, scales, 16)
        print(f"{n:2}  "+"  ".join(" ".join(f"{a:12.8g}" for a in row) for row in v))
        assert np.max(abs(v-forward(n, lam, weights, scales, 10))) < 2e-7
        if n == 4:
            fine = np.linspace(-55, 55, 11001)
            assert np.max(abs(v-forward(n, fine, *packet_laws(fine), 18))) < 1e-7
        if n == 64:
            assert np.max(abs(v[[0, 2]]-[0., .8])) < 1e-8
        B, T = 5.5, n/8
        a = lambda R: (1+(2+4*pi)*R)/(n+1)**2
        cert = a(n)+T*(v[1]+2*a(1))+max(2/n, 1/(4*T))*B
        assert np.all(abs(v[0]-[0., .8]) <= cert)


def stress():
    # Squared widths 400 and .0025 in dimensionless quadratures.
    # Orthogonal real members are independent in this squeezed state.
    # Integration keeps the true Bessel phase. No large-x replacement.
    print("X | conditional mean W-lambda | second moment")
    for X in (1., 10., 100., 1000.):
        def evaluate(n):
            x = X*(1+(np.arange(n)+.5)/n)
            def variance(j, y):
                p = pi*x/2
                return p*(400*(j*.8+y*.6)**2+.0025*(-j*.6+y*.8)**2)
            a, b = variance(j1(x), y1(x)), variance(j0(x), y0(x))
            m = .5*np.log(a/b)
            # log|Cauchy| has variance pi^2/4.
            return np.array([m.mean(), (m*m).mean()+pi*pi/4])
        r = evaluate(2**19)
        print(f"{X:6.1f}  {r[0]: .9g}  {r[1]: .9g}")
        assert np.max(abs(r-evaluate(2**18))) < 2e-5
        assert abs(r[0]) <= 239/X and r[1] <= 550


def finite_example():
    B, K, X0, delta, m = 5.5, 128, 1e5, .05, 25000000
    bias = 239/X0+5120*exp(-.4*(K-1))+3*B/K
    width = bias+sqrt((4*B+1100)/(m*delta))
    print("single-mean Chebyshev radius", width, "bias bound", bias, "U", K+log(X0))
    assert width < .2


if __name__ == "__main__":
    check_noise()
    check_false_date()
    stress()
    finite_example()
