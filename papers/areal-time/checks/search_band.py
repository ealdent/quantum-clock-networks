"""Stress the one-field estimator without an inverse area scale as input.

The only simulated state is a product reference. Separate deterministic
tests use the exact occupation prices of competing axis covariances.
The interpolations and Monte Carlo checks are diagnostics, not risk proofs.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from early import moments


class Curves:
    def __init__(self):
        self.grid = np.linspace(-26, 12, 951)
        with mp.workdps(29):
            z = [moments(mp.exp(float(t))) for t in self.grid]
            self.cross = np.array([float(c) for _, _, c, _ in z])
            self.slope = np.array([float(d) for _, _, _, d in z])
            self.sign = np.array([self.positive(c) for _, _, c, _ in z])
        assert np.all(np.diff(self.sign) < 0)

    @staticmethod
    def positive(c):
        # z < 0 gives an integral on (0,1) after y = exp(pi*z).
        r = mp.mpf("0.5")+mp.atan(c)/mp.pi
        mass = mp.digamma((1+r)/2)-mp.digamma(r/2)
        return float(1-mass*mp.cos(mp.atan(c))/(2*mp.pi))

    def value(self, x, column):
        assert np.min(x) >= self.grid[0] and np.max(x) <= self.grid[-1]
        return np.interp(x, self.grid, column)


def draw(rng, cross, n):
    # exp(pi Z) has beta-prime law with shapes r,1-r.
    # Generate log-gammas by shape boosting to avoid underflow.
    def logs(a):
        shape = (n, len(cross))
        return (np.log(rng.gamma(1+a, size=shape))
                +np.log1p(-rng.random(size=shape))/a)
    r = .5+np.arctan(cross)/np.pi
    return (logs(r)-logs(1-r))/np.pi


def test_distribution(c):
    rng = np.random.default_rng(2159)
    x = np.array([-19., -6., -2., -.5, 1., 7.])
    cross = c.value(x, c.cross)
    z = draw(rng, cross, 125000)
    assert np.max(np.abs(z.mean(axis=0)-cross)/np.hypot(1, cross)) < .012
    assert np.max(np.abs(z.var(axis=0)/(1+cross**2)-1)) < .035
    assert np.max(np.abs((z > 0).mean(axis=0)-c.value(x, c.sign))) < .006
    print("PASS exact dilation sampler against sign probabilities and two moments")


def estimate(c, z, lower, upper):
    """Estimate log v on [lower, upper], given log endpoints and readings."""
    m, n = z.shape
    logj = np.log(np.arange(1, n+1))
    threshold = c.value(0., c.sign)
    base = np.zeros(m)
    for k in range(int(np.log2(n))):
        b = 2**k
        modes = slice(b-1, 2*b-1)
        scores = (z[:, modes] > 0).mean(axis=1)
        positive = scores > threshold
        if b > 1 and not positive.any():
            continue
        grid = np.linspace(max(0., np.log(b/2)), np.log(min(8*b, n)), 240)
        # The same binary threshold that selected this band produces
        # bias if used alone for fitting. Use actual readings on a wider
        # band and the score weights at the tentative scale 2*b.
        main = slice(max(0, b//4-1), min(n, 8*b-1))
        x = logj[main]-np.log(2*b)
        weights = c.value(x, c.slope)/(1+c.value(x, c.cross)**2)
        weights /= weights.sum()
        p = c.value(logj[main][None, :]-grid[:, None], c.cross) @ weights
        scores = z[:, main] @ weights
        active = np.ones(m, dtype=bool) if b == 1 else positive
        base[active] = np.interp(scores[active], p, grid)
    result = np.clip(base, min(lower, np.log(n)), min(upper, np.log(n)))
    if upper > np.log(n):
        grid = np.linspace(max(lower, np.log(n)), upper, 480)
        band = slice(n//2, n)
        response = c.value(logj[band][None, :]-grid[:, None], c.cross).mean(axis=1)
        result += np.interp(z[:, band].mean(axis=1), response, grid)-np.log(n)
    return np.clip(result, lower, upper)


def test_blind(c):
    rng = np.random.default_rng(2185)
    n = 2048
    lower, upper = 0., np.log(n)+9
    logj = np.log(np.arange(1, n+1))
    risks = []
    for v in (64, 384, 1152, 2048, 4096, n*np.exp(5)):
        x = logj-np.log(v)
        cross = c.value(x, c.cross)
        errors = []
        for _ in range(8):
            data = draw(rng, cross, 128)
            errors.extend(estimate(c, data, lower, upper)-np.log(v))
        scale = min(v, n)/(1+max(0., np.log(v/n)))**2
        risks.append(float(scale*np.mean(np.square(errors))))
        assert abs(np.median(errors)) < .18
    assert max(risks) < 35 and min(risks) > .2
    print("PASS six unannounced scales, 1024 one-field trials each, normalized MSE",
          np.round(risks, 2))


def test_prices(c):
    def price(x, y):
        return (2*np.sinh((np.arcsinh(x)-np.arcsinh(y))/2))**2
    logj = np.log(np.arange(1, 8193))
    vals = []
    for b in (32, 64, 128, 256, 512, 1024):
        x = c.value(logj-np.log(b), c.cross)
        y = c.value(logj, c.cross)
        loss = price(x, y)
        assert (loss <= x*x).all()
        vals.append(loss.sum()/b)
    assert min(vals) > .25 and max(vals) < 2
    for p in (0, .25, 1, 3):
        for n in (64, 512, 8192):
            j = np.arange(1, n+1)
            for u, v in ((0, 4), (0, 14), (2, 11)):
                x = c.value(logj[:n]-np.log(n)-v, c.cross)
                y = c.value(logj[:n]-np.log(n)-u, c.cross)
                cost = j**p @ price(x, y)
                factor = cost/(n**(p+1)*(1+v)/(1+u))
                assert .015 < factor < 4.
    print("PASS imitating lower and higher inverse areas on all accessible harmonics")


if __name__ == "__main__":
    profiles = Curves()
    test_distribution(profiles)
    test_prices(profiles)
    test_blind(profiles)
