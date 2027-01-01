"""Conditional occupation and the two rate exponents, using synthetic inputs."""
from __future__ import annotations

import mpmath as mp
import numpy as np

from defect import chi


def replace():
    rng = np.random.default_rng(9323522)
    for _ in range(160):
        # Conditional quantum amplitudes on 17 abstract occupation levels.
        # The contrast is the cost per link. Any nonnegative link weights work.
        z = rng.dirichlet(np.ones(17), size=12)
        k = np.r_[0., 10.**rng.uniform(-4., 10., 16)]
        a, y = rng.random(), 10.**rng.uniform(0., 7.)
        f = np.sqrt(z @ np.minimum(1., k/y))
        u = np.sqrt(z)*np.exp(2j*np.pi*rng.random(z.shape))
        old = (np.abs(u[:, None, :]-u[None, :, :])**2) @ (1+k)**a
        budget = (f[:, None]-f[None, :])**2*(1+y)**a
        assert np.all(budget <= old+1.e-10)
        C = 10.**rng.uniform(0., 3.)
        # A different collection of levels tests the same bound on the mean.
        alt = rng.dirichlet(np.ones(21))
        eig = 10.**rng.uniform(-2., 7., len(alt))
        eig *= C*y/(alt @ eig)
        new = np.sqrt(alt)[None, :]*f[:, None]/np.sqrt(2*C)
        flag = np.sqrt(1.-f**2/(2*C))
        cost = ((new[:, None, :]-new[None, :, :])**2) @ (1+eig)**a
        cost += (flag[:, None]-flag[None, :])**2
        assert np.all(cost <= budget+1.e-10)
        assert np.all(new**2 @ eig <= z @ k+1.e-10)
        np.testing.assert_allclose(np.sum(new**2, axis=1)+flag**2, 1.)
    print("PASS 160 weighted replacements including arbitrary phases and a new spectrum")


def extremes():
    # Raw momentum, p=3, q=1. Compute the actual Gaussian fidelity at all
    # resolved frequencies. Only the co-moving conditional state is changed.
    for m in (256, 4096, 65536):
        j = np.arange(1, m+1, dtype=float)
        Y = m*(m+1)/2
        h = Y**(-1/3)
        rare = 1/(h*Y)
        pi = np.array([rare, (1-rare)/2, (1-rare)/2])
        assert np.argmin(pi) == 0
        level = 4*np.ceil(Y*m/8)/m
        fraction = h*Y/level
        assert fraction <= 2*h and fraction < 1
        np.testing.assert_allclose(rare*fraction*level, 1.)
        np.testing.assert_allclose(fraction*min(1., level/Y), h)
        v0, c = 1.6, 1.
        delta = c*h**(1/6)
        n = int(m*h**(1/3))
        dx = chi(j/v0)-chi(j/(v0+delta))
        occupation = np.dot(j[:n]**3, dx[:n]**2)
        # The squared overlap of two unit-precision radial pure doublets
        # with cross difference dx is 1/(1+dx²/4).
        loss = m*np.sum(np.log1p(dx[n:]**2/4))
        tv = np.sqrt(-np.expm1(-loss))
        assert occupation*rare < .3 and tv < .26
        bound = (1-tv)*delta**2/4
        assert bound >= .18*h**(1/3)
        print(f"PASS m={m:5d}, Y={Y:.0f}, test={h:.7g}, hidden band={n}, "
              f"mean={rare*occupation:.5f}, TV<={tv:.5f}, first MSE>={bound:.6g}")


if __name__ == "__main__":
    mp.mp.dps = 115
    replace()
    extremes()
