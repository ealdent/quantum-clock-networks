"""Synthetic checks for the sharp risk with a prescribed clock density.

Use noncommuting complex measurement effects, solve the endpoint
experiment by scalar search, and optimize the competing conditional
laws on a finite grid. No field data or fitted constants are needed.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from frontier import constrained_max


def matrix_power(matrix, a):
    vals, vecs = np.linalg.eigh(matrix)
    assert vals.min() > 0
    return (vecs*vals**a)@vecs.conj().T


def measure():
    rng = np.random.default_rng(673345)
    worst = 0.
    for size in [2, 3, 11]:
        for scale in [1., 10., 1.e4]:
            # A generic isometry onto bins of rank two.
            x = rng.normal(size=(4*size, size))+1j*rng.normal(size=(4*size, size))
            t, _ = np.linalg.qr(x)
            z = np.linspace(0., 1., 2*size).repeat(2)
            w = 1+scale*z**2
            image = t.conj().T@(w[:, None]*t)
            q = rng.normal(size=size)+1j*rng.normal(size=size)
            bound = image+np.outer(q, q.conj())
            assert np.linalg.norm(image@bound-bound@image) > .01
            for a in [0., .002, .11, .5, .999, 1.]:
                measured = t.conj().T@((w**a)[:, None]*t)
                gap = matrix_power(bound, a)-measured
                slack = np.linalg.eigvalsh(gap).min()/np.linalg.norm(bound)**a
                assert slack >= -3.e-14
                worst = min(worst, slack)
                psi = rng.normal(size=size)+1j*rng.normal(size=size)
                psi /= np.linalg.norm(psi)
                v = rng.normal(size=size)+1j*rng.normal(size=size)
                v -= psi*np.vdot(psi, v)
                amp, vel = (t@psi).reshape(-1, 2), (t@v).reshape(-1, 2)
                f = np.linalg.norm(amp, axis=1)
                fdot = (amp.conj()*vel).sum(axis=1).real/f
                speed = (w[::2]**a)@(fdot**2)
                assert speed <= np.vdot(v, matrix_power(bound, a)@v).real+1.e-11
                np.testing.assert_allclose(f@fdot, 0, atol=1.e-13)
    print(f"Noncommuting effects, minimum relative slack {worst:.2g}")


def free_end():
    with mp.workdps(55):
        for t in map(mp.mpf, ["0.00001", "0.4", "2", "7", "35"]):
            def mass(k):
                return (mp.sinh(k)*mp.cosh(k)+k)/(2*k)

            k = mp.findroot(lambda k: k**2*(1-1/mass(k))-t*t,
                            (t, 2*t+2), solver="bisect", tol=mp.mpf("1e-46"), maxsteps=200)
            f = lambda x: mp.cosh(k*x)/mp.sqrt(mass(k))
            df = lambda x: k*mp.sinh(k*x)/mp.sqrt(mass(k))
            height = f(1)**2
            assert abs(mp.quad(lambda x: f(x)**2, [0, 1])-1) < mp.mpf("1e-44")
            assert abs(mp.quad(lambda x: df(x)**2, [0, 1])-t*t) < mp.mpf("1e-39")
            assert abs(height-(t*t+k*k)/(k*mp.tanh(k))) < mp.mpf("1e-39")
            assert 2*t <= height <= 1+2*t
    print("Free endpoint height and both profile costs agree")


def probability_action():
    with mp.workdps(40):
        for c in map(mp.mpf, ["0", ".25", ".5", "1"]):
            b = mp.mpf(".5")
            derivative = lambda v: mp.sqrt(1+c*v/(1-v))/2
            boundary = mp.quad(derivative, [0, b])
            if c == 0 or c == 1:
                expected = b/2 if c == 0 else 1-mp.sqrt(1-b)
                assert abs(boundary-expected) < mp.mpf("1e-35")
            # Parameterize the descending profile by v=b*exp(-s).
            # The elapsed interval and k are chosen by quadrature.
            prob = lambda s: b*mp.exp(-s)
            end = mp.mpf(15)
            k = mp.quad(lambda s: derivative(prob(s)), [0, end])
            du = lambda s: derivative(prob(s))/k
            ptime = mp.quad(lambda s: prob(s)*du(s), [0, end])
            rare = mp.quad(lambda s: prob(s)/(4*du(s)), [0, end])
            ordinary = mp.quad(lambda s: prob(s)**2/(4*(1-prob(s))*du(s)), [0, end])
            assert abs(rare+c*ordinary-k*k*ptime) < mp.mpf("1e-35")
            assert abs(k*ptime-mp.quad(derivative, [prob(end), b])) < mp.mpf("1e-35")
            print(f"c={float(c):.2f}, saturation at {float(boundary):.9f}")


def endpoint_game():
    worst = 0.
    for a in [.05, .2, .5, .95, 1.]:
        gamma = 1+a
        for z in [.001, .03, .15, .29, .45, .499]:
            b = z**a/(z**a+(1-z)**a)
            r = (1-b)*z**gamma+b*(1-z)**gamma
            # Independently maximize the allowed probability of a swap
            # over *all* common symmetric pairs on a dense grid.
            y = np.arange(50000)/100000.
            rates = (r-y**gamma)/((1-y)**gamma-y**gamma)
            np.testing.assert_allclose(rates.max(), b, rtol=1.e-12, atol=1.e-14)
            slope = (1-2*b)/((1-z)**gamma-z**gamma)
            offset = b*b-slope*z**gamma
            grid = np.unique(np.r_[np.linspace(0., 1., 101), z, 1-z])
            spans = np.abs(grid[:, None]-grid[None, :])**gamma
            h = np.sqrt(max(0., offset)+slope*spans)
            answer = (grid[:, None]-h).max(axis=0).clip(0., 1.)
            assert (answer[None, :] <= grid[:, None]+h+2.e-14).all()
            # Optimize separately over the noise law at each possible
            # target. Enumerate all extreme feasible two-bin laws.
            loss = (grid[:, None]-answer[None, :])**2
            risk = max(constrained_max(cost, row, r) for cost, row in zip(spans, loss))
            worst = max(worst, abs(risk-b*(1-b)))
    assert worst < 2.e-13
    print(f"Moment game, largest absolute risk gap {worst:.2g}")


if __name__ == "__main__":
    measure()
    free_end()
    probability_action()
    endpoint_game()
