"""Synthetic checks for the conditional reliability draft.

Compare the scalar resolvent dual to a direct two-dimensional optimization.
Test the clock examples and integrate the unitary on a real radial coordinate.
"""
import math

import mpmath as mp
import numpy as np


def power(spectrum, mass, a):
    """Minimize the resolvent expression, including both endpoints."""
    def dual(t):
        return (a + t) * np.sum(mass / (spectrum + t))

    def increasing(t):
        return np.sum((mass / (spectrum + t)) * ((spectrum - a) / (spectrum + t))) >= 0

    if a >= spectrum @ mass:
        return 1.
    if increasing(0.):
        return dual(0.)
    # The weighted average of the eigenvalues with weights mass/(lambda+t)^2
    # increases with t. Locate the switch on a log scale.
    lo, hi = math.log(spectrum.min()) - 40, 40.
    for _ in range(90):
        mid = (lo + hi) / 2
        if increasing(math.exp(mid)):
            hi = mid
        else:
            lo = mid
    return dual(math.exp(hi))


def check_power():
    # Independent maximization on rays of the disk intersected with the
    # cost ellipse. Optimal amplitude phases align with those of the state.
    angle = np.linspace(0., math.pi / 2, 100001)
    rays = np.stack([np.cos(angle), np.sin(angle)])
    largest_gap = 0.
    for p in [.07, .29, .5]:
        spectrum = np.array([p, 1-p])
        costs = spectrum @ (rays*rays)
        for m in [0., .15, .5, .83, 1.]:
            mass = np.array([m, 1-m])
            projection = (np.sqrt(mass) @ rays)**2
            for a in [.0002, .07, .12, .31, .44, .72, 1.]:
                best = np.max(projection * np.minimum(1., a/costs))
                exact = power(spectrum, mass, a)
                assert best - 2e-12 <= exact <= best + 2e-5
                largest_gap = max(largest_gap, exact-best)
                score = np.sum(mass * (a / (spectrum+a)))
                assert score-2e-12 <= exact <= 2*score+2e-12
    print(f"105 two-level tests, largest angular grid gap {largest_gap:.3g}")


def check_clocks():
    counts = np.array([128, 64, 32, 16, 8, 4, 2, 1, 1])
    p = counts / counts.sum()
    x = np.arange(counts.sum()) / counts.sum()
    loc = np.repeat(np.eye(len(p)), counts, axis=0)
    spread = np.sqrt(p) * np.exp(2j*np.pi * x[:, None] * np.arange(len(p)))
    for vectors in (loc, spread):
        np.testing.assert_allclose(vectors.T @ vectors.conj() / len(x),
                                   np.diag(p), atol=1e-14)
    tail = lambda vectors: np.sum(abs(vectors[:, 2:])**2, axis=1)
    np.testing.assert_allclose(tail(loc), x >= .75)
    np.testing.assert_allclose(tail(spread), .25)
    assert power(p, loc[-1], 1/256) == 1.
    assert power(p, p, 1/256) < .04
    # Keep the omitted geometric tail much smaller than any tested size.
    for r in (.4, .65):
        p = (1-r) * r**np.arange(600)
        ratios = []
        for k in [10, 40, 100, 160]:
            a = math.exp(-k)
            ratios.append(power(p, p, a) * abs(math.log(r)) / (a*k))
        assert all(u > v > 1 for u, v in zip(ratios, ratios[1:]))
        assert ratios[-1] < 1.06
        print(f"spread r={r}, ratio to leading term", np.round(ratios, 4))


def check_field():
    with mp.workdps(35):
        v = mp.mpf("1.7")
        ell = mp.mpf(".06")
        scale = mp.cosh(ell) / mp.tanh(ell)
        for j in [4, 16, 64]:
            x = j/v
            # Differentiate the raw wave through H_0' = -H_1.
            h = mp.hankel2(0, x)
            chi = mp.pi*x/2 * mp.re(mp.conj(h)*mp.hankel2(1, x))
            for rho in [mp.mpf(".25"), mp.mpf("3.7")]:
                # t is the squared radial coordinate in the measured axes.
                def wave(t):
                    return mp.sqrt(rho/mp.pi)*mp.exp(-rho*(1+1j*chi)*t/2)

                def integral(z):
                    return mp.pi * mp.exp(z) * mp.quad(
                        lambda t: mp.conj(wave(t))*wave(mp.exp(2*z)*t), [0, mp.inf])

                mean = -scale * mp.im(integral(ell))
                variance = scale**2 * (1-mp.re(integral(2*ell)))/2 - mean**2
                assert abs(mean-chi/(1+chi**2*mp.tanh(ell)**2)) < mp.mpf("1e-28")
                assert abs(mean-v/(2*j)) < 1/j**3
                assert abs(variance-1) < 5*(ell**2 + 1/j**2)
            print(f"j={j}, scaled bit mean {float(2*j*mean):.7f}, variance {float(variance):.7f}")


if __name__ == "__main__":
    check_power()
    check_clocks()
    check_field()
