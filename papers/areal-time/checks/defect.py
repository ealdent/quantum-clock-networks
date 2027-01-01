"""Synthetic trace profiles, actual raw-momentum coefficients and four labels.

No copy independence is assumed in the upper bound. The lower examples
need only shared mixtures of two conditional product preparations.
"""
from __future__ import annotations

import numpy as np
import mpmath as mp

from vacua import fundamental


def check_profiles():
    # A single interval split into its two sides at the desired mark.
    rng = np.random.default_rng(7014)
    nodes, weights = np.polynomial.legendre.leggauss(256)
    for _ in range(160):
        k = np.r_[0., 10.**rng.uniform(-2, 3, 30)]
        E, D, alpha = 10.**rng.uniform(-1, 1), 10.**rng.uniform(-1, 1), rng.random()
        a, b = k/E, (1+k)**alpha/D**2
        mark = rng.choice([0., 1., rng.random()])
        G = np.minimum(a, np.sqrt(a*b))
        rate = np.sqrt(a/b)
        # Random target state. Add vacuum weight to ensure its budget.
        p = rng.dirichlet(np.ones(len(k)))
        p *= min(1., 1/(p @ G))
        p[0] += 1-p.sum()
        assert p @ G <= 1+1.e-12
        peak = np.sqrt(.5*p)
        np.testing.assert_allclose(peak**2, p/2)
        charge = speed = 0.
        for width in (mark, 1-mark):
            if not width:
                continue
            x = width*(nodes+1)/2
            g = np.exp(-x[:, None]*rate[None, :])*peak[None, :]
            dg = -g*rate
            u = np.sqrt(1-np.sum(g**2, axis=1))
            du = -np.sum(g*dg, axis=1)/u
            np.testing.assert_allclose(np.sum(g**2, axis=1)+u**2, 1)
            np.testing.assert_allclose(np.sum(g*dg, axis=1)+u*du, 0, atol=1.e-12)
            charge += width/2*(weights @ ((g**2) @ a))
            speed += width/2*(weights @ ((dg**2) @ b+du**2/D**2))
        assert 2*charge <= p @ G + 1.e-9
        assert speed <= 2*charge+1.e-9
    print("PASS 160 normalized localized continuations including endpoint and interior marks")


def chi(x):
    # x=j*t. Direct Bessel transfer at low x. At high x use the
    # moment expansion of Nicholson's integral for F and its derivative.
    x = np.asarray(x, dtype=float)
    c = [1.]
    for m in range(1, 12):
        c.append(-c[-1]*(2*m-1)**3/(8*m))
    result = np.polynomial.polynomial.polyval(
        1/x**2, np.asarray(c)*(2*np.arange(len(c))+1))/(2*x)
    for i in np.flatnonzero(x < 32):
        result[i] = bessel_chi(x[i])
    return result


def bessel_chi(x):
    M = fundamental(mp.mpf(x))
    A = M*M.T
    return float(A[0, 0]/(2*x)-A[0, 1])


def four():
    test = np.array([32., 73., 1300., 1.e5, 1.e6])
    np.testing.assert_allclose(chi(test), [bessel_chi(x) for x in test], rtol=2e-13, atol=0)
    # Clock coordinate t=1/3+2u/3. Two centers v=1.4 and v=2.6.
    j = np.arange(1, 2**16+1, dtype=float)
    S = np.sum(1/j)
    E, c, gamma, width = 1/128, .6, .02, .005
    r = gamma/S
    h = np.sqrt((4*E-gamma*c*c/2)/S)
    pmax = 0.
    defects = []
    for s in (-1, 1):
        v = 2+s*c+np.array([-h, h])
        refs = np.stack([chi(j/z) for z in v])
        ordinary = np.mean(refs, axis=0)
        # Observed precision one, ordinary pair midpoint, common rare cross zero.
        e0 = ((refs-ordinary)**2) @ j
        e1 = (refs**2) @ j
        assert e0.max() <= E-gamma*c*c/16
        assert e1.max() < 2*S
        for a in (0., .5, 1.):
            for z, B, H in zip(v, e0, e1, strict=True):
                mark = (3/z - 1)/2
                assert 0 < mark < 1
                # Excursion mass z(u)=r exp(-2 |u-u0|/width).
                # Integrate z and z²/(1-z) analytically on each side.
                total = rest = 0.
                for side in (mark, 1-mark):
                    end = r*np.exp(-2*side/width)
                    total += width/2 * (r-end)
                    rest += width/2 * (np.log1p(-end)-np.log1p(-r)-(r-end))
                energy = (1-total)*B + total*H
                pmax = max(pmax, energy)
                assert energy <= E
                # Jensen bounds for the two components of the weighted speed.
                speed = (total*(1+H)**a+rest*(1+B)**a)/width**2
                defects.append(speed*S**(1-a))
    # A freely chosen rule could observe which measured state it received.
    # Conditional on that extra information the Bayes-optimal decisions are
    # 1.4 and 2.6 on the pair-specific draws and 2.0 on the draw shared by all.
    loss = np.mean([(1-r)*(t*h)**2 + r*(s*c+t*h)**2
                    for t in (-1, 1) for s in (-1, 1)])
    np.testing.assert_allclose(loss*S, 4*E+gamma*c*c/2)
    assert loss*S > 4*E and max(defects) < 10.
    print(f"PASS four physical labels at N={len(j)}, largest averaged cost {pmax:.7f} "
          f"< {E:.7f}, max normalized squared speed {max(defects):.5f}")
    print(f"     lower RMS / exact-history asymptotic benchmark {np.sqrt(loss*S/(4*E)):.6f}")


def cutoff():
    rng = np.random.default_rng(571)
    ratios = []
    for _ in range(2000):
        # Finite spectral data with arbitrary superpositions. Choose the
        # loss effect with nonzero couplings between spectral sectors.
        k = np.r_[0., 10.**rng.uniform(-3., 9., 14)]
        S = 10.**rng.uniform(0., 7.)
        E, D, a = 10.**rng.uniform(-3., 2.), 10.**rng.uniform(-5., 2.), rng.random()
        z = rng.normal(size=(len(k), len(k)))
        z = z/np.linalg.norm(z, ord=2)*np.sqrt(np.minimum(1., (1+k)/S))
        psi = rng.normal(size=len(k))
        psi /= np.linalg.norm(psi)
        weight = np.minimum(k/E, np.sqrt(k*(1+k)**a/E)/D)
        psi *= np.sqrt(min(1., 3/(psi**2 @ weight)))
        psi[0] = np.sqrt(1.-np.sum(psi[1:]**2))
        bound = 2*(1/S + 3*max(E/S, D*np.sqrt(E)/S**((1+a)/2)))
        ratios.append(np.linalg.norm(z @ psi)**2 / bound)
    assert max(ratios) <= 1.
    print("PASS 2000 noncommuting spectral cutoff bounds")


if __name__ == "__main__":
    check_profiles()
    with mp.workdps(110):
        four()
    cutoff()
