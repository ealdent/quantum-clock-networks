"""Finite conditional clock checks. Graphs are constructed from links,
then independently tested against their proposed resolvents. Synthetic data.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from defect import chi


def laplacian(w):
    # Each undirected edge is charged once.
    return np.diag(w.sum(axis=1)) - w


def capacity(mass, lap, rho):
    a = np.diag(mass)+rho*lap
    g = np.linalg.solve(a, np.eye(len(mass)))
    return 1./np.diag(g)


def quadratic(w, z):
    return np.sum(w[:, :, None]*np.abs(z[:, None, :]-z[None, :, :])**2,
                  axis=(0, 1))/2


def check_normalization():
    rng = np.random.default_rng(83177)
    for rep in range(120):
        n = rng.integers(2, 19)
        target = rng.integers(0, n)
        p = (.1+rng.random(n))
        p /= p.sum()
        w = np.triu(rng.random((n, n))*(rng.random((n, n)) < .28), k=1)
        if rep % 6 == 0:  # include isolated marks and disconnected clocks
            w[target, :] = w[:, target] = 0.
        w += w.T.copy()
        lap = laplacian(w)
        energy, speed = 10.**rng.uniform(-.5, 1., 2)
        a = rng.random()
        k = 10.**rng.uniform(-2., 4., 15)
        A, B = k/energy, (1+k)**a/speed**2
        price, profiles = [], []
        for c, d in zip(A, B, strict=True):
            mat = c*np.diag(p)+d*lap
            profile = np.ones(n)
            keep = np.arange(n) != target
            profile[keep] = np.linalg.solve(mat[keep][:, keep], -mat[keep, target])
            assert profile.min() >= -1.e-10 and profile.max() <= 1+1.e-10
            eta = profile @ mat @ profile
            np.testing.assert_allclose(eta, c*capacity(p, lap, d/c)[target],
                                       rtol=5.e-10)
            assert p[target]*c-1.e-10 <= eta <= c+1.e-10
            price.append(eta)
            profiles.append(profile)
        target_prob = rng.dirichlet(np.ones(len(A)))
        target_prob *= min(1., 1/(target_prob @ price))
        # The unused target probability and the normalization flag both occupy vacuum.
        z = np.array(profiles).T*np.sqrt(target_prob[None, :]/2)
        filler = np.sqrt(1.-np.sum(z**2, axis=1, keepdims=True))
        np.testing.assert_allclose(np.sum(z**2, axis=1)+filler[:, 0]**2, 1.)
        np.testing.assert_allclose(z[target]**2, target_prob/2)
        mean = p @ ((z**2) @ A)
        wcost = quadratic(w, z) @ B + quadratic(w, filler)[0]/speed**2
        assert 2*mean <= target_prob @ price + 1.e-9
        assert wcost <= target_prob @ price + 1.e-9
        # Arbitrary phases and probabilities. Check point evaluation directly.
        amp = np.sqrt(rng.dirichlet(np.ones(len(A)), size=n))
        vec = amp*np.exp(1j*rng.uniform(-np.pi, np.pi, size=amp.shape))
        pop_cost = quadratic(w, amp) @ B
        assert pop_cost <= quadratic(w, vec) @ B + 1.e-10
        assert (amp[target]**2 @ price) <= p @ ((amp**2) @ A) + pop_cost + 1.e-9
    print("PASS 120 nonuniform clocks including disconnected and isolated marks")


def check_paths():
    for n in (2, 3, 11, 64, 129):
        mass = np.full(n, 1/n)
        lap = laplacian((n-1)*(np.eye(n, k=1)+np.eye(n, k=-1)))
        for rho in np.geomspace(1.e-6, 1.e4, 21):
            c = capacity(mass, lap, rho)
            z = np.sqrt(rho*n*(n-1))
            q = z/(1+z)
            trial = q**np.arange(n)
            upper = trial @ np.diag(mass) @ trial + rho*trial @ lap @ trial
            assert c.min() >= max(1/n, min(1., np.sqrt(rho))/3.)-1.e-8
            assert c[0] <= upper + 2.e-8 and upper <= 1/n+np.sqrt(rho)+1.e-8
            assert c[0] <= 1.-1./(4*(1+rho))+1.e-8
            np.testing.assert_allclose(c[0], c.min(), atol=3.e-8)
    print("PASS mesh bounds on 105 uniform paths")


def partition(n, cut):
    group = np.arange(n) < cut
    sizes = np.where(group, cut, n-cut)
    w = (1./n**2 + (n-1.)/n*(group[:, None] == group[None, :])/sizes[:, None])
    np.fill_diagonal(w, 0.)
    return w, sizes


def check_spectrum():
    for n in (4, 10, 32, 76):
        mass = np.full(n, 1/n)
        for cut in (1, n//2, max(1, n//3)):
            w, sizes = partition(n, cut)
            lap = laplacian(w)
            np.testing.assert_allclose(w, w.T)
            # The propagation operator uses the normalized clock amplitudes.
            spec = np.linalg.eigvalsh(n*lap)
            np.testing.assert_allclose(spec, np.r_[0., 1., np.full(n-2, n)], atol=1.e-11)
            for rho in np.geomspace(.00001, 1000., 13):
                diag = 1.+(n/sizes-1)/(1+rho)+(n-n/sizes)/(1+n*rho)
                actual = capacity(mass, lap, rho)
                np.testing.assert_allclose(actual, 1./diag, rtol=1.e-9)
                assert actual.min() >= (1.+rho)/(n+rho)-1.e-9
                if cut == 1:
                    np.testing.assert_allclose(actual[0], (1+rho)/(n+rho), rtol=1.e-9)
                if cut == n//2:
                    assert actual.min() >= 1/(1+2/rho)-1.e-9
    print("PASS identical propagation spectra and distinct point costs")


def gowdy():
    # Uniform grid of inverse areas 1 through 3, including endpoints.
    # At the first mark replace the reference by the observed product
    # of the last mark, with reciprocal gains set to unit observed precision.
    with mp.workdps(110):
        j = np.arange(1, 2**16+1, dtype=float)
        k = ((chi(j)-chi(j/3.))**2) @ j
    S = np.sum(1/j)
    n = 2*int(np.ceil(S**2))
    w, _ = partition(n, 1)
    q = 1./n
    np.testing.assert_allclose(w[0].sum(), q*(1.-q))
    # Each vector difference has squared norm <=4, regardless of m.
    energy, delta2 = 1., 4./n
    assert k/n <= energy and 4*w[0].sum() < delta2
    rho = energy/(S*delta2)
    singleton = (1.+rho)/(n+rho)
    balanced = 1./(1+1./(1+rho)+(n-2)/(1+n*rho))
    print(f"PASS N={len(j)}, S={S:.6f}, clock marks={n}, endpoint excess={k:.6f}, "
          f"mean excess={k/n:.7f}, squared residual <= {4*w[0].sum():.7f}")
    print(f"     normalized point prices balanced {balanced:.7f}, isolated {singleton:.7f}")
    for power in (2, 3, 5):
        s = 10.**power
        count = 2.*s**2
        rho = count/(4.*s)
        singleton = (1.+rho)/(count+rho)
        balanced = 1./(1+1./(1+rho)+(count-2)/(1+count*rho))
        assert singleton*s < 1 and 1-balanced <= 4./s


if __name__ == "__main__":
    check_normalization()
    check_paths()
    check_spectrum()
    gowdy()
