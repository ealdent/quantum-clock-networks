"""Independent checks of the balanced dilation experiment, on synthetic data."""
from __future__ import annotations

import numpy as np


def heating(rng):
    for _ in range(500):
        j = rng.integers(1, 400)
        v, mu = rng.uniform(0.1, 3), rng.uniform(0, 0.5)
        r2, beta = 1+(v/(2*j))**2, mu*v/j
        p, cross = np.exp(rng.uniform(-3, 3)), rng.normal()
        cov = np.array([[p, cross], [cross, (cross**2+rng.uniform(1, 6))/p]])
        s, gain = rng.uniform(-1.5, 1.5), 10.**rng.uniform(-9, 9)
        frame = np.array([[gain, 0.], [-beta/gain, 1/gain]])

        def energy(z):
            # Transform the canonical covariance into the meter frame, apply
            # a dilation, then evaluate the Hamiltonian in the original frame.
            diag = np.diag([np.exp(-z), np.exp(z)])
            inv_frame = np.array([[1/gain, 0.], [beta/gain, gain]])
            a = inv_frame @ diag @ frame
            result = a @ cov @ a.T
            return j*(result[1, 1]+r2*result[0, 0])/2

        observed = (energy(s)+energy(-s))/2-energy(0.)
        load = cov[1, 1]-2*beta*cross+(r2+2*beta**2)*p
        assert load >= 2-1e-12
        assert np.isclose(observed, j*np.sinh(s)**2*load, rtol=1e-9, atol=1e-9)
    print("PASS 500 balanced covariance transformations, including mixed inputs")


def blocks(rng):
    trials = 0
    for R in (1, 2, 7, 57, 1000):
        for D in (0.0001, 1., 10000.):
            for _ in range(30):
                j = rng.integers(1, 150, size=157)
                a = rng.normal(size=j.size)*10.**rng.uniform(-3, 2, size=j.size)
                b = np.sqrt(j)*abs(a)
                order = np.argsort(-b)
                groups = [order[k:k+R] for k in range(0, j.size, R)]
                norms = np.array([np.linalg.norm(b[g]) for g in groups])
                assert norms.sum() <= np.linalg.norm(b)+b.sum()/np.sqrt(R)+1e-10
                allowances = D*norms/norms.sum()
                # Upper bound the load by 12 and use exp(1)^2 for the weak kicks.
                scale = 12*np.exp(2.)
                energy, noise = 0., 0.
                for g, d in zip(groups, allowances, strict=True):
                    lam = 1/np.sqrt(scale*np.sum((1+j[g]/d)*a[g]**2))
                    energy += 12*np.sum(j[g]*np.sinh(lam*a[g])**2)
                    noise += 1/lam**2
                assert energy <= D
                assert np.isclose(noise/scale, a@a+norms.sum()**2/D)
                trials += 1
    print(f"PASS {trials} sorted schedules at five coherence lengths and three energy caps")


def effective_counts(rng):
    for _ in range(1000):
        m, B = int(rng.integers(1, 201)), int(rng.integers(1, 9))
        R = int(rng.integers(1, 2*m*B+1))
        D = 10.**rng.uniform(-6, 6)
        j = np.arange(1., 81.)
        visits = m*rng.random(j.size)
        visits *= min(1., 2*m*B/visits.sum())
        heat = D*rng.dirichlet(np.ones(j.size))
        u = np.minimum(visits, R*heat/j)
        z = np.minimum(u, m*D/j)
        high = z < u
        assert np.all(D*visits[high]/j[high] <= z[high])
        h = 1+j/D
        n = h*z/2
        assert max(n) <= m*(1+1e-12)
        assert n.sum() <= 2*m*B*(1+1e-12)
        assert (j/h)@n <= R*D*(1+1e-12)
        gap = rng.normal(size=j.size)
        assert np.isclose(z@(gap**2), 2*n@(gap**2/h))
    print("PASS 1000 effective count conversions with simultaneous resource caps")


if __name__ == "__main__":
    rng = np.random.default_rng(33287)
    heating(rng)
    blocks(rng)
    effective_counts(rng)
