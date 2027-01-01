"""Simultaneous-limit checks with physical Gaussian alternatives.

No large register is simulated. The four products are specified by
one real log precision or negative cross moment per harmonic. An
explicit small high-band fidelity budget bounds every adaptive reader.
"""
from __future__ import annotations

import numpy as np

from diameter import radii


def quartet(N, mode, p, E, cut, eps):
    j = np.arange(1, N+1, dtype=float)
    w = j**p
    theta = 2.0
    v, mu = 1.6, .31
    a = (w@(j**-2))/w.sum() if mode == "gain" else 0.0
    b = (w@(j**-4))/(w@(j**-2))
    s0 = mu*v*v/4
    if mode in ("calibrated", "gain"):
        d = (j**-2-a)/8
    elif mode == "raw":
        d = .5/j
    elif mode == "shift":
        d = s0*(b/j-j**-3)
    else:
        raise ValueError(mode)
    norm = w@(d*d)
    D = np.sqrt(E/norm)
    high = j > cut
    frac = w@(d*d*high)/norm
    assert .8 <= frac <= 1
    profile = d*high/frac
    np.testing.assert_allclose(w@((profile-d)*d)/norm, 0, atol=3e-14)
    tau = np.sqrt(1-eps*eps/2)
    ratios = []
    for s in (-1, 1):
        shift = s*eps*D*profile
        for t in (-1, 1):
            h = D*(eps*s+tau*t)
            if mode in ("calibrated", "gain"):
                assert 0 < theta+h < 4
                delta = .5*np.log1p(h/(4*j*j+theta))-a*h/8
                loss = (2*np.sinh((shift-delta)/2))**2
            else:
                m0 = v*(mu if mode == "shift" else .5)
                dm = s0*b*h if mode == "shift" else .5*h
                if mode == "shift":
                    assert .1 < (m0+dm)/(v+h) < .48
                base = np.hypot(j, v/2)
                nxt = np.hypot(j, (v+h)/2)
                # Evaluate the small physical shear change without subtraction.
                delta = dm/nxt-m0*h*(2*v+h)/(4*(base+nxt)*nxt*base)
                loss = (shift-delta)**2
            ratios.append(w@loss/E)
    expected = tau**2+eps**2*(1/frac-1)
    assert max(ratios) < 1
    return D, eps*D*profile, max(abs(np.array(ratios)-expected)), max(ratios)


def local_models():
    for mode, p in (("calibrated", 4), ("gain", 4), ("raw", 2), ("shift", 6)):
        errors = []
        for N in (4096, 8192, 16384):
            _, _, err, _ = quartet(N, mode, p, 1e-5, N//64, .3)
            errors.append(err)
        assert errors[-1] < .75*errors[0] and errors[-1] < .006
        print(f"{mode:11s} largest cost discrepancy at 16384: {errors[-1]:.3g}")


def fixed_fraction():
    E, eps = .125, .28
    for N in (2048, 4096, 8192):
        m = max(1, N**5//10**10)
        D, change, _, maxcost = quartet(N, "gain", 4, E, N//16, eps)
        # The squared overlap of two radial Gaussians whose log precisions
        # differ by 2x is sech(x)^2. With B=1 only two frequencies can
        # receive all m visits. Include both candidate visit laws.
        gap = np.tanh(change)**2
        tv = np.sqrt(2*m*sum(np.sort(gap)[-2:]))
        assert tv < .25
        rms = D*np.sqrt(1-eps**2/2+(1-tv)*eps**2)
        exact = radii(N, 4, E, 4)[1]
        assert rms > exact
        print(f"N={N} m={m} cost/E <= {maxcost:.6f} TV <= {tv:.6f}"
              f" four-label lower bound / exact infinite-copy radius = {rms/exact:.6f}")


def schedules():
    rng = np.random.default_rng(867)
    for _ in range(500):
        N = int(rng.integers(8, 512))
        m = int(rng.integers(2, 1200))
        B = int(rng.integers(1, N+1))
        R = int(rng.integers(1, 2*m*B+1))
        heat = 10.**rng.uniform(-4, 4)
        E = 10.**rng.uniform(-2, 2)
        nu = int(rng.choice([1, 3]))
        p = 2*nu-1+rng.uniform(0, 3)
        j = np.arange(1, N+1, dtype=float)
        scale = min(N, (E*m)**(1/p), (2*E*m*B)**(1/(p+1)),
                    (E*m*heat)**(1/(p+1)), (E*R*heat)**(1/(p+2)))
        if scale < 1:
            continue
        z = (j <= scale)*j**p/E
        assert z.max() <= m and z.sum() <= 2*m*B
        assert (z*j).max() <= m*heat and z@j <= R*heat
        h = 1+j/heat
        n = z*h/2
        observed = np.sum(n*j**(-2*nu)/(h+E*j**(-p)*n))
        np.testing.assert_allclose(observed, sum(j[j <= scale]**(p-2*nu))/(3*E))
    print("500 resource configurations checked")


if __name__ == "__main__":
    local_models()
    fixed_fraction()
    schedules()
