"""Test cutoff and heat estimates for finite access to a moving state."""
from __future__ import annotations

import numpy as np


def precision(s, level, delta, g):
    if not delta:
        return level.copy()
    return np.maximum(s, np.minimum(level, (level/delta)**(1/(1+g))))


def trial(rng, nu, p, heat):
    N = int(rng.integers(2, 400))
    m = int(10**rng.uniform(0, 12))
    T = m*2*int(rng.integers(1, N+1))
    R = int(rng.integers(1, T+1))
    power = 10**rng.uniform(-10, 10)
    delta = rng.choice([0., 1., 10**rng.uniform(-9, 10)])
    gamma = rng.uniform(0., .5)
    q = 2*nu-1
    j = np.arange(1., N+1)
    raw = [m/j**q, T/j**(q+1)]
    if heat:
        raw.extend([m*power/j**(q+1), R*power/j**(q+2)])
    caps = np.minimum.reduce(raw)
    S = np.cumsum(j**(p-2*nu))
    L = np.cumsum(j**(p/2-nu))**2
    z_upper, z_lower = [precision(S, L, delta, g) for g in (gamma, 0.)]
    assert np.all(z_upper <= 1.000001*z_lower)
    Z0 = max(1., np.minimum(caps, z_lower).max())
    n = np.flatnonzero(z_lower <= Z0)[-1]+1
    if n < N:
        assert caps[n-1] <= 2**(q+2)*Z0
    X = max(1., np.minimum(caps, z_upper).max())
    if X > 1:
        i = np.minimum(caps, z_upper).argmax()
        assert caps[i] >= X
        assert X <= S[i] or X*max(1., delta*X**gamma) <= 1.000001*L[i]
    if p == q-1:
        k = max(1, (caps >= 1).sum())
        U = z_upper[k-1]
        n = min(N, int(np.ceil(2*k*U**(1/q))))
        b = int(np.ceil(max(1., delta*U**gamma)))
        assert n == N or caps[n-1]*U <= 1.000001
        assert X <= U*1.000001
        assert (S[n-1]+L[n-1]/b)/U < 15
    return Z0/X


if __name__ == "__main__":
    rng = np.random.default_rng(62126)
    costs = [trial(rng, nu, p, heat)
             for heat in [False, True] for nu in [1, 2, 3]
             for p in [0., 2*nu-2, 2*nu-1.6, 2*nu-1, 2*nu+1.5] for _ in range(100)]
    print(f"PASS {len(costs)} resource settings with and without heat charges")
    print(f"Largest ratio of the two precision bounds {max(costs):.4g}")
