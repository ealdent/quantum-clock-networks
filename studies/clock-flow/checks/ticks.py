"""Numerical cross-check of the perfectly sampled time-reading variational problem."""
import numpy as np
from scipy.integrate import solve_bvp, simpson
from scipy.special import airy, ai_zeros

a = -ai_zeros(1)[0][0]
K = 4*a**3/27


def solution(s, bands, tol):
    n = np.arange(bands)[:, None]
    z = np.linspace(0, s, 151)
    X = n+z/s
    eps = s**(2/3)
    if s < 2.8:
        f, g = airy(eps*X-a)[:2]
        g *= eps/s
    else:
        f = np.zeros_like(X)
        g = np.zeros_like(X)
        f[0], f[1] = np.tanh(z), 1/np.cosh(z)
        g[0], g[1] = f[1]**2, -f[0]*f[1]
    size = np.linalg.norm(f, axis=0)
    f /= size
    g /= size
    g -= f*np.sum(f*g, axis=0)

    def law(x, y):
        u, v = np.split(y, 2)
        w = np.sum(v**2+n*u**2, axis=0)/np.sum(u**2, axis=0)
        return np.vstack([v, (n-w)*u])

    def seam(y, w):
        l, r = np.split(y, 2)
        e, t = np.split(w, 2)
        return np.r_[l[0], e[-1], l[1:]-e[:-1], r[2:]-t[1:-1], l@l-1]

    ans = solve_bvp(law, seam, z, np.vstack([f, g]), tol=tol, max_nodes=5000)
    assert ans.success, ans.message
    z = np.linspace(0, s, 4097)
    u, v = np.split(ans.sol(z), 2)
    A = (v**2).sum(axis=0)
    B = (n*u**2).sum(axis=0)
    D = simpson(B, x=z)/s
    V = s*simpson(A, x=z)
    J = V/s+s*D
    b = B[-1]
    # Integrate the shifted profiles directly, independently of the seam values.
    ch = np.array([simpson((u[:-j]*u[j:]).sum(axis=0), x=z)/s
                   for j in range(1, bands)])
    heights = s*np.arange(1, bands)*ch
    assert np.max(abs(heights-u[:-1, -1])) < 1e-6
    assert abs(heights@heights-1) < 2e-6
    assert abs(v[1, 0]-v[0, -1]) < 2e-7
    assert abs(v[0, 0]-1) < 2e-7
    assert abs(v[-1, -1]) < 1e-6
    assert max(abs(A-B+b/2)) < 1e-6
    assert np.min(u) > -1e-8 and np.max(abs((u**2).sum(axis=0)-1)) < 1e-7
    assert K/(D+.5)**2 < V < 1/D
    assert 1 < s*s*D/V < 2
    # Compare the Uhlenbeck integrals with the seam data at four points.
    eig = np.arange(bands)
    I = np.cumsum((u[1:, 0]**2/eig[1:])[::-1])[::-1]
    for idx in (0, 973, 2415, -1):
        uv = np.outer(u[:, idx], v[:, idx])
        W = uv-uv.T
        integral = u[:, idx]**2 + (W**2/(eig[None, :]-eig[:, None]+np.eye(bands))).sum(axis=1)
        assert np.max(abs(integral-np.r_[I,0])) < 1e-6
    return np.array([D, V, b, J, b*np.exp(2*s),
                     (V+s*s*(.5+D)-a*eps**2)/s**4,
                     (V-K/(D+.5)**2)*(D+.5)**6])


if __name__ == "__main__":
    cases = ((.15, 46), (.25, 31), (.6, 19), (1., 13), (2., 9),
             (3., 7), (5., 6), (8., 5), (12., 4))
    results = []
    for s, bands in cases:
        # J approaches 2 within 6e-11 at s=12. Resolve the sign before
        # testing strict bounds. Use the seam mass to test its coefficient.
        tol = 4e-10 if s == 12 else 3e-8
        value = solution(s, bands, tol)
        other = solution(s, bands+2, tol/4)
        assert max(abs(value-other)) < 1e-5
        results.append(other)
    D, V, b, J, seam, high, premium = np.array(results).T
    assert np.all(np.diff(D) < 0) and np.all(np.diff(V) > 0)
    assert np.all(np.diff(J) > 0)
    assert abs(seam[-1]-16/(1+1/np.sqrt(2))**2) < 5e-6
    assert abs(high[0]*720-1) < .04 and abs(premium[0]*180/K**2-1) < .04
    print("18 boundary problems at 9 prices and two band cutoffs")
    print("72 integral checks, slope, shifted-profile sum rule and both endpoint corrections")
