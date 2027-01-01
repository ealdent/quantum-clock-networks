"""Synthetic clock marks, hidden mixtures and one-sided field heating."""
from __future__ import annotations

import numpy as np


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=3e-11, atol=2e-13)


def four_labels():
    v = np.array([2., 3., 1., 4.])
    xi = np.array([1., 1., 7., 8.]) / 20
    r = np.hypot(1, v/2)
    mu = np.sinh(xi)*r/v
    assert np.all((0 < mu) & (mu < .5))
    # Push the physical references to the common equal-diagonal frame.
    refs = []
    for a, b, c, d in zip(v, r, mu, xi, strict=True):
        gain = np.sqrt(b*np.cosh(d))
        frame = np.array([[gain, 0.], [-c*a/gain, 1/gain]])
        ref = frame @ np.diag([1/b, b]) @ frame.T
        close(ref, [[np.cosh(d), -np.sinh(d)], [-np.sinh(d), np.cosh(d)]])
        refs.append(ref)
    refs = np.array(refs)
    # Independent matrix formula and midpoint state for every pair.
    average = (refs[:, None]+refs[None, :])/2
    det = np.linalg.det(average)
    price = 2*np.sqrt(det)-2
    close(price, (2*np.sinh((xi[:, None]-xi[None, :])/4))**2)
    common = average/np.sqrt(det)[..., None, None]
    excess = (np.linalg.inv(refs)[:, None] @ common).trace(axis1=-2, axis2=-1)-2
    close(excess, price)
    close(excess.transpose(), price)

    G = ((v[:, None]-v[None, :])/2)**2
    P = price[2, 3]
    E = P/9
    assert price[:2, 2:].min() > 36*P
    close(G[price <= E].max(), .25)
    # Exhaust all mixture vertices, including diagonal pairs.
    vals = [G[price <= E].max()]
    for x, y in zip(price.flat, G.flat, strict=True):
        if x > E:
            continue
        high = price > E
        t = (E-x)/(price[high]-x)
        vals.extend((1-t)*y + t*G[high])
    close(max(vals), 17/36)
    assert np.all(G <= .25 + 2*price/P + 1e-11)
    # Recover a single rule for the two slopes. The grid supplements
    # the analytic interval inequality and does not prove a supremum.
    x = np.unique(np.r_[np.linspace(-4., 4., 80001), xi, (xi[2]+xi[3])/2])
    costs = (2*np.sinh((x[None, :]-xi[:, None])/2))**2
    slope = np.array([1/16, 1/16, 9/4, 9/4]) / P
    width = np.sqrt(37/144+slope[:, None]*(costs-E))
    lower = (v[:, None]-width).max(axis=0)
    upper = (v[:, None]+width).min(axis=0)
    assert (lower <= upper).all()
    rule = np.clip(lower, 1., 4.)
    assert np.max((rule-v[:, None])**2-slope[:, None]*(costs-E)) <= 37/144+1e-10
    t = min(1., E/(2*np.sinh((xi[3]-xi[0])/2))**2)
    assert .25 < .25+t/4 < 37/144 < max(vals)
    print(f"PASS four labels, E={E:.10g}, iid=.25, "
          f"shared in [{.25+t/4:.8f}, {37/144:.8f}], population={max(vals):.8f}")


def charge(rng):
    # Randomized sectors can have extremely different probabilities.
    # The second input contributes visits but never has to pay heat here.
    n = 100000
    p, q = 10.**rng.uniform(-80., 0., (2, n))
    p[::17] = q[::19] = 0.
    x, y, s = rng.random((3, n))
    j = rng.integers(1, 513, n)
    heat = 2*j*x*np.sinh(s)**2
    cross = np.minimum(p, q)*np.sqrt(x*y)*np.sinh(s)
    left = cross**2*j
    right = p*heat*((p*x+q*y)/2)
    assert (left <= right*(1+1e-13)).all()

    # The selected mark has cost E/q, while its mean load stays fixed.
    q = 10.**np.linspace(-30, 0, 601)
    E = .125
    # Determinant-one covariance diag(b, 1/b) relative to the unit reference.
    b = 1+E/(2*q)+np.sqrt(E/q+(E/(2*q))**2)
    cost = (b-1)**2/b
    close(q*cost, E)
    close(q*(b+1/b)+(1-q)*2, 2+E)
    print(f"PASS {n} one-sided sector checks, {q.size} mark masses from 1e-30 to 1")


def raw_energy():
    # For labels v=1 and 2 the exact common-state cost at p=1 grows
    # like (log N)/16. Even a perfect reader can be wrong by 1/2.
    E = .125
    for k in range(2, 19):
        n = 2**k
        j = np.arange(1, n+1, dtype=float)
        gap = np.arcsinh(2/np.hypot(2*j, 2))-np.arcsinh(1/np.hypot(2*j, 1))
        P = j @ (2*np.sinh(gap/4))**2
        q = 1/np.log(n)
        assert q*P < E and P > 0
    assert P > E
    print(f"PASS raw finite energy, N={n}, q={q:.6g}, mark cost={P:.6g}, mean={q*P:.6g}")


if __name__ == "__main__":
    four_labels()
    charge(np.random.default_rng(424848))
    raw_energy()
