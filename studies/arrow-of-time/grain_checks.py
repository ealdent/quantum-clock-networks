"""Independent numerical checks for grain.tex, all logs in nats.

Run with Python 3, NumPy and SciPy. Exhaustive small cubes and finite-size
identities test the derivation. No numerical result certifies an asymptotic limit.
"""
from itertools import combinations
from math import comb, exp, log
import numpy as np
from scipy.special import entr, logsumexp, gammaln
from scipy.optimize import brentq

ln2 = log(2)


def h(x):
    return entr(x) + entr(1.0 - x)


def inv_h(z):
    return brentq(lambda x: h(x) - z, 0.0, 0.5, xtol=5e-15)


def type_data(n):
    i = np.arange(n + 1)
    j = i[:, None]
    valid = j >= i
    t = gammaln(i + 1)
    table = np.full((n+1, n+1), -np.inf)
    table[valid] = (t[:, None] - t - t[(j-i).clip(min=0)])[valid]
    return table


def shells(n, beta):
    """Compute P(R) and all output entropies by hypergeometric convolution."""
    assert n % 2 == 1 and beta > 0
    b = type_data(n)
    r = np.arange((n + 1)//2)
    v = b[n, r] + beta * (n - 2*r)**2 / (2*n)
    z = logsumexp(v)
    pr = np.exp(v-z)
    f = np.zeros(n+1)
    for k in r:
        j = np.arange(k+1)
        J = r[:, None]
        joint = np.exp(b[J, j] + b[n-J, k-j] - b[n, k]) * pr[:, None]
        l = J + k - 2*j
        pl = np.bincount(l.clip(min=0).ravel(), weights=joint.ravel(), minlength=n+1)
        assert abs(pl.sum()-1) < 1e-10
        f[k] = f[n-k] = entr(pl).sum() + pl @ b[n]
    m = pr @ (1.0 - 2*r/n)
    return m, f, pr, z


def brute(n, beta):
    """Independently sum all flag strings and all positive spin strings."""
    a = np.arange(2**n)
    r = np.array([i.bit_count() for i in range(2**n)])
    p = np.exp(beta * (n-2*r)**2 / (2*n)) * (2*r < n)
    p /= p.sum()
    return np.array([entr(np.mean([p[a^i] for i in a[r == k]], axis=0)).sum()
                     for k in range(n+1)])


def random_bias_checks():
    """Verify the full-support lemma on nonexchangeable spin laws."""
    rng = np.random.default_rng(177)
    worst = 0.0
    for n in range(2, 10):
        labels = np.arange(2**n)
        bits = ((labels[:, None] >> np.arange(n)) & 1)
        for _ in range(15):
            cost = bits @ rng.uniform(0, 2, n)
            for _ in range(n):
                subset = rng.choice(n, 2, replace=False)
                cost += rng.random() * np.prod(bits[:, subset], axis=1)
            p = np.exp(-cost)
            p /= p.sum()
            r = bits.sum(axis=1)
            f = np.array([entr(np.mean([p[labels ^ i] for i in labels[r == k]], axis=0)).sum()
                          for k in range(n+1)])
            bound = np.mean([p @ np.log(p/p[labels ^ (1 << i)]) for i in range(n)])
            worst = max(worst, max(abs(np.diff(f)))-bound)
    assert worst < 1e-11


def cw_checks(qstar, n):
    m = (qstar-1)/(qstar+1)
    beta = log(qstar)/(2*m)
    w = 1-beta*(1-m*m)
    mu, f, pr, z = shells(n, beta)
    assert n*w > 1
    d = np.exp((n-1)*ln2+beta/(2*n)-z)
    delta = d/(1+d)
    rhs = (2*beta*m*mu*(1-1/(n*w)) + (2*beta*m/w)*delta
           + 2*(h(delta) + delta*n*ln2))
    assert max(abs(np.diff(f))) <= rhs + 1e-9
    gain = np.diff(f) + mu * log(qstar)
    assert min(gain) > 0
    below = min(gain) - mu * log(qstar/(qstar-1))
    assert np.allclose(f, f[::-1])
    print(f"{qstar:6d} {n:5d} {mu:10.7f} {min(gain):12.7f} "
          f"{mu*log(qstar)-rhs:13.7f} {below:13.7f}")


def budgets():
    # Perfect-order finite information optimum, A5.
    for n in range(1, 102, 2):
        k = np.arange(n+1)
        f = np.log(np.array([comb(n, int(a)) for a in k], dtype=float))
        for q in (1, 2, 3, 7, 20, 111):
            b = np.minimum(f, np.minimum(k, n-k)*log(q))
            assert min(np.diff(b)+log(q)) > -1e-10
            assert abs(max(f-b)-max(f-(n-k)*log(q))) < 1e-10
    # The optimum record rate A6 and the simpler converse A5.
    for m in (1, 0.8, 0.6, 0.4):
        p = (1-m)/2
        for q in (1, 2, 3, 4, 9, 11):
            grid = np.linspace(0, 0.5, 1001)
            vals = []
            for t in grid:
                a = (inv_h(min(h(p+m*t), h(p)+t*m*log(q)))-p)/m
                assert -1e-11 <= a <= t+1e-11
                vals.append(h(t)-h(np.clip(a, 0, t)))
            simple = (log(1+q)-h(p)-(1-p)*log(q)
                      if q*p < 1-p else 0)
            assert max(vals) >= simple-2e-5
            if m == 1:
                assert abs(max(vals)-log(1+1/q)) < 2e-5
            if q*p >= 1-p:
                assert max(vals) < 2e-9
    print("Perfect-order optimum (306 cases) and 24 general rate grids passed.")


if __name__ == "__main__":
    for n in range(1, 10, 2):
        for beta in (0.25, 1, 1.2, 3):
            assert np.max(abs(shells(n, beta)[1]-brute(n, beta))) < 1e-11
    print("20 small exhaustive flag/spin comparisons passed.")
    random_bias_checks()
    print("120 nonexchangeable full-support bias cases passed.")
    print("q-star     N        m_N   min at q*   lower bound   min at q*-1")
    for qstar in (4, 9, 19):
        for n in (51, 101, 201, 401):
            cw_checks(qstar, n)
    budgets()
