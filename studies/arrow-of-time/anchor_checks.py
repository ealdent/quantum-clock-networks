"""Exact-family numerical checks of B1--B3. Requires numpy. Entropy in nats."""
from itertools import product
from math import exp, log
import numpy as np


def close(x, y, atol=2e-10):
    np.testing.assert_allclose(x, y, atol=atol, rtol=0)


def strings(n):
    return np.array(list(product((1, -1), repeat=n)))


def cw(n, k, beta):
    s = strings(n + k)
    p = np.exp(beta * s.sum(1)**2 / (2 * (n + k)))
    p /= p.sum()
    return s, p


def condition(s, mu, n, sign=1):
    weights = mu * ((s[:, n:].sum(1) * sign) > 0)
    close(weights.sum(), .5)
    return weights.reshape(2**n, -1).sum(1) * 2


def entropy(p):
    a = p[p > 0]
    return -a @ np.log(a)


def flip_sum(p, n):
    ix = np.arange(2**n)
    return sum(p @ np.log(p / p[ix ^ (1 << i)]) for i in range(n))


def convolve(p, n, r):
    """Compute noisy distribution and derivative using each channel in turn."""
    ix = np.arange(2**n)
    dp = np.zeros_like(p)
    for i in range(n):
        j = ix ^ (1 << i)
        dp = dp * (1 - r) + dp[j] * r + p[j] - p
        p = p * (1 - r) + p[j] * r
    return p, dp


def rotation_and_tags():
    # Work in a small instance where the full stationary vector is tractable.
    n, k, q, beta = 2, 1, 3, 1.35
    s, mu = cw(n, k, beta)
    x = np.array([[0., 1.], [1., 0.]])
    I = np.eye(2)
    def tensor(factors):
        out = np.array([1.])
        for a in factors:
            out = np.kron(out, a)
        return out
    def yrow(bits):
        return tensor([np.array([1, -1j * j]) / np.sqrt(2) for j in bits])
    all_tags = np.stack([yrow(b) for b in s], axis=1)
    w = np.stack([yrow(np.r_[b, b[:n]]) for b in s], axis=1) @ all_tags.conj().T
    close(w.imag, 0.)
    close(w.conj().T @ w, np.eye(len(s)))
    # Single-site conditional projectors in the sign basis.
    g = np.zeros((len(s), len(s)))
    for u, signs in enumerate(s):
        for i, bit in enumerate(signs):
            if bit == 1:
                idx = [u, u ^ (1 << (n+k-1-i))]
                v = np.sqrt(mu[idx] / mu[idx].sum())
                g[np.ix_(idx, idx)] += I - np.outer(v, v)
    g = all_tags @ g @ all_tags.conj().T
    close(g.imag, 0.)
    hd = sum(tensor([(I+x)/2 if i == j else I for i in range(n)]) for j in range(n))
    eig, vec = np.linalg.eigh(hd)
    v = np.vstack([np.kron(np.eye(len(s)), (vec * np.isclose(eig, a)) @ vec.T)
                   for a in range(n+1)])
    j = v @ w
    parent = j @ g @ j.conj().T + np.eye(j.shape[0]) - j @ j.conj().T
    assert np.linalg.eigvalsh(parent)[1] > 1e-6
    close(parent.imag, 0.)
    psi = j @ all_tags @ np.sqrt(mu)
    close(psi.imag, 0.)
    close(parent @ psi, 0.)
    constraint = np.kron(np.eye((n+1)*len(s)), hd) - np.kron(
        np.diag(np.arange(n+1)), np.eye(len(s)*2**n))
    close(constraint @ psi, 0.)
    close(parent @ constraint, constraint @ parent)
    # Each logical basis state contributes a diagonal matrix of Schmidt
    # coefficients. Form the explicit reduced density via these matrices.
    code = np.stack([tensor([np.r_[1., np.zeros(q)] if u==1 else
                            np.r_[0., np.ones(q)/np.sqrt(q)] for u in b])
                     for b in strings(n)])
    for t in np.linspace(-np.pi/2, np.pi/2, 39):
        state = np.exp(-1j * t * np.arange(n+1)) @ psi.reshape(n+1, -1)
        close(np.linalg.norm(state), 1.)
        for sign in (1, -1):
            z = (all_tags.conj().T @ state.reshape(len(s), -1))[s[:, n] == sign]
            close(np.linalg.norm(z)**2, .5)
            p = condition(s, mu, n, sign)
            r = (1+np.sin(t))/2
            noisy, _ = convolve(p, n, r)
            close(2 * np.sum(abs(z)**2, axis=0), noisy)
            rho_a = sum(np.diag(d) @ np.diag(d.conj()) for d in z @ code) * 2
            close(np.trace(rho_a), 1.)
            close(entropy(np.linalg.eigvalsh(rho_a)), entropy(noisy) +
                  noisy @ (strings(n) == -1).sum(1) * log(q))
    print("B1  real isometries, unique real parent ground state, commutation, phase normalization")
    print("    explicit reduced spectra and entropies at 39 phases on both branches verified")


def thresholds():
    rng = np.random.default_rng(39781)
    n_laws = 0
    for n in range(1, 10):
        for family in range(3):
            if family == 0:
                p = rng.dirichlet(np.ones(2**n))
            elif family == 1:
                p = rng.dirichlet(np.full(2**n, 2.2))
            else:
                p = np.full(2**n, 2.**(-n))
            lam = flip_sum(p, n)
            for r in np.linspace(0, 1, 81):
                f, df = convolve(p, n, r)
                dH = -np.log(f) @ df
                assert abs(dH) <= lam+1e-10
                if r in (0., 1.):
                    close(dH, (1-2*r)*lam)
            n_laws += 1
    print(f"B2  derivative bound and endpoint equalities for {n_laws} laws x 81 noise levels")
    n_gibbs = 0
    for n, k, beta in product(range(1, 10), (1, 3, 5), (.2, .9, 1., 1.25, 1.5, 2.3)):
        s, mu = cw(n, k, beta)
        p = condition(s, mu, n)
        close(p[::-1], condition(s, mu, n, -1))
        m = p @ strings(n)[:, 0]
        c = mu @ (s[:, 0]*s[:, 1])
        lam = flip_sum(p, n)/n
        assert m*log((1+m)/(1-m)) <= lam+1e-10
        assert lam <= 2*beta*c*(n+k-1)/(n+k)+1e-10
        if k == 1:
            close(m, c)
            close(lam/m, 2*beta*n/(n+1))
        n_gibbs += 1
    print(f"B3  one-spectator equality and majority bounds for {n_gibbs} Gibbs laws")
    n, k, beta = 9, 1, 1.5
    s, mu = cw(n, k, beta)
    p = condition(s, mu, n)
    m = p @ strings(n)[:, 0]
    qstar = exp(flip_sum(p, n)/(n*m))
    print(f"    N=9 k=1 beta=1.5 m={m:.8f}, q*={qstar:.8f}")
    assert 14 < qstar < 15
    for q in (2, 14, 15):
        vals = []
        for r in np.linspace(0, 1, 201):
            y, _ = convolve(p, n, r)
            vals.append(entropy(y)+n*((1-m)/2+r*m)*log(q))
        close(vals[-1] - vals[0], n*m*log(q))
        print(f"    q={q:2d}, net gain={vals[-1]-vals[0]:.6f}, smallest step={min(np.diff(vals)):.6f}")
        assert (min(np.diff(vals))>0) == (q>qstar)


if __name__ == "__main__":
    rotation_and_tags()
    thresholds()
