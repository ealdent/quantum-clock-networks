"""Inverse construction, derivative escape, and continuous realizations. No data files."""
from math import pi, sqrt
import numpy as np
from scipy.linalg import null_space, qr
from scipy.optimize import brentq, root
from scipy.special import gamma, gammainc

rng = np.random.default_rng(406932)
residuals = []


def check(left, right, tol=2e-10):
    diff = np.max(np.abs(np.asarray(left) - np.asarray(right)))
    residuals.append(diff)
    assert diff < tol, (diff, left, right)


def cardinal(y, shift):
    """Lagrange coefficients at zero for distinct nodes y+shift."""
    delta = y[:, None] - y
    np.fill_diagonal(delta, 1)
    r = (y+shift)[:, None]/delta
    np.fill_diagonal(r, 1)
    return np.prod(r, axis=0)


def model(x, q, mixed, p, beta, m):
    d = np.sqrt(q)
    c = mixed/d
    z = sqrt(p/(1-p))
    h = np.diag(x)
    b = np.column_stack([np.eye(len(x)), -z*d])
    H = b.T@h@b
    g = np.r_[sqrt(p)*d, sqrt(1-p)]
    f = np.r_[c, 0.]
    check(g@g, 1)
    check(f@f, 1)
    check((g@f)**2, p*beta)
    check(H@g, 0)
    evals = np.linalg.eigvalsh(H)
    check(evals[0], 0)
    assert evals[1] > 0
    check(H[:-1, :-1], h)
    check((g[:-1]@g[:-1]), p)
    # The iterates must have the right coordinates including their last entry.
    # Normalize H to make primary and recursive moment errors comparable.
    scale = evals[-1]
    v = f
    for j in range(m):
        check(v, np.r_[c*(x/scale)**j, 0.])
        v = H@v/scale
    assert abs(v[-1]) > 1e-23
    return H, f, g


def inverse(r, beta):
    y = np.r_[0., np.cumsum(rng.uniform(.6, 1.5, r-1))]
    q0 = rng.uniform(beta, .5*(1+beta))
    q = np.r_[q0, (1-q0)*rng.dirichlet(np.full(r-1, 3))]
    def price(s):
        return beta*np.sum(cardinal(y, s)**2/q) - 1
    s = brentq(price, 0, 40, xtol=1e-20)
    x = y+s
    assert price(s*.9) < 0 < price(s*1.1)
    model(x, q, sqrt(beta)*cardinal(y, s), .78, beta, r)
    t = rng.random()*40
    signal = 1-abs(np.exp(-1j*t*x)@q)**2
    if beta >= .5:
        assert signal < 1-(2*beta-1)**2


def extra(r, beta):
    y = 2*np.arange(r-1)
    q = np.r_[.5, beta/2, np.full(r-2, (1-beta)/(2*(r-2)))]
    b = sqrt(beta)
    n = 2
    while True:
        eps = 1/(n+1)
        def weights(a):
            return np.r_[a, b*cardinal(y, 2*eps) - a*cardinal(y, eps)]
        def price(a):
            return np.sum(weights(a)**2/q)-1
        if price(b/2) < 0:
            break
        n *= 2
        assert n < 10**9
    a = brentq(price, -1, b/2, xtol=1e-16)
    x = np.r_[eps, y+2*eps]
    model(x, q, weights(a), .75, beta, r-1)
    # Check the full phase, including the common offset.
    check(np.exp(-1j*pi*(n+1)*x)@q, 0, tol=1e-7)
    return n


def continuous_extra():
    """Construct a bounded positive density with the same 9 required moments."""
    # Odd window 3*pi. Rescale energies by pi, hence compare at time pi.
    y = np.array([0., 1., 3.])
    q = np.array([.5, 3/8, 1/8])
    beta, p = .6, .7
    mu = q@y
    variance = q@(y-mu)**2
    s = sqrt(variance*(1-beta)/beta)-mu
    u = sqrt(beta)*q*(1-(mu+s)*(y-mu)/variance)
    H, f, g = model(y+s, q, u, p, beta, 2)
    v = np.r_[null_space(np.stack([f[:-1], (H@f)[:-1]])).ravel(), 0.]
    w = null_space(np.stack([g, f]))@np.array([.43, -.28])
    big = np.zeros((5, 5))
    big[:-1, :-1], big[:-1, -1], big[-1, :-1], big[-1, -1] = H, w, w, 4.2
    lam, U = np.linalg.eigh(big)
    F, V = U.T@np.r_[f, 0.], U.T@np.r_[v, 0.]
    check(lam[0], 0)
    check(F[0]**2, p*beta)
    assert min(np.diff(lam)) > 0 and min(abs(F)) > 0
    X = np.r_[F[1:]**2, lam[1:], V[1:]/F[1:]]
    # Replace each positive mass by a flat bump and add a background eps*exp(-x).
    # The spare vector equals z_j*f on each bump interval and zero elsewhere.
    # The scalar atom at zero in both f and v stays unchanged.
    def moments(X, eps):
        weights, x, z = np.split(X, 3)
        halfwidth = eps
        out = []
        for i, count in enumerate((4, 3, 2)):
            for k in range(count):
                mk = x**k
                if k >= 2:
                    mk = mk + k*(k-1)*x**(k-2)*halfwidth**2/6
                raw = (weights*z**i)@mk
                if eps == 0:
                    bg = 0.
                elif i == 0:
                    bg = gamma(k+1)
                else:
                    bg = gamma(k+1)*(z**i)@(gammainc(k+1,x+eps)-gammainc(k+1,x-eps))
                out.append(raw+eps*bg)
        return np.array(out)
    target = moments(X, 0.)
    jac = np.array([np.imag(moments(X+1j*1e-14*e, 0))/1e-14
                    for e in np.eye(len(X))]).T
    pivots = qr(jac, pivoting=True)[2][:9]
    assert np.linalg.matrix_rank(jac) == 9
    def restore(a):
        z = X.copy()
        z[pivots] = a
        return z
    eps = 1e-5
    sol = root(lambda a: moments(restore(a), eps)-target, X[pivots],
               tol=1e-11)
    assert sol.success
    data = restore(sol.x)
    weights, x, z = np.split(data, 3)
    assert np.min(weights)>0 and x[0]>eps and np.min(np.diff(x))>2*eps
    t = moments(data, eps)
    check(t, target)
    # Reconstruct the compressed pairings independently by direct multiplication.
    G = np.array([[t[0]+F[0]**2, t[1], t[4]+F[0]*V[0]],
                  [t[1], t[2], t[5]], [t[4]+F[0]*V[0], t[5], t[7]+V[0]**2]])
    J = np.array([[t[1], t[2], t[5]], [t[2], t[3], t[6]], [t[5], t[6], t[8]]])
    S = np.stack([f, H@f, v], axis=1)
    check(G, S.T@S)
    check(J, S.T@H@S)
    return np.max(abs(t-target)), np.min(weights)


if __name__ == '__main__':
    for r in range(2, 9):
        for beta in (.1, .25, .5, .57, .75, .89, .95, .99):
            inverse(r, beta)
    largest = max(extra(r, beta) for r in range(3, 8)
                  for beta in (.25, .5, .6, .77, .9, .95, .99))
    err, weight = continuous_extra()
    print(f'56 inverse, 35 extra cases. Largest n = {largest}. '
          f'Max absolute residual {max(residuals):.4g}.')
    print(f'Rank 9 continuous realization, min bump weight {weight:.4g}, error {err:.4g}.')
