"""Numerical checks of the stationary hidden-correlation constructions.

Logarithms in computations are natural. Values labelled bits are converted.
"""
import numpy as np
from math import atanh, cosh, log, pi, sinh, sqrt
from scipy.optimize import brentq
from scipy.special import xlogy

ln2 = log(2)


def f(v):
    return (xlogy(1+v, 1+v)+xlogy(1-v, 1-v))/2


def entropy(p):
    return -xlogy(p, p).sum()


def full(x):
    """Four-state problem, evaluated in the two logical qubits."""
    a, b, c, d, z = x  # order 00,01,10,11 and 01/10 coherence
    lam = np.linalg.eigvalsh(np.array([[b, z], [z, c]]))
    assert lam.min() > -2e-14
    assert abs(a+b+c+d-1) < 2e-12
    return entropy([a+b, c+d])+entropy([a+c, b+d])-entropy(np.maximum(0, [a, d, *lam]))


def direct(v, separable):
    outside = max((1-v*v)/4, v/2 if separable else 0)
    return [outside, 0.5-outside, 0.5-outside, outside, v/2]


def analytic(v, separable):
    if separable and v > sqrt(2)-1:
        return ln2+xlogy(1-2*v, 1-2*v)/2+xlogy(v, v)
    return 2*f(v)


def answers(v):
    """Use the original physical detector in the four-qubit basis."""
    ans = []
    I = np.eye(4)
    exchange = np.zeros((4, 4))
    exchange[1, 2] = exchange[2, 1] = 1
    # Clock bit, meter bit, clock bit, meter bit.
    for sep in (False, True):
        a, b, c, d, z = direct(v, sep)
        rho = np.zeros((16, 16))
        rho[0, 0], rho[5, 5], rho[10, 10], rho[15, 15] = a, b, c, d
        rho[5, 10] = rho[10, 5] = z
        assert np.allclose(rho, rho.T)
        for l, r in [(0, 0), (1, 0), (0, 1), (1, 1)]:
            phase = 1j**np.array([l*(i >> 3) + r*((i >> 1) & 1) for i in range(16)])
            state = phase[:, None]*rho*phase.conj()[None, :]
            for j in (-1, 1):
                for k in (-1, 1):
                    prob = np.trace(state@np.kron(I+j*exchange, I+k*exchange)).real/4
                    ideal = (1+j*k*v*np.cos((l+r)*pi/2))/4
                    assert abs(prob-ideal) < 1e-12
                    ans.append(prob)
    return ans


def blocks(p, q, t, state=False):
    """Evaluate Z for a product comparison state and the tilted state.

    Controlled levels 0..N-1 and an outside qubit with opposite gap.
    The two entries at the ends have no partner. No giant matrices.
    """
    a = p[:-1]*q
    b = p[1:]*(1-q)
    u = (np.log(a)-np.log(b))/2
    w = np.hypot(u, t)
    base = np.sqrt(a*b)
    mult = base*np.sinh(w)/w
    diag = base*np.cosh(w)
    left = diag+mult*u
    right = diag-mult*u
    off = mult*t
    tab = np.column_stack((p*q, p*(1-q)))
    tab[:-1, 0] = left
    tab[1:, 1] = right
    Z = tab.sum()
    mean = 2*off.sum()/Z
    probs = tab/Z
    lam = np.r_[tab[0, 1], tab[-1, 0], base*np.exp(w), base*np.exp(-w)]/Z
    check = np.r_[left*right-off**2]/(a*b)
    assert np.max(abs(check-1)) < 2e-10
    info = entropy(probs.sum(axis=1))+entropy(probs.sum(axis=0))-entropy(lam)
    C = 2*sqrt(q*(1-q))*np.sum(np.sqrt(p[:-1]*p[1:]))
    assert Z <= cosh(t)-(cosh(t)-sinh(t)/t)*(1-C)+2e-12
    assert info <= t*mean-log(Z)+1e-11
    if state:
        return probs, off/Z
    return Z, mean, info


def sine(N, v):
    p = (2/(N+1))*np.sin(np.arange(1, N+1)*pi/(N+1))**2
    t = brentq(lambda u: blocks(p, 0.5, u)[1]-v, 1e-6, 3, xtol=1e-14)
    Z, mean, info = blocks(p, 0.5, t)
    assert abs(mean-v) < 1e-12
    B = np.cos(pi/(N+1))
    u = atanh(v)
    lower = f(v)-np.log1p(-(1-v/u)*(1-B))
    upper = t*v-log(Z)
    assert lower-1e-11 <= info <= upper+1e-11
    # Twirled product reference. Separable across the isolation boundary.
    gamma = v/B
    assert gamma <= 1
    a, b = p[:-1]/2, p[1:]/2
    off = gamma*np.sqrt(a*b)
    length = np.sqrt((a-b)**2+4*off**2)
    lam = np.r_[p[0]/2, p[-1]/2, (a+b+length)/2, (a+b-length)/2]
    sep = entropy(p)+ln2-entropy(lam)
    assert abs(2*off.sum()-v) < 1e-12
    assert lower-1e-11 <= sep <= f(gamma)+1e-11
    return lower, info, upper, sep


def interval_certificate(N, v, cut, m):
    """Construct normalized diagonal and edge allocations from section 5c."""
    p = (2/(N+1))*np.sin(np.arange(1, N+1)*pi/(N+1))**2

    def retained(t):
        _, k = blocks(p, 0.5, t, state=True)
        return 2*k[cut:-cut].sum()

    t = brentq(lambda x: retained(x)-v, 1e-7, 4, xtol=1e-14)
    diag, k = blocks(p, 0.5, t, state=True)
    loss = 2*(k[:cut].sum()+k[-cut:].sum())
    k[:cut] = k[-cut:] = 0
    assert abs(2*k.sum()-v) < 1e-12
    used = np.zeros(N)
    edge = np.zeros(N-1)
    for i in range(N-m+1):
        part = k[i:i+m-1]/(m-1)
        cost = part.max()
        used[i:i+m] += cost
        if cost:
            means = part/cost
            assert np.all((means >= 0) & (means <= 1))
            edge[i:i+m-1] += cost*means
    assert np.max(abs(edge-k)) < 1e-14
    occ = np.max(used[:, None]/diag)
    assert occ < 1
    a, b = diag[:-1, 0], diag[1:, 1]
    h = np.hypot(a-b, 2*k)
    lam = np.r_[diag[0, 1], diag[-1, 0], (a+b+h)/2, (a+b-h)/2]
    assert abs(lam.sum()-1) < 1e-12 and lam.min() > 0
    mi = entropy(diag.sum(axis=0))+entropy(diag.sum(axis=1))-entropy(lam)
    print(f"windows N={N} v={v} width={m} cut={cut}, diagonal used {occ:.5f}, "
          f"lost contrast {loss:.5g}, cost {mi/ln2:.10f} bits")


def run():
    rng = np.random.default_rng(4252937)
    for _ in range(3500):
        a, b, c, d = rng.dirichlet([0.6]*4)
        z = np.sqrt(b*c)*rng.uniform()
        assert full((a, b, c, d, z)) >= 2*f(2*z)-2e-11
        z = min(z, np.sqrt(a*d))
        assert full((a, b, c, d, z)) >= analytic(2*z, True)-2e-11
        blocks(rng.dirichlet(np.full(rng.integers(2, 17), 2)), rng.uniform(0.04, 0.96),
               rng.uniform(0.05, 3))
    for v in np.r_[np.linspace(0, 0.5, 121), sqrt(2)-1]:
        answers(v)
        for sep in (True, False):
            assert abs(full(direct(v, sep))-analytic(v, sep)) < 1e-11
    v = 0.5
    print("Exact gap 1/2. Information in bits")
    print("separable direct %.9f, direct %.9f, limiting %.9f" %
          (analytic(v, True)/ln2, analytic(v, False)/ln2, f(v)/ln2))
    print("N    lower       tilted      upper       separable    scaled excess (nats)")
    for N in (2, 3, 4, 8, 16, 32, 128, 512, 2048, 8192):
        lo, val, hi, sep = sine(N, v)
        if N == 2:
            assert abs(val-2*f(v)) < 1e-12
        limit = (val-f(v))*(N+1)**2
        print(f"{N:4d} {lo/ln2:.9f} {val/ln2:.9f} {hi/ln2:.9f} {sep/ln2:.9f} {limit:.7f}")
    theory = pi*pi/2*(1-v/atanh(v))
    assert abs(limit/theory-1) < 1e-3
    print(f"predicted limit {theory:.8f}")
    for bias, width, cut in ((0.25, 2, 8), (0.5, 4, 16), (0.8, 10, 128)):
        interval_certificate(8192, bias, cut, width)


if __name__ == "__main__":
    run()
