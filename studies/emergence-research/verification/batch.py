"""Independent finite checks for BATCH.md. Entropies in nats unless converted."""
from itertools import product
from math import comb, log, pi, sqrt
import numpy as np
from scipy.optimize import brentq, minimize
from scipy.special import entr
from scipy.stats import binom


def tv(p, q):
    return np.abs(p-q).sum()/2


def js(p):
    return entr((p+p[::-1])/2).sum() - entr(p).sum()


def signs(n, v):
    return np.array([np.prod((1+v*np.array(d))/2)
                     for d in product((-1, 1), repeat=n)])


def clipped(p, e):
    if e >= tv(p, p[::-1])/2:
        return (p+p[::-1])/2
    w = p+p[::-1]
    b = (p-p[::-1])/w

    def q(c):
        return w*(1+np.clip(b, -c, c))/2

    return q(brentq(lambda c: tv(p, q(c))-e, 0, 1))


def optimize(p, e):
    """Minimize with both laws free, using epigraph variables for the absolute values."""
    m = len(p)
    r = np.r_[p, p[::-1]]

    def obj(z):
        x, y = np.split(z[:2*m], 2)
        return entr((x+y)/2).sum() - entr(z[:2*m]).sum()/2

    def eq(z):
        return z[:2*m].reshape(2, -1).sum(axis=1)-1

    def ineq(z):
        t = z[2*m:]
        return np.r_[t+z[:2*m]-r, t-z[:2*m]+r, 2*e-t.reshape(2, -1).sum(axis=1)]

    z = np.r_[r, np.ones_like(r)*e/m]
    r0 = minimize(obj, z, method="SLSQP", bounds=[(0., 1.)]*len(z),
                  constraints=[dict(type="eq", fun=eq), dict(type="ineq", fun=ineq)],
                  options=dict(ftol=1e-12, maxiter=400))
    assert r0.success, r0.message
    return r0.fun


def token(g):
    lab = np.arange(g)
    e = np.column_stack((lab, g-1-lab))
    U = np.exp(2j*pi*np.outer(lab, lab)/g)/sqrt(g)
    for a, b in product(lab, repeat=2):
        v = np.exp(2j*pi*e @ np.array([a, b])/g)/sqrt(g)
        dist = abs(U.conj().T@v)**2
        assert abs(dist[(a-b)%g]-1) < 1e-12
        step = 1 if g%2 else 2
        m = g//step
        r = np.arange(m)
        w = np.exp(2j*pi*(a+b)*(3+r)/g)/sqrt(m)
        w *= np.exp(-2j*pi*((b-a)%g)*r/g)
        out = abs(np.fft.fft(w))**2/m
        assert abs(out[(2*a//step)%m]-1) < 1e-12


def pair_law(q, N):
    """Construct the normalized density in each flag from the two-level pairs."""
    x = np.sqrt(2/(N+1))*np.sin(pi*np.arange(1, N+1)/(N+1))
    B = np.cos(pi/(N+1))
    p = x[:-1]*x[1:]/B
    D = np.zeros((2*N, 2*N))
    for j in range(N-1):
        D[2*j, 2*j+3] = D[2*j+3, 2*j] = 1
    w = q+q[::-1]
    h = 0.
    plus = np.zeros_like(q)
    for k in range(len(q)//2):
        b = (q[k]-q[-1-k])/w[k]
        A = np.zeros_like(D)
        for j in range(N-1):
            ix = [2*j, 2*j+3]
            A[np.ix_(ix, ix)] = p[j]*np.array([[1., b], [b, 1.]])/2
        tau = A.reshape(N, 2, N, 2)
        X = tau.trace(axis1=1, axis2=3)
        Y = tau.trace(axis1=0, axis2=2)
        assert np.allclose(Y, np.eye(2)/2)
        assert np.allclose(X, np.diag(x*x))
        eig = np.linalg.eigvalsh(A)
        assert eig.min() > -1e-12
        h += w[k]*(entr(X.diagonal()).sum()+log(2)-entr(np.maximum(0, eig)).sum())
        plus[k] = w[k]*(1+(A@D).trace())/2
        plus[-1-k] = w[k]*(1-(A@D).trace())/2
    assert np.max(abs(plus-q)) < 1e-12
    assert abs(h-js(q)+log(B)) < 1e-12


def simulate(bits, q, v, delay):
    n = len(bits)//2
    diff = np.diff(bits)%4
    nz = np.flatnonzero(diff)
    if len(nz) == 0:
        return q if bits[0] == 0 else q[::-1]
    first = nz[0]
    # Inferred entirely from the differences available by this trial.
    first_bit = int(diff[first] == 3)
    recovered = (first_bit+np.r_[0, np.cumsum(diff)])%4
    assert np.array_equal(recovered, bits)
    k = 0 if delay else (first+1)//2
    Q = q if first_bit == 0 else q[::-1]
    out = Q.reshape(2**k, -1).sum(axis=1)
    for i in range(k, n):
        bias = v*(1-recovered[2*i]-recovered[2*i+1])
        out = np.kron(out, np.array([1-bias, 1+bias])/2)
    return out


def timing(n, v):
    p = signs(n, v)
    r = (p+p[::-1])/2
    zero = [[], []]
    e = tv(p, p[::-1])/5
    q = clipped(p, e)
    for cmd in product((0, 1), repeat=2*n):
        # Every parity is distributed over exactly 2**n equally likely sign pairs.
        target = np.array([1.])
        for a,b in zip(cmd[::2], cmd[1::2]):
            u = v*np.cos(pi*(a+b)/2)
            target = np.kron(target, np.array([1-u, 1+u])/2)
        for delay in (0, 1):
            sim = simulate(cmd, p, v, delay)
            assert tv(sim, target) < 2e-13
            assert tv(simulate(cmd, q, v, delay), target) < e+2e-12
            zero[delay].append(tv(simulate(cmd, r, v, delay), target))
    seq = v/4*sum(comb(2*j, j)*((1-v*v)/64)**j for j in range((n+1)//2))
    assert abs(np.mean(zero[0])-seq) < 1e-12
    assert abs(np.mean(zero[1])-tv(p, p[::-1])/4**n) < 1e-12
    assert abs(np.max(zero)-tv(p, p[::-1])/2) < 1e-12


def sums():
    for n in (1, 2, 4, 8, 16, 32, 64):
        p = binom.pmf(np.arange(n+1), n, .75)
        print(n, "binary bits", round(js(p)/log(2), 7),
              "mean error with delay at zero cost", tv(p, p[::-1])/4**n)
    n = 50000
    h = lambda j: entr(binom.pmf(np.arange(j+1), j, .5)).sum()
    asym = .5*(log(pi*n/4)+1)
    assert abs(2*h(n)-h(2*n)-asym) < 1e-8
    print("twirled MI at n=50000 in nats", 2*h(n)-h(2*n), "asymptotic", asym)


if __name__ == "__main__":
    for g in range(1, 18):
        token(g)
    for v in (.1, .5, .85):
        for n in range(1, 6):
            p = signs(n, v)
            timing(n, v)
            for frac in (.04, .29):
                e = tv(p, p[::-1])*frac
                q = clipped(p, e)
                if n <= 3:
                    assert abs(js(q)-optimize(p, e)) < 1e-7
                for N in (2, 3, 7):
                    pair_law(q, N)
                    pair_law(p, N)
    sums()
    print("PASS: 17 grids, 4092 binary inputs, 18 optimizations, 180 paired sources")

