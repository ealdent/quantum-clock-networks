"""Cross-check COMPARISON.md, CHOICE.md and FINITE-CLOCK.md using NumPy/SciPy."""
from math import pi, sqrt, sin, log
import numpy as np
from scipy.integrate import quad_vec
from scipy.linalg import expm, null_space
from scipy.optimize import brentq


def analytic(t):
    z = 1 / (1+1j*t)
    return np.array([[(2+2*z-2*z**2+z**3)/3, (z*z-z**3)/3],
                     [z*z-z**3, z**3]])


def raw(t, derivative=0):
    # Evaluate the moment integral directly with both legs and the ground atom.
    def integrand(x):
        vec = np.array([2-x, x])
        return np.outer(vec, vec) * x**derivative * np.exp(-(1+1j*t)*x)
    result, err = quad_vec(integrand, 0, np.inf, epsabs=3e-13, epsrel=1e-13)
    assert err < 2e-11
    if derivative == 0:
        result[0, 0] += 4
    return result


G = raw(0)
assert np.allclose(G, np.diag([6., 2.]), atol=5e-14, rtol=0)
H = np.linalg.solve(G, raw(0, 1))
assert np.allclose(H, [[1/3, -1/3], [-1, 3]], atol=5e-14, rtol=0)
g = np.array([2., 0.])
assert abs(g @ np.linalg.solve(G, g) - 2/3) < 1e-14
t_star = 3*pi / (2*sqrt(19))
error = 0.
for t in np.r_[np.linspace(-6, 6, 49), t_star]:
    k = np.linalg.solve(G, raw(t))
    exact = expm(-1j*t*H)
    expected = 3/19*sin(sqrt(19)*t/3)**2
    error = max(error, abs(expected-abs(exact[1, 0])**2/3),
                np.max(abs(k-analytic(t))),
                abs(abs(np.linalg.det(k))**2-(4*t**2+9)/(9*(1+t**2)**4)))
assert error < 8e-13
print("Continuous quadrature, exponentials, returns, max error", error)

def comparison(t):
    return np.linalg.solve(G, raw(t))

loops = [comparison(t) @ comparison(-t) for t in [1., -1.]]
triple = np.linalg.det(comparison(1)@comparison(1)@comparison(-2))
assert abs(triple - (-19/90000-203j/33750)) < 1e-14
system = np.vstack([np.kron(np.eye(2), a)-np.kron(a.T, np.eye(2)) for a in loops])
sv = np.linalg.svd(system, compute_uv=False)
assert sv[-2] > .05 and sv[-1] < 1e-13
print("Plane triple, commutant singular values", triple, sv)

print("Backward projection chain at first maximum. Steps, all pass, joint signal, matrix error")
target = expm(-1j*t_star*H)
last = 1e4
for steps in [1, 4, 16, 64, 256, 1024, 4096, 16384, 65536]:
    p = np.linalg.matrix_power(comparison(t_star/steps), steps)
    ok = np.vdot(p[:, 0], G@p[:, 0]).real/6
    prob = abs(p[1, 0])**2/3
    err = np.linalg.norm(p-target)
    assert 0 < prob <= ok < 1.000000001 and err < last
    last = err
    print(steps, *(f"{y:.10g}" for y in (ok, prob, err)))
assert abs(prob-3/19) < 3e-5 and abs(1-ok) < 4e-5


def small(n, h):
    """Construct the entire symmetric yes subspace, without frequency formulas."""
    mu = np.r_[1., np.full(n, h)]
    sums = np.add.outer(np.arange(n+1), np.arange(n+1)).ravel()
    rows = np.sqrt(np.kron(mu, mu))[:, None] * np.eye(2*n+1)[sums]
    rows /= np.linalg.norm(rows, axis=0)
    p = rows @ rows.T
    eye = np.eye(n+1)
    assert np.max(abs(p@p-p)) < 2e-14
    d = np.trace(p.reshape((n+1,)*4), axis1=1, axis2=3)
    diag = np.array([sum(mu[j]*mu[k]/np.convolve(mu,mu)[j+k] for k in range(n+1))
                     for j in range(n+1)])
    assert np.max(abs(d-np.diag(diag))) < 3e-14
    assert np.argmax(diag) == 0 and diag[0] > np.max(diag[1:]) + 1e-6

    def plane(f):
        return null_space((np.eye(len(p)) - p) @
                          (np.kron(f[:, None], eye)+np.kron(eye, f[:, None])),
                          rcond=2e-12)
    assert plane(eye[:, 0]).shape[1] == 2
    assert plane(eye[:, -1]).shape[1] == 2
    for angle in [.0, .23, 2.1]:
        decay = brentq(lambda r: h*sum(r**(2*j) for j in range(1,n+1))-1., .01, 8.)
        f = np.sqrt(mu)*(decay*np.exp(-1j*angle))**np.arange(n+1)
        assert abs(abs(f[0])**2/np.vdot(f, f)-.5) < 2e-12
        assert np.max(abs(p @ np.kron(f, f)-np.kron(f, f))) < 1e-14
        w = plane(f)
        assert w.shape == (n+1, 2)
        v = f*np.arange(n+1)
        assert np.linalg.norm(w @ (w.conj().T@v)-v) < 2e-13
        a, b = abs(w.conj().T @ eye[:, 0])**2, w.conj().T @ (np.arange(n+1)[:,None]*w)
        state = w.conj().T @ eye[:, 0]
        state /= np.linalg.norm(state)
        assert .5 < a.sum() < 1 and abs(np.vdot(state,expm(-.37j*b)@state)) < 1-1e-7
    return diag[0]-max(diag[1:])


def discrete(n, step):
    """Use the finite rays directly. Set h by the equal-weight requirement."""
    e = np.arange(n+1)*step
    h = 1/np.exp(-e[1:]).sum()
    assert h < 1
    f = np.exp(-e/2)*sqrt(h)
    f[0] = 1.
    v = e*f
    q = f - (f@v)/(v@v)*v
    u = np.column_stack((q/np.linalg.norm(q), v/np.linalg.norm(v)))
    assert np.linalg.norm(u.T @ u-np.eye(2)) < 1e-13
    energy = u.T @ (e[:, None]*u)
    yes = u[0, 0]**2
    signal = abs(expm(-1j*t_star*energy)[1, 0])**2
    direct = u.T @ (np.exp(-1j*t_star*e[:,None])*u)
    limit = np.diag([sqrt(3), 1]) @ analytic(t_star) @ np.diag([1/sqrt(3),1])
    return h, yes, signal, np.linalg.norm(direct-limit)


gaps = [small(n,h) for n in [3,4,6,10,13] for h in [.1,.4,.9,.99]]
print("Full finite projections checked, min partial-trace gap", len(gaps), min(gaps))
print("Finite to continuous. N, spacing, h, single yes, first maximum at continuum date, transfer error")
for power in [2,4,6,8,10,12,14]:
    n = (2**power)*power*2
    h, yes, prob, err = discrete(n, 2.**(-power))
    print(n, 2.**(-power), *(f"{y:.10g}" for y in (h, yes, prob, err)))
assert abs(yes-2/3) < 4e-5 and abs(prob-3/19) < 4e-5 and err < 1e-4

# Extra single-copy observable and the sign picked up after one cycle in CHOICE.md.
a, b, c = np.eye(3)
v = np.column_stack((b, (a+c)/sqrt(2)))
state = v.T @ ((a+b)/sqrt(2))
state /= np.linalg.norm(state)
assert np.allclose(state,[sqrt(2/3),1/sqrt(3)])
q = v.T @ np.diag([0,0,1]) @ v
assert np.allclose(expm(-2j*pi*q)@state,[sqrt(2/3),-1/sqrt(3)])
print("Three-state one-copy exception verified")

