"""Reproduce REUSE-HORIZON, including actual four-level ground measurements.

The derivative check evolves path-amplitude inner products, without taking
ratios on paths that have zero weight at zero coupling.
"""
from math import pi, sqrt, sin, cos, ceil
from itertools import product
import numpy as np

dag = lambda x: x.conj().T
phase = lambda t: np.exp(1j*t)
outer = lambda a: np.outer(a, a.conj())
signs = (-1, 1)
g, ep, em, z = np.identity(4, complex)
G = outer(g)


def basis(th, sign):
    a, b = cos(th/2), sin(th/2)
    x, y = a*ep+b*em, 1j*(b*ep-a*em)
    return np.stack((g+sign*x, sign*y+z), axis=1)/sqrt(2)


def prop(m, ell, s):
    return np.diag(phase(-s*np.array([0, m, m+1, ell])))


def matrix(th, m, s, Z, r):
    a, b = cos(th/2), sin(th/2)
    t, w = m*s, (m+1)*s
    p, q = phase(t), phase(w)
    A, D, F = a*a*p+b*b*q, b*b*p+a*a*q, sin(th)*(p-q)/(2j)
    return np.array([[1+r*A, -r*F], [r*F, Z+r*D]])/2


def test_physical():
    rng = np.random.default_rng(9155)
    maxres = 0.
    for _ in range(150):
        th, s = rng.uniform(-1., 1.), rng.uniform(-pi, pi)
        m = int(rng.integers(32, 120))
        for ell in [2*m+1, 10*m+1, int(rng.integers(200, 20000))]:
            for old, new in product(signs, repeat=2):
                ideal = matrix(th, m, s, phase(ell*s), old*new)
                actual = dag(prop(m, ell, s) @ basis(th, new)) @ basis(th, old)
                maxres = max(maxres, np.linalg.norm(actual-ideal))
                if ell == 2*m+1:
                    c = cos(th/2)**2*cos(m*s)+sin(th/2)**2*cos((m+1)*s)
                    assert np.linalg.norm(dag(actual) @ actual - np.eye(2)*(1+old*new*c)/2) < 1e-12
    assert maxres < 1e-12
    print('physical overlaps and exact Markov resonance, max residual', maxres)


def calibration(th, m, ell):
    # All outcomes, including unsuccessful return branches, of each schedule.
    def stats(alpha):
        d = m+sin(alpha/2)**2
        ans = []
        for t in (0., .91, -1.23):
            base = prop(m, ell, t/d) @ basis(alpha, 1)
            P = base @ dag(base)
            ans.append((np.eye(4)-P, P))
        ans.append((np.eye(4)-G, G))
        out = []
        for indices in product(range(4), repeat=4):
            stack = g[None, :]
            for i in indices:
                stack = np.vstack([stack @ op.T for op in ans[i]])
            out.append(np.sum(abs(stack)**2, axis=1))
        return np.array(out)
    return np.abs(stats(th)-stats(0)).sum(axis=1).max()/2


def policy(m, k, mode):
    if mode == 'return':
        assert m % 2 == 0
        n = ceil((m+1)*sqrt(k)/(8*pi))
        t = 2*pi*n/(k*(m+1))
        active = [(t/m, -2*pi*(round((i+1)*n/k)-round(i*n/k))/m) for i in range(k)]
        resid = np.array([2*pi*(i*n/k-round(i*n/k))/m for i in range(k)])
        assert .249999 <= t*sqrt(k) <= .500001
    else:
        t = pi/4 if mode == 'full' else 1/(4*sqrt(k))
        active = [(t/m, -(m+1)*t/m)]*k
        resid = np.zeros(k)
    w = (m+1)*t/m
    deriv = sin(t)*np.sum(phase(-w-resid)*cos(t)**np.arange(k))/4
    return active, deriv


def chosen(m, s, first, mode, ell=None):
    if mode in ('return', 'full'):
        ell = (2 if mode == 'return' else 10)*m+1
        return s, phase(ell*s)
    alpha = (2*m+1)*s if first else s
    if ell is None:
        return s, phase(alpha)
    s = (alpha+2*pi*round((ell*s-alpha)/(2*pi)))/ell
    return s, phase(ell*s)


def block(th, m, k, mode, ell=None):
    # Carry the product q of the first signs. Each X is the amplitude
    # cross-sum K(theta) K(0)^* acting on the first input axis.
    active, target = policy(m, k, mode)
    X = {1: np.array([1., 0j]), -1: np.zeros(2, complex)}
    states = {1: np.eye(4, dtype=complex), -1: np.zeros((4, 4), complex)}

    def step(settings, first):
        nonlocal X, states
        x, d = {q: np.zeros_like(X[q]) for q in signs}, {q: np.zeros_like(states[q]) for q in signs}
        for q in signs:
            s, Z = chosen(m, settings[q], first, mode, ell)
            for r in signs:
                K = matrix(th, m, s, Z, r)
                f = (1+r*phase(m*s))/2
                dest = q*r if first else q
                x[dest] += np.conj(f) * (K @ X[q])
                d[dest] += np.kron(K, K.conj()) @ states[q]
        X, states = x, d

    for s, u in active:
        step({q: s for q in signs}, True)
        step({q: u for q in signs}, False)
    step({1: 0., -1: pi}, False)
    return sum(states.values()), sum(X.values())[1], target


def check_derivative():
    worst = 0.
    low = 1.
    for m in (32, 76, 240):
        for mode in ('return', 'ordinary', 'full'):
            mm = m+3 if mode == 'full' else m
            for k in ([1] if mode == 'full' else [1, 2, 7, 25, 100, 401]):
                th = 1.e-5/sqrt(k)
                _, x, target = block(th, mm, k, mode)
                delta = abs(x/th - target)/sqrt(k)
                assert delta < 2.e-8, (k, mm, mode, delta)
                low = min(low, target.real/sqrt(k))
                worst = max(worst, delta)
    print('normalized derivative error, minimum real part', worst, low)
    assert low > .05


def event(m, th, sizes, mode, ell=None):
    state = np.array([1., 0., 0., 0.], complex)
    for k in sizes:
        op, _, _ = block(th, m, k, mode, ell)
        state = op @ state
    rho = state.reshape(2, 2)
    assert abs(np.trace(rho)-1.) < 3e-11
    assert np.linalg.eigvalsh(rho)[0] > -1e-13
    if mode == 'return':
        return (1-rho[0, 0].real)/2
    if mode == 'full':
        s = pi/(8*m)
        Z = phase((10*m+1)*s)
    else:
        s = pi/m
        alpha = (m+1)*s
        if ell is not None:
            s = (alpha+2*pi*round((ell*s-alpha)/(2*pi)))/ell
        Z = phase(alpha)
    K = matrix(th, m, s, Z, 1)
    p = np.trace(K @ rho @ dag(K)).real
    # Every reference path has a repeat probability between these extremes.
    probs = [(1+cos((m+sin(th/2)**2)*(s+2*j*pi)))/2 for j in (0, -1)]
    return max(p-max(probs), min(probs)-p, 0.)


def main():
    test_physical()
    check_derivative()
    for th, m, ell in ((.1, 32, 65), (.05, 32, 65), (.1, 64, 129), (.1, 32, 712301)):
        tv = calibration(th, m, ell)
        print('all 256 four-step schedules, angle / M / ell / max TV / scaled',
              th, m, ell, tv, tv*(m/th)**2)
        assert tv < 10*(th/m)**2
    for sizes in [[1]*80, [2, 7, 25, 101]*6, [100]*8]:
        S = sum(sqrt(k) for k in sizes)
        for mode in ['ordinary', 'return'] + (['full'] if sizes[0] == 1 else []):
            m = 35 if mode == 'full' else 32
            for strength in (.04, .25, 1.):
                th = strength/S
                advantage = event(m, th, sizes, mode)
                assert advantage > .0006 * strength**2, (mode, sizes[0], advantage)
                if mode == 'ordinary':
                    actual = event(m, th, sizes, mode, 500000003)
                    assert actual > .99*advantage
                else:
                    actual = advantage
                print('mode / pairs / theta*K / event gap lower / scaled',
                      mode, sum(sizes), strength, actual, actual/strength**2)


if __name__ == '__main__':
    main()

