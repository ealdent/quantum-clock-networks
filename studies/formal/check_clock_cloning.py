"""Independent phase-cloning check for the stationary two-score curve.

Build the Choi score operators by averaging phase states, then solve
for the largest success probability within their exposed top space.
The only curve input from the clock code is the supporting slope.
"""
import numpy as np
from scipy.optimize import brentq, linprog

from check_clock_triple import parameters


def close(a, b, tol=4e-10):
    np.testing.assert_allclose(a, b, rtol=0, atol=tol)


def phase(d, theta):
    return np.exp(1j*theta*np.arange(d))/np.sqrt(d)


def averages(d):
    # The largest absolute Fourier frequency is 3(d-1). This quadrature
    # is exact for the score operators. Merely using d samples aliases.
    n = 3*d-2
    S = np.zeros((d**3, d**3), complex)
    T = np.zeros_like(S)
    for theta in 2*np.pi*np.arange(n)/n:
        u = phase(d, theta)
        P = np.outer(u, u.conj())
        B = np.kron(P.T, P)
        S += np.kron(B, np.eye(d))
        T += np.kron(B, P)
    i, j, k = np.indices((d, d, d)).reshape(3, -1)
    ell = j+k-i
    blocks = ell[:, None] == ell
    close(S*d/n, (blocks & (k[:, None] == k))/d)
    close(T*d/n, blocks/d**2)
    return S.real*d/n, T.real*d/n, ell


def top_space(d, a, scores):
    S, T, ell = scores
    factor, target_s, target_t, _ = parameters(d, a)
    slope = a*factor
    ceiling = (1+a)*factor
    optima, marginal = [], []
    for energy in np.unique(ell):
        ix = np.flatnonzero(ell == energy)
        block = np.ix_(ix, ix)
        w, U = np.linalg.eigh(T[block] + slope*S[block])
        assert w[-1] < ceiling+1e-10
        if w[-1] < ceiling-1e-10:
            continue
        assert w[-2] < ceiling-1e-6
        v = U[:, -1]
        close([v@S[block]@v, v@T[block]@v], [target_s, target_t])
        # The input partial trace is diagonal in a fixed energy block.
        R = np.zeros(d**3)
        R[ix] = v
        R = R.reshape(d, d*d)
        diagonal = (R*R).sum(axis=1)
        close(R@R.T, np.diag(diagonal))
        marginal.append(diagonal)
        optima.append(energy)
    assert optima == sorted({(d-1)//2, d//2})
    # Phase twirling removes inter-block coherences and preserves mean
    # success. Optimize all nonnegative weights, without imposing symmetry.
    result = linprog(-np.ones(len(optima)), A_ub=np.array(marginal).T,
                     b_ub=np.ones(d), method="highs")
    assert result.success
    return -result.fun/d


def filters(d, a):
    low, high = (d-1)//2, d//2
    i, j, k = np.indices((d,)*3)
    m = d-np.abs(np.arange(d)-low)
    v = 1/(1+a*(1-m/d))
    budget = 2*(v@v) - (low != high)*v[-1]**2
    optimum = 2*(m@(v*v))/(d*budget)
    operators = []
    for s in (low, high):
        A = (j+k-i == s)/(1+a*np.abs(k-s)/d)
        operators.append(A.reshape(d, d*d).T/np.sqrt(budget))
    effect = sum(A.T@A for A in operators)
    close(effect, np.diag(effect.diagonal()))
    close(effect.diagonal()[[low, high]], 1)
    assert effect.diagonal().max() <= 1+1e-12
    close(np.trace(effect)/d, optimum)
    return operators, optimum


def trial(d, a, scores):
    _, s, t, _ = parameters(d, a)
    operators, prob = filters(d, a)
    close(top_space(d, a, scores), prob)
    assert (prob < 1-1e-9) == (d > 2)
    for angle in np.arange(17)*np.sqrt(2):
        psi = phase(d, angle)
        outputs = [(A @ psi).reshape(d, d) for A in operators]
        success = sum(np.vdot(u, u).real for u in outputs)
        first = sum(np.linalg.norm(psi.conj()@u)**2 for u in outputs)
        both = sum(abs(psi.conj()@u@psi.conj())**2 for u in outputs)
        close([success, first/success, both/success], [prob, s, t])
    return prob


def main():
    for d in range(2, 9):
        scores = averages(d)
        p0 = trial(d, 0., scores)
        for a in (.125, 1., 4., 17., 64.):
            trial(d, a, scores)
        a = brentq(lambda x: parameters(d, x)[1]-.99, 0., 100.)
        p = trial(d, a, scores)
        print(f"d {d}   success at joint maximum {p0:.9f}   at S=.99   a {a:.7f}"
              f"   T {parameters(d, a)[2]:.9f}   success {p:.9f}")
        if d == 6:
            close(p0, 9/11)
            assert .9881923858 < p < .9881923859
    print("49 Choi optimum and success LP comparisons, 833 direct phase checks")


if __name__ == "__main__":
    main()
