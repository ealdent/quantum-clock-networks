"""Two coexisting records. Compare the row test with direct Born probabilities."""
from itertools import combinations, product

import numpy as np
from scipy.optimize import linprog


def close(x, y):
    assert np.linalg.norm(x-y) < 5e-8


def dagger(x):
    return x.conj().T


def project(x):
    return np.outer(x, x.conj())


def edges(p, e):
    return np.outer(p, e)-np.outer(e, p)


def limit(p, A):
    """Maximize the common nonnegative calibration, fixing g[0]=0."""
    n = len(p)
    pairs = list(combinations(range(n), 2))
    eye = np.eye(n+len(pairs))
    budget = np.zeros((n, len(eye)))
    bounds = []
    for v, (i, j) in enumerate(pairs):
        col = eye[n+v]
        budget[i] += col
        budget[j] += col
        z = A[i, j]*eye[0]
        for k, sign in ((i, 1), (j, -1)):
            if k:
                z += sign*eye[k]
        bounds.extend([z-col, -z-col])
    result = linprog(-eye[0], A_ub=np.vstack([bounds, budget]),
                     b_ub=np.r_[np.zeros(len(bounds)), 2*p],
                     bounds=(None, None), method="highs")
    assert result.success
    tau = result.x[0]
    g = np.r_[0., result.x[1:n]]
    return tau, tau*A+g[:, None]-g


def state(p, R):
    n = len(p)
    pop = abs(R)/2
    np.fill_diagonal(pop, p-pop.sum(axis=1))
    W = np.diag(pop.ravel()).astype(complex).reshape((n,)*4)
    for i in range(n):
        for j in range(n):
            W[i, j, j, i] += .5j*R[i, j]
    return W.reshape(n*n, n*n)


def skew(W, x, y):
    return np.trace(W@(np.kron(x, y)-np.kron(y, x))).real


def check(p, e, rng):
    n = len(p)
    tau, R = limit(p, edges(p, e))
    if n == 3:
        delta = p@(np.roll(e, -1)-np.roll(e, 1))
        close(tau*abs(delta), min(1., 2*(1-p.max())))
    if (p == 0).sum() > 1 and np.ptp(e[p == 0]) > 1e-8:
        close(tau, 0.)
    W = state(p, R)
    rho, H = np.diag(p), np.diag(e)
    close(W, dagger(W))
    assert np.linalg.eigvalsh(W)[0] > -1e-8
    for axis in (0, 1):
        close(np.trace(W.reshape((n,)*4), axis1=axis, axis2=axis+2), rho)
    Hsum = np.kron(H, np.eye(n))+np.kron(np.eye(n), H)
    close(Hsum@W, W@Hsum)
    for _ in range(5):
        U = np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]
        for i, j in combinations(range(n), 2):
            x, y = project(U[:, i]), project(U[:, j])
            close(skew(W, x, y), 2*tau*np.trace(x@H@y@rho).imag)
        cut = n//2
        X = U[:, :cut]@dagger(U[:, :cut])
        Y = U[:, cut:]@dagger(U[:, cut:])
        close(skew(W, X, Y), 0.)
    return W


def twirl(rng):
    # Unrelated coherences are present. Only enforce equal diagonal masses.
    z = rng.normal(size=(9, 9))+1j*rng.normal(size=(9, 9))
    z /= np.linalg.norm(z, axis=1)[:, None]
    W = z@dagger(z)/9
    Z = W.reshape((3,)*4)
    A = 2*np.array([[Z[i, j, j, i].imag for j in range(3)] for i in range(3)])
    U = np.linalg.qr(rng.normal(size=(3, 3))+1j*rng.normal(size=(3, 3)))[0]
    x, y = map(project, U.T[:2])
    samples = []
    for k in product(range(4), repeat=3):
        D = np.diag(1j**np.array(k))
        samples.append(skew(W, D@x@dagger(D), D@y@dagger(D)))
    assert np.ptp(samples) > 1e-5
    close(np.mean(samples), (A*(x*y.T).imag).sum())


if __name__ == "__main__":
    rng = np.random.default_rng(70893)
    for size in (3, 4, 5, 7):
        for d in range(15):
            prob = rng.uniform(.03, 1., size)
            prob[:d % 3] = 0
            energy = rng.normal(size=size)
            if size >= 4 and d % 6 == 2:
                energy[:2] = 0.
            check(prob/prob.sum(), energy, rng)
    for _ in range(5):
        twirl(rng)
    p0, E0 = np.array([4, 7, 9])/20, np.array([0, -1, 5])
    optimal = check(p0, E0, rng)
    close(np.diag(optimal), [0, .05, .15, .05, 0, .3, .15, .3, 0])
    partial = optimal.reshape((3,)*4).transpose(0, 3, 2, 1).reshape(9, 9)
    assert np.linalg.eigvalsh(partial)[0] < -.3
    print("61 maximal joint states, 5 full phase averages, 1 entangled boundary example")
