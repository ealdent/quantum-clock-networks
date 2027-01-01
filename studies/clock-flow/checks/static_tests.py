"""Tight examples for the number of binary tests and a neutral-qubit alternative."""
import numpy as np


def adj(x):
    return x.conj().swapaxes(-1, -2)


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=3e-10, atol=3e-10)


def projections(n):
    # d^2 independent projectors, made into a tight frame before normalizing.
    eye = np.eye(n)
    a = np.stack([eye[i] if i == j else
                  (eye[i]+(1 if i < j else 1j)*eye[j])/np.sqrt(2)
                  for i in range(n) for j in range(n)], axis=1)
    s, v = np.linalg.eigh(a @ adj(a))
    u = v @ np.diag(1/np.sqrt(s)) @ adj(v) @ a
    w = np.linalg.norm(u, axis=0)**2
    p = np.einsum('ia,ja,a->aij', u, u.conj(), 1/w)
    close(p @ p, p)
    close(np.einsum('a,aij->ij', w, p), eye)
    return w, p


def test(n):
    w, p = projections(n)
    m = n*n
    # Dual operators D_i obey tr(D_i P_j)=delta_ij and tr(D_i)=w_i.
    g = np.einsum('aij,bji->ab', p, p)
    dual = np.linalg.solve(g, p.reshape(m, m)).reshape(m, n, n)
    close(np.einsum('aij,bji->ab', dual, p), np.eye(m))
    close(np.trace(dual, axis1=1, axis2=2), w)
    perturb = np.eye(n) - n*dual/w[:, None, None]
    step = .4/(n*np.max(np.abs(np.linalg.eigvalsh(perturb))))
    rho = np.eye(n)/n + step*perturb
    close(np.trace(rho, axis1=1, axis2=2), 1)
    close(rho, adj(rho))
    assert np.linalg.eigvalsh(rho).min() > 0.

    # Omit any one test. The remaining reports fit with zero residual.
    target = 1/n + step
    y = np.einsum('aij,bji->ab', rho, p)
    close(y[~np.eye(m, dtype=bool)], target)
    # With all tests, the weighted question has fixed expectation 1/n.
    # The mixed state attains this lower bound on the worst residual.
    close(w.sum(), n)
    close(y @ (w/n), 1/n)
    close(np.einsum('aij,ji->a', p, np.eye(n)/n), target-step)
    assert step > 1e-10


def experiment():
    for n in range(2, 9):
        test(n)
    for p in np.linspace(0., 1., 101):
        v = np.sqrt([p, 1-p])
        effect = np.outer(v, v)
        close(effect @ effect, effect)
        close(effect[0, 0], p)
    print("Dimensions 2 to 8, every single deletion, exact weighted bound and 101 qubit rates")


if __name__ == "__main__":
    experiment()
