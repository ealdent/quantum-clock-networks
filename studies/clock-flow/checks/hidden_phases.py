"""Check coherent source splittings on occupied space and the exact projection error."""
import numpy as np
from scipy.linalg import block_diag


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, atol=3e-10, rtol=3e-10)


def experiment():
    rng = np.random.default_rng(98107)

    def unit(d):
        return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]

    def split(u, n):
        return [p @ adj(p) for p in np.array_split(u, n, axis=1)]

    cases = 0
    for d in (4, 5, 6):
        for k in (1, d-2, d):
            v = unit(d)
            prob = rng.random(k)
            prob /= prob.sum()
            w = np.array([p*np.outer(a, a.conj()) for p, a in zip(prob, v.T)])
            r = w.sum(axis=0)
            phases = np.exp(1j*rng.uniform(0., 6., (3, k)))
            ops = []
            for z in phases:
                m = np.diag(z)
                if k < d:
                    m = block_diag(m, unit(d-k))
                ops.append(v @ m @ adj(v))
            u, t = ops[:2]
            close((u @ t-t @ u) @ r, 0.)
            if d-k >= 2:
                assert np.linalg.norm(u @ t-t @ u) > 1e-5
            # Compare the entire coherent family, not just each command separately.
            b = [np.vstack(split(unit(d), 3)) for _ in ops]
            actual = np.vstack([a @ g for a, g in zip(b, ops)])/np.sqrt(len(ops))
            exact = np.zeros((9*d, 9*d), complex)
            for h, x in enumerate(w):
                alt = np.vstack([phases[s, h]*a for s, a in enumerate(b)])/np.sqrt(len(ops))
                exact += alt @ x @ adj(alt)
            close(exact, actual @ r @ adj(actual))
            # Perturb every assigned phase and compare with the projection law.
            z = np.exp(1j*rng.uniform(0., 6., k))
            opposite = np.vstack([-b[0] @ u, b[1]])/np.sqrt(2.)
            test = opposite @ adj(opposite)
            close(test @ test, test)
            for x, a in zip(w, z):
                alt = np.vstack([b[0]*a, b[1]])/np.sqrt(2.)
                e = u-a*np.eye(d)
                close(np.trace(test @ alt @ x @ adj(alt)), np.trace(e @ x @ adj(e))/4)
            cases += 1
    z, x = np.diag([1., -1.]), np.array([[0., 1.], [1., 0.]])
    close((x @ z-z @ x)/2, x @ z)
    assert np.linalg.norm(x @ z-z @ x) > 2.
    print(f"{cases} arbitrary-phase families, including noncommuting unused blocks, and clock obstruction")


if __name__ == "__main__":
    experiment()
