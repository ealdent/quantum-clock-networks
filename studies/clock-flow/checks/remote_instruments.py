"""Move complete records, including their phases, to the other half of a purification."""
import numpy as np
from scipy.linalg import block_diag, null_space


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-9, atol=1e-9)


def local_factor(target, root):
    # Solve N sqrt(B) = stack((K_i sqrt(R))^*) sector by sector.
    rows = np.vstack([adj(x) for x in target])
    close(adj(rows) @ rows, root @ root)
    n = rows @ np.linalg.pinv(root)
    missing = null_space(root)
    basis = null_space(adj(rows))[:, :missing.shape[1]]
    n += basis @ adj(missing)
    close(adj(n) @ n, np.eye(root.shape[0]))
    close(n @ root, rows)
    return np.array_split(n.conj(), len(target))


def experiment():
    rng = np.random.default_rng(91255)

    def unit(n):
        return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]

    def root(d, k):
        u = unit(d)[:, :k]
        p = rng.random(k)
        return (u * np.sqrt(p/p.sum())) @ adj(u)

    trials = 0
    for d in (2, 3):
        charge = np.diag(np.repeat([1, -1], d))
        eye = np.eye(2*d)
        for start, end in ((1, d), (d, 1), (1, 1), (d, d)):
            src = [root(d, start), root(d, d)]
            dst = [root(d, end), root(d, 1)]
            r = block_diag(*src)/np.sqrt(2.)
            b = block_diag(*dst)/np.sqrt(2.)
            psi = b.ravel()
            close((np.kron(charge, eye)-np.kron(eye, charge.T)) @ psi, 0.)
            direct, local = [], []
            for _ in range(3):
                ks, ws = [], []
                for v, t in zip(src, dst):
                    units = np.eye(d*d).reshape(d*d, d, d)
                    # Reset the sector to t^2 with independent rotations of all outcomes.
                    k = np.einsum("ij,jab->iab", unit(d*d), t @ units)
                    close(sum(adj(x) @ x for x in k), np.eye(d))
                    ks.append(k)
                    ws.append(local_factor(k @ v, t))
                k = [block_diag(*pair) for pair in zip(*ks)]
                w = [block_diag(*pair) for pair in zip(*ws)]
                close(sum(adj(x) @ x for x in w), eye)
                close(sum(x @ r @ r @ adj(x) for x in k), b @ b)
                for x, y in zip(k, w):
                    close(charge.T @ y, y @ charge.T)
                    for a in (eye, block_diag(unit(d), unit(d))):
                        direct.append(a @ x @ r)
                        local.append((np.kron(a, y) @ psi).reshape(2*d, 2*d))
            x, y = np.vstack(direct), np.vstack(local)
            close(x @ adj(x), y @ adj(y))
            # Include an idle setting. Any single hidden model now misses one rate.
            p, q = r @ r, b @ b
            e = (eye+p-q)/2
            assert np.linalg.norm(p-q) > 1e-5
            close(np.trace(p @ e)-np.trace(q @ e), np.linalg.norm(p-q)**2/2)
            trials += 1
    print(f"{trials} remote reconstructions with singular sectors, full cross blocks and idle-setting gaps")


if __name__ == "__main__":
    experiment()
