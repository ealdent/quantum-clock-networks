"""Stationary repeat tests, coherent sums and dark sectors, including singular sources."""
import numpy as np
from scipy.linalg import block_diag, null_space


def adj(a):
    return a.conj().T


def close(x, y):
    np.testing.assert_allclose(x, y, atol=3e-10, rtol=3e-10)


def unitary(rng, n):
    return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]


def act(a, r):
    return a @ r @ adj(a)


def commutant(h):
    i = np.eye(len(h[0]))
    eq = np.vstack([np.kron(x, i)-np.kron(i, x.T) for x in h])
    return [b.reshape(i.shape) for b in null_space(eq, rcond=1e-11).T]


def compare(p, z, r):
    eye = np.eye(len(r))
    q = adj(z) @ p @ z
    d = (p-q) @ (p-q)
    joint = np.array([[np.trace(b @ act(z @ a, r)) for b in (p, eye-p)] for a in (p, eye-p)])
    close(joint.sum(), 1)
    close(joint[0, 1]+joint[1, 0], np.trace(r @ d))
    diff = p @ z-z @ p
    close(d, adj(diff) @ diff)
    close(d @ p, p @ d)
    close(d @ q, q @ d)
    close(d+(eye-p-q) @ (eye-p-q), eye)
    return (joint[0, 1]+joint[1, 0]).real


def test():
    rng = np.random.default_rng(180)
    i = np.eye(2)
    x = np.array([[0, 1], [1, 0]])
    z = np.diag([1, -1])
    h = [np.kron(x, np.eye(5)), np.kron(z, np.eye(5)), np.kron(i, np.diag([0, 0, 1, 1, 1]))]
    basis = commutant(h)
    assert len(basis) == 13
    n, invisible, dark = 0, 0, 0
    for j in range(64):
        support = [1, 2, 3, 5][(j//4) % 4]
        r = np.kron(i/2, np.diag([1/support]*support + [0]*(5-support)))
        def local():
            return np.kron(i, block_diag(unitary(rng, 2), unitary(rng, 3)))
        v = local()
        w = (np.exp(0.17j)*i, z, i, unitary(rng, 2))[j % 4]
        t = np.exp(-0.3j)*np.eye(3) if j % 4 <= 1 else unitary(rng, 3)
        u = v @ np.kron(i, block_diag(w, t))
        relative = adj(v) @ u
        invisible_here = max(np.linalg.norm((a@relative-relative@a)@r) for a in basis) < 1e-8
        assert invisible_here == (j % 4 == 0 or (j % 4 == 2 and support <= 2))
        invisible += invisible_here
        dark += invisible_here and j % 4 == 2
        scores = []
        for _ in range(9):
            p = act(local(), np.kron(i, np.diag([1, 0, 1, 0, 0])))
            scores.append(compare(p, relative, r))
            close(compare(p, adj(v) @ v, r), 0)
        assert (max(scores) < 1e-9) == invisible_here
        for k in [1, 2, 5]:
            # Sum products before squaring. Different paths have different controls.
            paths = [[local() for _ in range(k+1)] for _ in range(5)]
            def expr(a, path):
                f = path[0]
                for b in path[1:]:
                    f = f @ a @ b
                return f
            def column(a):
                return np.vstack([sum(expr(a, path) for path in paths[:3]), expr(a, paths[-1])])
            if invisible_here:
                close(act(column(u), r), act(column(v), r))
            n += 1
        # Opting out coherently compares a phase even if ordinary circuits cannot.
        minus, plus = (u-v)/2, (u+v)/2
        close(adj(minus) @ minus+adj(plus) @ plus, np.eye(len(r)))
        if j % 4 == 0:
            assert np.trace(act(minus, r)).real > 1e-4
    print(f"{n} comparisons, {invisible} invisible pairs including {dark} with noncentral dark block")


if __name__ == "__main__":
    test()
