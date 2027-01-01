"""Test full common-source fits and a sharp witness confined to the notebook."""
import numpy as np


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-10, rtol=2e-10)


def chance(k, t, state):
    n, d, _ = k.shape
    answers = np.vstack([*k, *t])/np.sqrt(2.)
    x = answers @ state @ adj(answers)
    record = np.einsum("aibi->ab", x.reshape(2*n, d, 2*n, d))
    f = np.repeat([1., -1.], n)/np.sqrt(2*n)
    test = np.outer(f, f)
    close(test @ test, test)
    score = np.trace(record @ test)
    delta = k.sum(axis=0)-t.sum(axis=0)
    close(score, np.trace(delta @ state @ adj(delta))/(4*n))
    return score


def experiment():
    rng = np.random.default_rng(4702)

    def unit(d):
        return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]

    def pvm(d, n):
        return np.array([u @ adj(u) for u in np.array_split(unit(d), n, axis=1)])

    cases = 0
    for d in (2, 3, 5):
        for rank in (1, d):
            v = unit(d)
            root = v[:, :rank] @ adj(v[:, :rank])/np.sqrt(rank)
            r = root @ root
            u = unit(d)
            for n in (2, d+1):
                all_branches, recovered = [], []
                psi = (u @ root).ravel()
                for _ in range(3):
                    # Totals can disagree extensively away from occupied columns.
                    change = v.copy()
                    change[:, rank:] *= np.exp(1j*rng.uniform(0, 6, d-rank))
                    k = pvm(d, n) @ u @ change @ adj(v)
                    rows = k @ root
                    close(rows.sum(axis=0), u @ root)
                    c = np.zeros((n, d*d, d*d), dtype=complex)
                    for i, row in enumerate(rows):
                        if np.linalg.norm(row) > 1e-10:
                            c[i] = np.outer(row.ravel(), row.ravel().conj())/np.vdot(row, row)
                    c[0] += np.eye(d*d)-c.sum(axis=0)
                    close(c @ c, c)
                    all_branches.append(k)
                    recovered.extend((c @ psi).reshape(n, d, d))
                f = np.vstack([x @ root for group in all_branches for x in group])
                g = np.vstack(recovered)
                close(f @ adj(f), g @ adj(g))
                close(chance(*all_branches[:2], r), 0.)
                close(chance(all_branches[0], -all_branches[1], r), 1/n)
                unrelated = pvm(d, n) @ unit(d)
                assert chance(all_branches[0], unrelated, r).real > 1e-8
                close(chance(pvm(d, n), pvm(d, n), r), 0.)
                cases += 1
    # Restrict the clock example to its two-dimensional zero sector.
    p = np.ones((2, 2))/2
    q = [p, np.eye(2)-p]
    k, t = (np.array([b @ u @ a for a in q for b in q])
            for u in (np.diag([1., -1.]), np.eye(2)))
    close(chance(k, t, np.eye(2)/2), 1/8)
    close(chance(k, t, np.diag([1., 0.])), 0.)
    print(f"{cases} three-command reconstructions, calibrated phase tests and clock rates 1/8 and 0")


if __name__ == "__main__":
    experiment()
