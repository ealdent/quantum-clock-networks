"""Compare two contacts with independent local questions on a fixed source."""
import numpy as np


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=2e-10, atol=2e-10)


def experiment():
    rng = np.random.default_rng(220424)

    def unit(d):
        return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]

    def split(u, n):
        return [p @ adj(p) for p in np.array_split(u, n, axis=1)]

    cases = 0
    for d in (2, 3, 4):
        eye = np.eye(2*d)
        a = np.diag(np.repeat([1, -1], d))
        charge = np.kron(a, eye)-np.kron(eye, a.T)

        def local():
            b, c = unit(d), unit(d)
            return np.block([[b, 0*b], [0*c, c]])

        for p in (0., .25, .5, 1.):
            root = np.diag(np.sqrt(np.repeat([p, 1-p], d)/d))
            u = local()
            psi = (u @ root).ravel()
            close(charge @ psi, 0.)
            close(np.vdot(psi, psi), 1.)
            first = [split(local(), d+1) for _ in range(3)]
            last = [split(local(), 3) for _ in range(2)]
            visible, both, fixed = [], [], []
            for questions in first:
                for answers in last:
                    for x in questions:
                        for y in answers:
                            joint = np.kron(y, x.T)
                            close(charge @ joint, joint @ charge)
                            visible.append(y @ u @ x @ root)
                            both.append((joint @ psi).reshape(2*d, 2*d))
                            moved = np.kron(y, (u @ x @ adj(u)).T)
                            fixed.append((moved @ root.ravel()).reshape(2*d, 2*d))
            # Full matrices include all off-diagonal entries across settings.
            v = np.vstack(visible)
            for rows in (both, fixed):
                m = np.vstack(rows)
                close(m @ adj(m), v @ adj(v))
            cases += 1

        # Free choices of basis, a singular source, and a generic final reading.
        u = unit(2*d)
        first = split(unit(2*d), 2)
        last = split(unit(2*d), 3)
        r = np.diag([1.] + [0.]*(2*d-1))
        cross = first[0] @ r @ first[1]
        assert np.linalg.norm(cross) > 1e-4
        recovered = sum(y @ u @ cross @ adj(u) @ z for y in last for z in last)
        close(adj(u) @ recovered @ u, cross)
        assert np.linalg.norm(sum(x @ r @ x for x in first) - r) > 1e-4

    # Matching all three axes needs care with the orientation of the first lab.
    y = np.array([[0, -1j], [1j, 0]])
    bell = np.eye(2).ravel()/np.sqrt(2.)
    close(np.kron(y, y.T) @ bell, bell)
    close(np.kron(y, y) @ bell, -bell)
    print(f"{cases} common sources across six pairs of settings, three obstructions and an axis check")


if __name__ == "__main__":
    experiment()
