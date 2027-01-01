"""Retain both clocks as well as the command and the two answers."""
import numpy as np


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-10, rtol=2e-10)


def experiment():
    eye = np.eye(4)
    u = np.diag([1., 1., -1., -1.])
    charge = np.kron(np.eye(8), np.diag([0., -1., 1., 0.]))
    p = (eye + eye[[3, 1, 2, 0]])/2
    bits = [eye-p, p]
    seeds = [np.outer(v, v) for v in eye[[0, 3]]]
    mixture = sum(seeds)/2
    v = np.vstack([b @ w @ a for w in (u, eye) for a in bits for b in bits])/np.sqrt(2.)

    def decoder(z):
        return np.vstack([z*b if i != j else 0*b
                          for i in range(2) for j, b in enumerate(bits)]
                         + [b if i == j else 0*b
                            for i in range(2) for j, b in enumerate(bits)])/np.sqrt(2.)

    d = [decoder(1.), decoder(-1.)]
    close(adj(d[0]) @ d[1], 0.)
    x = v @ mixture @ adj(v)
    part = [[w @ r @ adj(w) for w in d] for r in seeds]
    close(x, (part[0][0]+part[1][1])/2)
    close(charge @ x, 0.)
    for i, w in enumerate(d):
        close(adj(w) @ w, eye)
        close(adj(w) @ x @ w, seeds[i]/2)
    test = part[0][0]+part[1][1]
    close(test @ test, test)
    close(adj(test), test)
    close(test @ charge, charge @ test)
    for a in range(2):
        for b in range(2):
            close(np.trace(test @ part[a][b]), float(a == b))

    for p in np.linspace(0., 1., 11):
        for q in np.linspace(0., 1., 11):
            y = ((1-p)*part[0][0]+p*part[0][1]+(1-q)*part[1][1]+q*part[1][0])/2
            close(charge @ y, 0.)
            close(np.trace(test @ y), 1-(p+q)/2)
            # The notebook alone loses the piece distinguishing sign and energy.
            book = np.einsum("aibi->ab", y.reshape(8, 4, 8, 4))
            close(2*book[:4, 4:].sum(), q-p)
            delta = np.einsum("aibi->ab", (x-y).reshape(8, 4, 8, 4))
            assert (np.linalg.norm(delta) < 1e-10) == (abs(p-q) < 1e-12)
    print("Four orthogonal joint outputs, exact source inversion and 121 sign-error laws")


if __name__ == "__main__":
    experiment()
