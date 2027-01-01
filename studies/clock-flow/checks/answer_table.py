"""Independent numerical check of the four-probe bound and the exact disk."""
from itertools import product
import numpy as np


def close(a, b):
    np.testing.assert_allclose(a, b, atol=2e-10, rtol=2e-10)


def adj(a):
    return a.conj().T


def gram(a):
    return adj(a)@a


def dot(x, y):
    return np.trace(x@y).real


def random_rows(rng, n, k):
    q, _ = np.linalg.qr(rng.normal(size=(k*n, n))+1j*rng.normal(size=(k*n, n)))
    return q.reshape(k, n, n)


def verify(rng, n):
    i = np.eye(n)
    p = gram(random_rows(rng, n, 1)[0][:n//2])
    u = 2*p-i
    branches = random_rows(rng, n, 3)
    f = sum(adj(k)@p@k for k in branches)
    w = f-u@f@u
    close(w@u, -u@w)
    h = dot(w, w)
    close(dot(w, 2*f-i), h)
    close(h, 4*np.linalg.norm(p@f-f@p)**2)
    probes = np.array([a.T/3 for a in (p, i-p, f, i-f, u@f@u, i-u@f@u)])
    close(probes.sum(axis=0), i)
    assert np.linalg.eigvalsh(probes).min() > -1e-10
    bell = i.ravel()/np.sqrt(n)
    # The table may use far more than four labels and a biased decoder.
    g = np.array([gram(a) for a in random_rows(rng, n, 13)])
    close(g.sum(axis=0), i)
    r, s = np.einsum("ij,jkl->ikl", rng.choice([-1., 1.], size=(2, len(g))), g)
    x, y = dot(u, r), dot(w, s)
    assert h*x*x+n*y*y <= n*n*h+1e-10
    seen = np.array([[np.vdot(bell, np.kron(a, b)@bell).real for b in probes] for a in (r, s)])
    close(3*n*(seen[0, 0]-seen[0, 1]), x)
    close(3*n*(seen[1, 2]-seen[1, 4]), y)
    q = gram(random_rows(rng, 3, 1)[0][:2])
    j = np.eye(3)
    d = np.kron(p, j-q.T)+np.kron(i-p, q.T)
    other = sum(gram(d@np.kron(k, j)) for k in branches)
    close(d@other-other@d, np.kron(p@f-f@p, j))


def disk():
    x = np.array([[0, 1], [1, 0]])
    z = np.diag([1, -1])
    p = (np.eye(2)+z)/2
    h = (x+z)/np.sqrt(2)
    close(adj(x)@p@x, np.eye(2)-p)
    close(2*adj(h)@p@h-np.eye(2), x)
    for theta in np.linspace(0., 2*np.pi, 73):
        a, b = np.cos(theta), np.sin(theta)
        for t in (0.37, 1., 1.0001):
            g = {(j,k): (np.eye(2)+j*t*a*z+k*t*b*x)/4 for j,k in product([-1, 1], repeat=2)}
            close(sum(g.values()), np.eye(2))
            v = np.linalg.eigvalsh(list(g.values())).min()
            close(v, (1-t)/4)
            r = sum(j*m for (j,k), m in g.items())
            s = sum(k*m for (j,k), m in g.items())
            close(r, t*a*z)
            close(s, t*b*x)
            close((dot(r, z)/2)**2+(dot(s, x)/2)**2, t*t)


if __name__ == "__main__":
    rng = np.random.default_rng(710)
    for n in range(2, 10):
        for _ in range(8):
            verify(rng, n)
    disk()
    print("64 complex four-probe tests with 13 record labels and 219 joint measurements or failed extensions")
