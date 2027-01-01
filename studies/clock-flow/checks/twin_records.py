"""Full final displays compared with one question and the opposite label."""
from itertools import product
import numpy as np


def adj(x):
    return x.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, atol=3e-10, rtol=3e-10)


def archive(ops, r):
    s = np.vstack(ops)
    close(adj(s) @ s, np.eye(len(r)))
    return s @ r @ adj(s)


def reports(p, u, r, insert):
    n = len(p)
    bits = [np.eye(n)-p, p]
    labels = list(product(range(2), repeat=2))
    dynamic = [bits[b] @ (u if insert else np.eye(n)) @ bits[a] for a, b in labels]
    static = [bits[b] if (a != b) == insert else 0*p for a, b in labels]
    mismatch = sum(np.trace(d @ r @ adj(d)).real for (a, b), d in zip(labels, dynamic) if a != b)
    return archive(dynamic, r), archive(static, r), mismatch


def experiment():
    for r in [np.diag([1., 0., 0., 0.]), np.diag([0.5, 0., 0., 0.5])]:
        p = (np.eye(4)+np.eye(4)[[3, 1, 2, 0]])/2
        u = np.diag([1, 1, -1, -1])
        for insert in (False, True):
            a, b, m = reports(p, u, r, insert)
            close(a, b)
            close(m, int(insert))
    n = 0
    for t in np.linspace(0., np.pi/2, 101):
        u = np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])
        a, b, m = reports(np.diag([1., 0.]), u, np.eye(2)/2, True)
        dist = np.abs(np.linalg.eigvalsh(a-b)).sum()/2
        close(dist, abs(np.cos(t)))
        close(dist**2, 1-m)
        n += 1
    rng = np.random.default_rng(90210)
    for d in range(1, 6):
        for _ in range(8):
            q = np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]
            # Fully off-diagonal unitary. Even a noncommuting source is allowed
            # when using the proposed output as the static input.
            z = np.zeros_like(q)
            u = np.block([[z, q], [adj(q), z]])
            p = np.diag([1.]*d+[0.]*d)
            x = rng.normal(size=(2*d, 2*d))+1j*rng.normal(size=(2*d, 2*d))
            r = x @ adj(x)/np.linalg.norm(x)**2
            a, _, m = reports(p, u, r, True)
            _, b, _ = reports(p, u, u @ r @ adj(u), True)
            close(a, b)
            close(m, 1)
    print(f"4 exact clock cases, 40 rotated sources and {n} qubit distances attaining the bound")


if __name__ == "__main__":
    experiment()
