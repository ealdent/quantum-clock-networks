"""Construct one sharp measurement on a larger stationary system."""
import numpy as np


def adj(a):
    return a.conj().T


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=3e-9, atol=3e-9)


def check(factors, expected=None, charges=(), quiet=False):
    n, d, h = factors.shape
    v = np.vstack(factors)
    x = v @ adj(v)
    close(np.trace(x), 1.)
    vectors = factors.reshape(n, d*h)
    gram = vectors @ adj(vectors)
    close(gram, np.diag(np.diag(gram)))
    psi = vectors.sum(axis=0)
    close(np.linalg.norm(psi), 1.)
    if expected is not None:
        close(psi, expected.ravel())
    c = np.zeros((n, d*h, d*h), dtype=complex)
    for i, a in enumerate(vectors):
        if np.linalg.norm(a) > 1e-10:
            c[i] = np.outer(a, a.conj())/np.vdot(a, a)
    c[0] += np.eye(d*h)-c.sum(axis=0)
    close(c, c.conj().swapaxes(1, 2))
    close(c @ c, c)
    close(c @ psi, vectors)
    state = np.outer(psi, psi.conj())
    if quiet:
        state = (c @ state @ c).sum(axis=0)
        close(c @ state, state @ c)
    packed = np.vstack(c)
    whole = packed @ state @ adj(packed)
    close(np.trace(whole.reshape(n*d, h, n*d, h), axis1=1, axis2=3), x)
    close(np.trace(state.reshape(d, h, d, h), axis1=1, axis2=3),
          x.reshape(n, d, n, d).sum(axis=(0, 2)))
    for a, b in charges:
        z = np.kron(a, np.eye(h))-np.kron(np.eye(d), b.T)
        close(z @ state, 0)
        close(z @ c, c @ z)
    return x


def experiment():
    rng = np.random.default_rng(771095)

    def basis(d):
        return np.linalg.qr(rng.normal(size=(d, d))+1j*rng.normal(size=(d, d)))[0]

    tests = 0
    for d in range(2, 6):
        phases = basis(d)
        q = np.diag(np.arange(d)**2)
        r = phases @ q @ adj(phases)
        for n in (2, 3, 4):
            # An arbitrary pure-state factor. Include a vacant label.
            y = basis(d*2).T[:n].copy()
            y[-1] = 0
            y /= np.linalg.norm(y)
            x = check(y.reshape(n, d, 2))
            # Canonical construction directly from visible data.
            vals, cols = np.linalg.eigh(x)
            root = (cols*np.sqrt(np.maximum(vals, 0))) @ adj(cols)
            close(check(root.reshape(n, d, n*d)), x)
            # Source and device must respect two noncommuting charges.
            y = basis(n).T.reshape(n, n, 1, 1)*np.eye(d)
            y = y.transpose(0, 2, 1, 3).reshape(n, d, n*d)/np.sqrt(n*d)
            check(y, charges=[(a, np.kron(np.eye(n), a)) for a in (q, r)], quiet=True)
            tests += 3
        # Many different pairs of questions, one fixed purification.
        for _ in range(5):
            p, f = (np.outer(a, a.conj()) for a in (basis(d)[0], basis(d)[0]))
            u = basis(d)
            k = [b @ u @ a for a in (p, np.eye(d)-p) for b in (f, np.eye(d)-f)]
            s = np.eye(d)/np.sqrt(d)
            x = check(np.array(k) @ s @ adj(u), s)
            close(x, np.vstack(k) @ adj(np.vstack(k))/d)
            tests += 1
    print(f"{tests} hidden reconstructions with singular inputs, noncommuting charges and fixed purifications")


if __name__ == "__main__":
    experiment()
