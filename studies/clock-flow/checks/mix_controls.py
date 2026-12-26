"""Exact synthesis using only coordinate phases and fixed mixing matrices."""
import numpy as np


def adj(U):
    return U.conj().T


def close(x, y):
    assert np.linalg.norm(x-y) < 2e-7


def randU(rng, n):
    return np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]


def phase(x):
    assert abs(x) < 1+1e-8
    return x+1j*np.sqrt(max(0., 1-x*x))


def mask(n, j, z):
    D = np.eye(n, dtype=complex)
    D[j, j] = z
    return D


def turn(U, k, z):
    return U@mask(len(U), k, z)@adj(U)


def pair(U, k, a, b):
    # Retain a and b in column k, while eliminating all other support.
    assert a != b and abs(U[a, k]*U[b, k]) > 1e-8
    n = len(U)
    V = turn(U, k, 1j)
    assert abs(V[a, a])**2 >= .5-1e-9
    for i in range(n):
        if i in (a, b):
            continue
        p = abs(V[i, a])**2
        assert p <= .5+1e-8
        z = phase((1-2*p)/(2*(1-p)))
        V = turn(V, a, z.conjugate())@mask(n, i, z)@V
        close(V[i, a], 0.)
    # Double the smaller weight until it reaches exactly 1/2.
    p = abs(V[b, a])**2
    for _ in range(45):
        assert 0 < p <= .5+1e-7
        t = min(.5, 2*p)
        z = phase(1-t/(2*p*(1-p)))
        V = turn(V, a, z)
        p = abs(V[b, a])**2
        close(p, t)
        if t == .5:
            break
    close([abs(V[a, a])**2, p]-np.array([.5, .5]), 0.)
    return V


def steer(V, a, b, x, y):
    W = turn(V, a, phase(1-2*abs(y)**2))
    for i, target in [(a, x), (b, y)]:
        if abs(target) > 1e-10:
            q = target/W[i, a]
            W = mask(len(W), i, q/abs(q))@W
    close(W[:, a], x*np.eye(len(W))[a]+y*np.eye(len(W))[b])
    for i in set(range(len(W)))-{a, b}:
        close(W[:, i], np.eye(len(W))[i])
    return W


def components(devices):
    """Least partition carried to blocks by all devices and their inverses."""
    n = len(devices[0])
    S = np.eye(n, dtype=bool)
    while True:
        D = S.copy()
        for U in devices:
            M = abs(U) > 1e-10
            D |= M@S@M.T
            D |= M.T@S@M
        # Transitivity. All relations contain the diagonal.
        for i in range(n):
            D |= D[:, i, None] & D[None, i, :]
        if np.array_equal(S, D):
            return S
        S = D


def switched(U):
    I = np.eye(len(U))
    H = np.eye(2)+(1j-1)*np.ones((2, 2))/2
    close(adj(H)@H, np.eye(2))
    return [np.kron(H, I), np.block([[I, 0*I], [0*I, U]])]


def sparse_examples(rng):
    HD = np.array([[1., 1.], [1., -1.]])/np.sqrt(2)
    Z = np.zeros((2, 2))
    W = np.block([[Z, HD], [HD, Z]])
    Q = np.array([[1, 1, 0, 0], [1, 1, 0, 0],
                  [0, 0, 1, 1], [0, 0, 1, 1]], dtype=bool)
    assert np.array_equal(components([W]), Q)
    assert components(switched(W)).all()
    V = (np.eye(4)+W)/2 + 1j*(np.eye(4)-W)/2
    close(V@V, W)
    assert components([V]).all()
    for n in range(2, 8):
        U = np.roll(np.eye(n), 1, axis=0)
        assert np.array_equal(components([U]), np.eye(n, dtype=bool))
        assert components(switched(U)).all()
        for _ in range(3):
            A = randU(rng, n)
            R = np.eye(n)-2*np.outer(A[:, 0], A[:, 0].conj())
            assert components([R]).all()
        P = np.eye(n, dtype=complex)
        P[:2, :2] = HD
        assert components([P, U]).all()
        if n >= 4:
            assert not components(switched(P)).all()


def synthesize(V, target):
    # A full-support column of V gives a balanced pair for each elimination.
    n = len(V)
    U = target.copy()
    W = np.eye(n, dtype=complex)
    for i in range(n):
        for j in range(i+1, n):
            if abs(U[j, i]) < 1e-10:
                continue
            s = np.hypot(abs(U[i, i]), abs(U[j, i]))
            k = np.argmax(abs(V[i, :]*V[j, :]))
            G = adj(steer(pair(V, k, i, j), i, j, U[i, i]/s, U[j, i]/s))
            U, W = G@U, G@W
            close(U[j, i], 0.)
        G = mask(n, i, U[i, i].conjugate()/abs(U[i, i]))
        U, W = G@U, G@W
        close(U[:, i], np.eye(n)[i])
    close(W@target, np.eye(n))
    close(adj(W), target)


if __name__ == "__main__":
    rng = np.random.default_rng(62822)
    sparse_examples(rng)
    for n in range(2, 7):
        for _ in range(5):
            U = randU(rng, n)
            a, b = rng.permutation(n)[:2]
            x, y = randU(rng, 2)[:, 0]
            steer(pair(U, 0, a, b), a, b, x, y)
            synthesize(U, randU(rng, n))
    print("25 complete unitary syntheses, 25 directed pairs and sparse switch checks")
