"""Compare a protected logical start with the absence of a preferred phase."""
import numpy as np


def adj(A):
    return A.conj().T


def close(a, b):
    assert np.linalg.norm(a-b) < 2e-9


def rand(rng, n):
    return rng.normal(size=(n, n))+1j*rng.normal(size=(n, n))


def case(n, k, rng):
    I = np.eye(k)
    U = np.linalg.qr(rand(rng, k))[0]
    X = U[:, :n]
    Y = U[:, n:2*n]
    B = X@adj(X)
    D = Y@adj(Y)
    G = (X+Y)@adj(X+Y)/2
    F = 2*G-I
    Q = np.kron(np.eye(2), G)-np.kron(np.diag([0., 1.]), I)
    T = np.vstack([I-G, G])
    close(Q@T, 0.)
    close(adj(T)@T, I)
    A = rand(rng, n)
    M = A@adj(A)/np.linalg.norm(A)**2
    W = (X+Y)@M@adj(X+Y)/2
    start = np.kron(np.diag([0., 1.]), W)
    close(start, T@W@adj(T))
    relative = T@B@adj(T)
    closer = T@D@adj(T)
    a = T@X@M@adj(T@X)
    b = T@Y@M@adj(T@Y)
    close(Q@a, 0.)
    close(Q@b, 0.)
    close(relative@a, a)
    close(relative@b, 0.)
    close(closer@b, b)
    close(2*relative@start@relative, a)
    # The same marginals, even for complex mixed data.
    for p, q in ((0, 2), (1, 3)):
        close(np.trace((a-b).reshape(2, k, 2, k), axis1=p, axis2=q), 0.)
    H = ((X+Y)@adj(X)+(X-Y)@adj(Y))/np.sqrt(2)+I-B-D
    L = np.eye(2*k)-T@adj(T)
    R = T@H@adj(T)+L
    S = T@F@adj(T)+L
    for V in (R, S):
        close(adj(V)@V, np.eye(2*k))
        close(V@Q, Q@V)
    close(R@start@adj(R), a)
    close(S@a@adj(S), b)
    # Changing the preparation alone matters. Carrying the readout along
    # with it instead preserves the complete probability comparison.
    for t in np.pi*np.arange(12)/6:
        Z = np.kron(np.diag([1., np.exp(1j*t)]), I)
        close(Z@start@adj(Z), start)
        ZR = Z@R@adj(Z)
        A = ZR@start@adj(ZR)
        close(np.trace(relative@A), (1+np.cos(t))/2)
        close(np.trace(Z@relative@adj(Z)@A), 1.)
        close(np.trace(Z@relative@adj(Z)@S@A@adj(S)), 0.)
    # Two-signal average removes the relative coherence.
    close(np.trace(relative@(a+b)/2), .5)


if __name__ == "__main__":
    rng = np.random.default_rng(31947)
    for n in range(1, 6):
        for s in (0, 1, 3):
            case(n, 2*n+s, rng)
    print("15 relative preparations, 180 phase choices and matched readouts")
