"""Stationary probabilities and relative readings from an energy marker.

The system states in the first test may be entangled with a partner.
The encoding checks use exact repeated energy labels and complex vectors.
The last test works directly with the six legal clock blocks.
"""
import numpy as np

from check_clock_offset import ALLOWED, close, operator
from check_clock_spectrum import flag_block


def dagger(x):
    return x.conj().T


def expect(v, M):
    return np.vdot(v, M@v).real


def forget(H, M):
    """H is a vector of energy labels, with allowed repetitions."""
    return M * (H[:, None] == H)


def stationary(rng):
    H = np.array([0, 0, 1, 2, 2])
    R = np.array([2, 0, 1, 2])
    W = operator(len(H), rng)[:, :3]
    M = W @ dagger(W)
    N = forget(H, M)
    close(N*H, H[:, None]*N)
    assert np.linalg.norm(N-np.diag(N.diagonal())) > .05
    # In a degenerate energy space even an off-diagonal entry is observable.
    u = np.r_[1, np.conj(N[0, 1])/abs(N[0, 1]), 0., 0., 0.]/np.sqrt(2)
    close(expect(u, N), expect(u, M))
    assert abs(expect(u, M)-expect(u, np.diag(M.diagonal()))) > .001
    full = H[:, None]+R
    for k in np.unique(full):
        v = operator(full.size, rng)[:, 0].reshape(full.shape)*(full == k)
        v /= np.linalg.norm(v)
        close(np.vdot(v, M@v), np.vdot(v, N@v))
        for i in range(len(R)):
            close(expect(v[:, i], M), expect(v[:, i], N))
    print("Degenerate energies retained, all five total energies and 20 partner outcomes checked")


def encoding(rng):
    f = np.array([1, 1, 1, 3, 3, 3])
    k = np.array([0, 2, 2, 0, 1, 2])
    a = -0.625
    n = len(f)
    m = 3
    I = np.eye(m)
    V = np.column_stack([np.kron(np.eye(n)[i], I[k[i]]) for i in range(n)])
    H = f+a*k
    R = -a*np.arange(m)
    J = (H[:, None]+R).ravel()
    close(dagger(V)@V, np.eye(n))
    close(J[:, None]*V, V*f)
    for power in (1, 2):
        close(dagger(V) @ np.diag(np.repeat(H**power, m)) @ V, np.diag(H**power))
    W = operator(n, rng)[:, :3]
    M = forget(f, W@dagger(W))
    T = V@M@dagger(V)
    close(T*J, J[:, None]*T)
    close(dagger(V)@np.kron(M, I)@V, forget(k, M))
    close(dagger(V)@T@V, M)
    assert np.linalg.norm(M-forget(k, M)) > .1
    L = operator(m, rng)[:, 0]
    close(dagger(V)@np.kron(np.eye(n), np.outer(L, L.conj()))@V, np.diag(abs(L[k])**2))
    for u in operator(n, rng):
        rho = V @ forget(f, np.outer(u, u.conj())) @ dagger(V)
        close(np.trace(rho), 1)
        close(J[:, None]*rho, rho*J)
        close(np.trace(T@rho), expect(u, M))
    # A nonconserved answer is lost on removing free-energy coherence.
    test = np.zeros((n, n))
    test[0, 0] = test[0, 3] = test[3, 0] = test[3, 3] = .5
    plus, minus = (np.eye(n)[0]+np.eye(n)[3])/np.sqrt(2), (np.eye(n)[0]-np.eye(n)[3])/np.sqrt(2)
    close(forget(f, np.outer(plus, plus)), forget(f, np.outer(minus, minus)))
    close(expect(plus, test)-expect(minus, test), 1.)
    print("Three marker values, negative coupling, repeated bands and a lost free-energy coherence")


def conditional():
    lamp = np.diag([0., 0., 0., 0., 1.])
    for p, q, r in ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (1, 1, 0), (1, 1, 1)):
        K = flag_block(p, q, r)[np.ix_(ALLOWED, ALLOWED)]
        b, a = 1.625, .75
        E, U = np.linalg.eigh(K)
        assert min(np.diff(E)) > 1e-6
        H = b*np.eye(5)+a*K
        # Unused levels of the 28-value counter can have zero amplitude.
        V = np.column_stack([(U*U[j]).ravel() for j in range(5)])
        J = np.kron(H, np.eye(5))-np.kron(np.eye(5), np.diag(a*E))
        close(dagger(V)@V, np.eye(5))
        close(J@V, V*b)
        u = np.eye(5)[-1]
        z = V@u
        alone = expect(z, np.kron(lamp, np.eye(5)))
        close(alone, np.sum(U[-1]**4))
        outcome = []
        for t in (0., 1., 2., 3., 5., 8., 13.):
            dial = np.exp(1j*(b+a*E)*t)/np.sqrt(28)
            conditional_state = z.reshape(5, 5) @ dial.conj()
            close(np.vdot(conditional_state, conditional_state), 1/28)
            phases = np.exp(-1j*(b+a*E)*t)
            flow = (U*phases)@U.T
            close(conditional_state*np.sqrt(28), flow@u)
            close((U*(-1j*(b+a*E)*phases))@U.T, -1j*H@flow)
            T = V@dagger(flow)@lamp@flow@dagger(V)
            close(T@J, J@T)
            close(expect(z, T), expect(flow@u, lamp))
            outcome.append(expect(z, T))
        close(outcome[0], 1)
        print(f"Block {p}{q}{r}   discard {alone:.7f}   lamp at t = 0, 1, 2, 3, 5, 8, 13")
        print(" ".join(f"{x:.7f}" for x in outcome))


if __name__ == "__main__":
    rng = np.random.default_rng(7201)
    stationary(rng)
    encoding(rng)
    conditional()
