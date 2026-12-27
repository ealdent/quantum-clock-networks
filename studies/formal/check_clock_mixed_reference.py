"""Compress mixed references and test the direction of the simulation.

Work in energy coordinates. T acts on system x reference and columns of
W give a factorization sigma = W W*. The auxiliary index is never measured.
"""
import numpy as np


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=0, atol=3e-12)


def effective(T, sigma):
    """Unique E with tr(E rho) = tr(T (rho tensor sigma)) for every rho."""
    d = len(T) // len(sigma)
    return np.einsum("iajb,ba->ij", T.reshape(d, len(sigma), d, len(sigma)), sigma)


def conserved(T, total):
    close((total[:, None] - total[None, :]) * T, 0)
    close(T, T.conj().T)
    spectrum = np.linalg.eigvalsh(T)
    assert spectrum.min() >= -1e-12 and spectrum.max() <= 1 + 1e-12


def compress(H, K, W, T):
    sigma = W @ W.conj().T
    close(np.trace(sigma), 1)
    total = np.add.outer(H, K).ravel()
    conserved(T, total)

    # The flattening order here is reference x idle, with the idle index last.
    levels, columns, amplitudes = [], [], []
    for e in np.unique(K):
        block = ((K == e)[:, None] * W).ravel()
        amplitude = np.linalg.norm(block)
        if amplitude > 0:
            levels.append(e)
            columns.append(block / amplitude)
            amplitudes.append(amplitude)
    V = np.column_stack(columns)
    u = np.array(amplitudes)
    close(V.conj().T @ V, np.eye(len(levels)))
    close(V @ u, W.ravel())
    close(np.repeat(K, W.shape[1])[:, None] * V, V * levels)
    L = np.kron(np.eye(len(H)), V)
    S = L.conj().T @ np.kron(T, np.eye(W.shape[1])) @ L
    conserved(S, np.add.outer(H, levels).ravel())
    A = effective(T, sigma)
    B = effective(S, np.outer(u, u))
    close(A, B)
    return np.array(levels), u, S, A


def degeneracy():
    rng = np.random.default_rng(9381)

    def random(shape):
        return rng.normal(size=shape) + 1j*rng.normal(size=shape)

    H = np.array([0, 1, 1, 2])
    K = np.array([-1, -1, 0, 0, 1, 2, 2])
    W = random((len(K), 3))
    W[K == 2] = 0
    W /= np.linalg.norm(W)
    assert np.linalg.matrix_rank(W) == 3
    total = np.add.outer(H, K).ravel()
    strongest = 0.
    for _ in range(25):
        T = np.zeros((len(total), len(total)), complex)
        for energy in np.unique(total):
            i = np.flatnonzero(total == energy)
            U, _ = np.linalg.qr(random((len(i), len(i))))
            T[np.ix_(i, i)] = (U * rng.uniform(size=len(i))) @ U.conj().T
        levels, u, S, A = compress(H, K, W, T)
        close(levels, [-1, 0, 1])
        # Rotating only the purification labels cannot affect the pullback.
        U, _ = np.linalg.qr(random((3, 3)))
        l2, u2, S2, A2 = compress(H, K, W @ U, T)
        for a, b in zip((levels, u, S, A), (l2, u2, S2, A2)):
            close(a, b)
        strongest = max(strongest, np.linalg.norm((H[:, None] - H[None, :]) * A))
    assert strongest > 0.05
    print("25 complex conserved tests and 25 rotated purifications")
    print("7 levels with multiplicity, 4 distinct energies, 3 occupied, 3 pure amplitudes")
    print("All reduced effects agree, including noncommuting system effects")


def direction():
    H = np.arange(2)
    T = np.eye(4) / 2
    T[1, 2] = T[2, 1] = .5
    # Equal prior states |+> and |->. The trace norm checks optimality
    # within each total-energy block, including the endpoint outcomes.
    difference = np.array([[0, 1], [1, 0]])
    total = np.add.outer(H, H).ravel()
    population = np.full(2, 1/np.sqrt(2))
    for c in [0., .5, 1.]:
        W = np.array([[1., 0.], [c, np.sqrt(1-c*c)]]) / np.sqrt(2)
        levels, u, S, A = compress(H, H, W, T)
        close(levels, H)
        close(u, population)
        close(A, np.eye(2)/2 + (c/4)*difference)
        delta = np.kron(difference, W @ W.T)
        delta[total[:, None] != total[None, :]] = 0
        opt = .5 + np.abs(np.linalg.eigvalsh(delta)).sum()/4
        close(opt, .5 + np.trace(A @ difference).real/2)
        close(S[1, 2], c/2)
        print(f"Reference coherence c = {c:.1f} at fixed populations, best success = {opt:.3f}")


def clock_pair():
    """Optimize afresh after dephasing, including inside degenerate blocks."""
    from check_clock_states import pair, best, errors

    H, _, shifts, tickets, p, rho, _ = pair()
    levels = [np.zeros(1), np.r_[0., shifts[:1]], np.r_[0., shifts]]
    for w in (p, np.array([.5, .5])):
        pure = [best(H, rho, w, ref) for ref in levels]
        baseline = errors(pure[0][0], rho, p, tickets)
        for K, (ideal, cost) in zip(levels[1:], pure[1:]):
            D = len(K)
            a = np.exp(1j*np.arange(D)**2)/np.sqrt(D)
            total = np.add.outer(H, K).ravel()
            same = abs(total[:, None]-total) < 1e-10
            assert np.min(abs(total[:, None]-total)[~same]) > 1e-7
            assert np.unique(K).size == D
            curve = []
            for c in np.linspace(0, 1, 5):
                sigma = c*np.outer(a, a.conj()) + (1-c)*np.eye(D)/D
                close(sigma.diagonal(), 1/D)
                delta = np.kron(w[1]*rho[1] - w[0]*rho[0], sigma)
                T = np.zeros_like(delta)
                todo = np.ones(len(total), bool)
                norm = 0.
                while todo.any():
                    i = np.flatnonzero(same[np.argmax(todo)])
                    assert todo[i].all() and same[np.ix_(i, i)].all()
                    todo[i] = False
                    values, U = np.linalg.eigh(delta[np.ix_(i, i)])
                    basis = U[:, values > 1e-12]
                    T[np.ix_(i, i)] = basis @ basis.conj().T
                    norm += np.abs(values).sum()
                A = effective(T, sigma)
                error = errors(A, rho, p, tickets)
                close(w @ error, (1-norm)/2)
                if c == 0:
                    close(error, baseline)
                if c == 1:
                    close(A, ideal)
                    close(w @ error, cost)
                curve.append(w @ error)
                print(f"p1 {w[1]:.9f}  D {D:2}  c {c:.2f}"
                      f"  false yes {error[0]:.9f}  false no {error[1]:.9f}"
                      f"  risk {curve[-1]:.9f}")
            assert np.all(np.diff(curve) < 0)
            assert np.max(np.diff(curve, n=2)) < 1e-10


if __name__ == "__main__":
    degeneracy()
    direction()
    clock_pair()
