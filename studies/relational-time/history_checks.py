"""Checks of the finite-shell identity, memory circuit and sharp spectral examples."""
import numpy as np
from math import ceil, tanh, atanh, sqrt, acosh


def close(a, b):
    np.testing.assert_allclose(a, b, rtol=1e-9, atol=5e-11)


def shell():
    rng = np.random.default_rng(184)
    numbers = np.array([1, 2, 2, 5, 6])
    # Five-dimensional system, including a repeated eigenvalue and missing levels.
    clock_index = 6 - numbers
    embed = np.zeros((6, 5, 5))
    embed[clock_index, np.arange(5), np.arange(5)] = 1
    psi = rng.normal(size=(5, 3)) + 1j*rng.normal(size=(5, 3))
    psi /= np.linalg.norm(psi)
    rho = psi @ psi.conj().T
    for t in np.linspace(0, 2*np.pi, 41):
        op = np.einsum("k,kij->ij", np.exp(1j*t*np.arange(6)), embed)
        u = np.diag(np.exp(-1j*t*numbers))
        close(op @ rho @ op.conj().T, u @ rho @ u.conj().T)
        dephased = sum(v @ rho @ v.T for v in embed)
        close(dephased, rho * (numbers[:,None] == numbers[None,:]))
    print("Finite-shell conditioning at 41 angles agrees with free evolution")


def circuit():
    # Work in a sector with fixed program x. Memory bits are a,b and input is s.
    dim = 16*8
    for x in [0, 1]:
        H = np.eye(dim)
        states = np.zeros((4, 8))
        states[0, [0, 4]] = 1/np.sqrt(2)
        blocks = [slice(40*j, 40*j+8) for j in range(4)]
        for block in blocks:
            H[block, block] = 0
        H[blocks[0], blocks[0]] = np.eye(8) - np.outer(states[0], states[0])
        for j in range(3):
            gate = np.zeros((8, 8))
            for i in range(8):
                s = i//4
                gate[i ^ (2*s, 4*x, s)[j], i] = 1
            d = np.zeros((8, dim))
            d[:, blocks[j]] = -gate
            d[:, blocks[j+1]] = np.eye(8)
            H += d.T @ d
            states[j+1] = gate @ states[j]
        history = np.zeros(dim)
        for block, state in zip(blocks, states):
            history[block] = state/2
        close(H@history, 0.)
        levels = np.linalg.eigvalsh(H)
        close(levels[0], 0.)
        assert levels[1] > 1e-5
        ticks = np.linalg.norm(history.reshape(4,4,8), axis=-1)**2
        close(ticks, np.eye(4)/4)
        late = (states[3].reshape(2,2,2)**2).sum(axis=0)
        early = (states[1].reshape(2,2,2)**2).sum(axis=0)
        close(early, [[.5, 0], [.5, 0]])
        close(late, np.eye(2)[:, ::1-2*x]/2)
        print(f"Program {x}, one ground state, joint record probabilities {late.tolist()}")


def jacobi(nodes, target):
    """Multiplication by x in an orthonormal polynomial basis via Lanczos."""
    diff = nodes[:, None] - nodes[None, :]
    np.fill_diagonal(diff, 1.)
    weights = 1/abs(diff.prod(axis=1))
    columns = [np.sqrt(weights/weights.sum())]
    for _ in range(len(nodes)-1):
        u = nodes * columns[-1]
        for col in columns:
            u -= (col@u) * col
        columns.append(u / np.linalg.norm(u))
    q = np.column_stack(columns)
    if q[target,-1] < 0:
        q[:, -1] *= -1
    close(q[:, -1], q[:, 0]*(-1.)**(np.arange(len(nodes))-target))
    raw = q.T@(nodes[:, None]*q)
    tri = np.triu(np.tril(raw, 1), -1)
    close(raw, tri)
    return tri


def spectral():
    count = 0
    for r in range(2, 14):
        for k in range(1, r):
            for squared in (False, True):
                n = (r-1)//(k*(1+squared))
                if not n:
                    continue
                for delta in (.01, .15, .48):
                    x = (1+delta-(1-delta)*np.cos(np.arange(n+1)*np.pi/n))/2
                    if squared:
                        nodes = np.sort(np.r_[0, -np.sqrt(x), np.sqrt(x)])
                        if len(nodes) - 1 > ceil(r/k):
                            nodes = nodes[1:]  # omit -1, retaining the node at +1
                    else:
                        nodes = np.r_[0, x]
                    zero = np.argmin(abs(nodes))
                    h = jacobi(nodes, zero)
                    path = [(1 << min(i*k,r))-1 for i in range(ceil(r/k)+1)]
                    assert len(set(path)) == len(path) == len(nodes)
                    assert all((x^y).bit_count() <= k for x, y in zip(path, path[1:]))
                    assert all(0 < word < 2**r-1 for word in path[1:-1])
                    vals, vecs = np.linalg.eigh(h)
                    close(vals, nodes)
                    state = vecs[:, zero]
                    close(state[0], state[-1])
                    error = state[1:-1]@state[1:-1]
                    gap = np.min(np.delete(abs(vals), zero))
                    # acosh(1/sqrt(agreement)) avoids cancellation for error near one.
                    agreement = state[0]**2 + state[-1]**2
                    close(agreement + error, 1.)
                    bound = tanh(acosh(1/sqrt(agreement))/n)**(1 if squared else 2)
                    close(gap, bound)
                    count += 1
    print(f"Ground and interior energy bounds saturated on {count} weighted paths")
    print(f"Ten clocks, 1% disagreement, one change per transition: {tanh(atanh(.1)/9)**2:.10f}")


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Assertions are disabled. Run without -O.")
    shell()
    circuit()
    spectral()
