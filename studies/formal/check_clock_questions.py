"""Tomography of the locally visible matrix from a fixed menu of binary agreements."""
import numpy as np

from check_clock_pairing import dm, same


def menu(h):
    z = (1+1j)/np.sqrt(2)
    labels = []
    ops = []
    n = len(h)
    for i, j in zip(*np.where(np.equal.outer(h, h))):
        e = np.zeros((n, n), complex)
        if i == j:
            e[i, i] = 1
        else:
            e[i, j], e[j, i] = z, z.conjugate()
        labels.append((i, j))
        ops.append(e)
    ops = np.array(ops)
    same(ops, ops.swapaxes(1, 2).conj())
    assert np.max(np.abs(np.linalg.eigvalsh(ops))) <= 1+1e-12
    same(ops, np.equal.outer(h, h)*ops)
    return labels, ops


def buttons(h, k):
    a, x = menu(h)
    b, y = menu(k)
    mat = np.array([np.kron(u, v).T.ravel() for u in x for v in y])
    mask = np.kron(np.equal.outer(h, h), np.equal.outer(k, k))
    small = mat[:, mask.ravel()]
    assert small.shape == (len(a)*len(b),)*2
    inverse = np.linalg.inv(small)
    # Largest sum of absolute inverse coefficients. Agreement halves the signal.
    assert np.max(np.abs(inverse).sum(axis=1)) <= 1+1e-12
    return a, b, mat, mask, inverse


def recover(data, state, rng):
    a, b, matrix, mask, inverse = data
    rates = (1 + matrix @ state.ravel())/2
    same(rates.imag, np.zeros(len(rates)))
    assert min(rates.real) >= -1e-10 and max(rates.real) <= 1+1e-10
    visible = state[mask]
    same(inverse @ (2*rates-1), visible)
    err = rng.uniform(-.003, .003, rates.shape)
    assert max(abs(inverse @ (2*(rates+err)-1)-visible)) < .00600000001
    return rates.real.reshape(len(a), len(b))


def random_inputs(rng):
    count = 0
    for h, k in [([1], [0, 1]), ([0, 0, 1], [1, 2, 2]),
                 ([0, 1, 2, 3], [1, 1, 1]), ([0, 1, 1, 2], [0, 1, 1, 2])]:
        data = buttons(h, k)
        d = len(h)*len(k)
        law = np.add.outer(h, k).ravel()
        for _ in range(12):
            x = rng.normal(size=(d, 4)) + 1j*rng.normal(size=(d, 4))
            state = x @ x.conj().T/np.linalg.norm(x)**2
            cut = state*np.equal.outer(law, law)
            expected = recover(data, state, rng)
            same(expected, recover(data, cut, rng))
            same(expected, recover(data, state*data[3], rng))
            count += 1
    return count


def bell(rng):
    data = buttons([0, 1, 1, 2], [0, 1, 1, 2])
    # Each local basis vector lists the clock before the meter.
    v = np.eye(4).ravel()/2
    initial = dm(v)
    independent = np.diag(abs(v)**2)
    seen = recover(data, initial, rng)
    alt = recover(data, independent, rng)
    same(np.max(abs(seen-alt)), .25)
    assert np.count_nonzero(abs(seen-alt) > 1e-12) == 2
    same(seen[2:4, 2:4], [[.5, .75], [.75, .5]])
    same(alt[2:4, 2:4], np.full((2, 2), .5))


if __name__ == "__main__":
    generator = np.random.default_rng(61130)
    count = random_inputs(generator)
    bell(generator)
    print(f"{count} finite states. Recovered every local block and tested the factor-two error bound.")
    print("All rates agree under total-energy pinching and separate site-energy pinching.")
    print("Bell pairs. Six buttons each, 36 rates. Two reveal a 25 percentage point change.")
