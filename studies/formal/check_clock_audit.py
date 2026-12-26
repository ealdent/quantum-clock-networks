"""Independent matrix check of the two alternative measurements on one input."""
import numpy as np

from check_clock_pairing import same


def check(m, rng):
    labels = np.indices((m, m)).reshape(2, -1).T
    difference = labels[:, 0] - labels[:, 1]
    c = (2*m-1)/m**2
    p = np.ones((m*m, m*m))/m**2
    first = np.min(labels, axis=1) == 0
    # One energy shell, with a common total but unequal local energies.
    # Each output column picks one winner per difference.
    h = np.array([0, 1, 2])
    u = np.exp(1j*(labels @ np.array([h, 2-h]))*.47)
    v, _ = np.linalg.qr(rng.normal(size=(5, 3)) + 1j*rng.normal(size=(5, 3)))
    rules = rng.random((m*m, 5))
    rules /= rules.sum(axis=1, keepdims=True)
    win = np.zeros((m*m, 3, m*m, 3), complex)
    for i, d in enumerate(difference):
        chosen = rules[i] == rules[difference == d].max(axis=0)
        t = v[chosen]*u[i]
        win[i, :, i, :] = t.conj().T @ t
    win = win.reshape((3*m*m,)*2)
    f = np.kron(p, np.eye(3))
    assert np.linalg.eigvalsh(f @ win @ f)[-1] <= c+2e-12
    for a in (.1, .4, np.sqrt(c), 1., 1.7):
        b = c/a
        limit = (1+a)*(1+b)
        actual = np.linalg.eigvalsh((1+b)*win + (1+a)*f)[-1]
        assert actual <= limit+2e-12
        # Different prediction rule, always-yes response.
        combined = (1+b)*np.diag(first)+(1+a)*p
        state = a + first
        state /= np.linalg.norm(state)
        same(combined @ state, limit*state)
        same(np.linalg.eigvalsh(combined)[-1], limit)
        if a == np.sqrt(c):
            same(state @ p @ state, (1+np.sqrt(c))/2)
            same(state[first] @ state[first], (1+np.sqrt(c))/2)


def main():
    rng = np.random.default_rng(130317)
    for m in range(2, 9):
        for _ in range(3):
            check(m, rng)
    print("105 weighted bounds checked on arbitrary states by matrix diagonalization in one energy shell.")
    print("All 105 attained with a different score rule, biased labels and a constant answer.")
    print(f"Eight choices, two tests equally likely. Stationary ceiling {(1+np.sqrt(15)/8)/2:.9f}.")


if __name__ == "__main__":
    main()
