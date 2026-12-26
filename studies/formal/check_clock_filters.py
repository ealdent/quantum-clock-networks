"""Two local checks, delayed coherent flags, full probability accounting.
The apparatus is allowed to start correlated with both choice registers.
"""
import numpy as np

from check_clock_pairing import same


def writer(s):
    plus = np.ones((s, s))/s
    other = np.eye(s)-plus
    gate = np.kron(plus, np.array([[0., 1.], [1., 0.]])) + np.kron(other, np.eye(2))
    same(gate.T @ gate, np.eye(2*s))
    same(gate @ gate, np.eye(2*s))
    return gate.reshape(s, 2, s, 2)[:, :, :, 0]


def check(s, rng):
    # H is the sum of two driven local energies. The rank index contains
    # a copy of the total energy to enforce input stationarity.
    h, k = np.indices((3, 2)).reshape(2, -1)
    total = h+k
    mask = total[:, None] == np.arange(4)[None, :]
    local = writer(s)
    w, _ = np.linalg.qr(rng.normal(size=(6, 6)) + 1j*rng.normal(size=(6, 6)))
    q = np.arange(s)
    phase = np.exp(.83j*(q[:, None, None]*h + q[None, :, None]*k))
    fresh = np.ones((s, s))/s
    for mode in ("fresh", "orthogonal", "correlated"):
        x = (rng.normal(size=(s, s, 6, 4)) + 1j*rng.normal(size=(s, s, 6, 4)))*mask
        if mode == "fresh":
            x = fresh[:, :, None, None]*x[0, 0]
        if mode == "orthogonal":
            x -= x.mean(axis=0)
        x /= np.linalg.norm(x)
        # Carry both flags as quantum degrees of freedom through the rotations and readout.
        y = np.einsum("afi,bgj,ijde->fgabde", local, local, x, optimize=True)
        z = np.einsum("fgabde,abd,od->fgaboe", y, phase, w, optimize=True)
        raw = (abs(z)**2).sum(axis=-1)
        same(raw.sum(), 1)
        # Compare with projecting at the beginning. Keep failures in the normalization.
        t = np.einsum("ab,abde->de", fresh, x)
        p = np.linalg.norm(t)**2
        answers = np.einsum("ab,abd,de,od->aboe", fresh, phase, t, w)
        early = (abs(answers)**2).sum(axis=-1)
        same(raw[1, 1], early)
        same(raw[0].sum()+raw[1, 0].sum(), 1-p)
        same(early.sum(axis=-1), p/s**2)
        same(early[1:, 1:], early[:-1, :-1])
        if mode == "fresh":
            same(p, 1)
        elif mode == "orthogonal":
            same(p, 0)
        else:
            assert 0 < p < 1
    # A classical schedule with equal probabilities on the control labels
    # gives the same check rate for every conditional normalized source.
    check_pair = np.kron(local[:, 1, :], local[:, 1, :])
    same(np.diag(check_pair.conj().T @ check_pair), 1/s**2)


def main():
    rng = np.random.default_rng(119024)
    for size in range(2, 13):
        for _ in range(10):
            check(size, rng)
    print("330 joint inputs, including entanglement, zero pass rate and unit pass rate.")
    print("Coherent flag readout and early projection agree on all successes and total failures.")
    print("Shared increments leave all surviving stationary-answer laws unchanged.")
    print("For six choices each, the classical imitation passes both checks with probability 1/36.")


if __name__ == "__main__":
    main()
