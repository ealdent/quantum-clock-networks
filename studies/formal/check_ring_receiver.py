"""Independent finite checks of the receiver, auxiliary contraction and cutoff.

Use explicit state vectors, including the complementary occupation at the
incoming endpoint. Test the construction in RingReceiver and RingConcentrate.
The impossibility result for a smaller resource budget is proved in Lean.
"""

from itertools import product
from math import sqrt

import numpy as np


def digits(base, length):
    return np.array(list(product(range(base), repeat=length)), dtype=np.int64)


def index(bits):
    return bits @ (2 ** np.arange(bits.shape[-1] - 1, -1, -1))


def close(x, y):
    np.testing.assert_allclose(x, y, rtol=0, atol=2e-12)


def full_record(probabilities, estimates, truth, score):
    """Compare predicting the final angle to never declaring a finite answer.

    After the four-station receiver, independent fair bits select an offset
    uniformly on [-π/4, π/4]. Test the predictor used in RingTranscript.
    """
    a = np.pi / 4
    # Integrate the true phases first, keeping each individual reported label.
    weight = probabilities.T @ ((-1j) ** (truth % 4)) / len(truth)
    base = np.array([1, 1j, -1, -1j])
    keys = (estimates[..., None] == base).argmax(axis=-1)
    close(base[keys], estimates)
    # Direct quadrature of the score for the full record.
    nodes, mass = np.polynomial.legendre.leggauss(12)
    final = sum(t / 2 * (weight * estimates * np.exp(1j * a * s)).real.sum(axis=0)
                for s, t in zip(nodes, mass, strict=True))
    close(final, score * np.sin(a) / a)
    # The principal angle is affine on each fine interval, including
    # immediately to either side of the cut through the negative real axis.
    offsets = a * ((np.arange(512) + 0.5) / 256 - 1)
    angles = np.angle(base[:, None] * np.exp(1j * offsets))
    for depth in range(9):
        bins = 2**depth
        conditional = angles.reshape(4, bins, -1).mean(axis=2)
        predictions = np.exp(1j * conditional)
        close(abs(predictions), 1)
        actual = (weight * predictions.mean(axis=1)[keys]).real.sum(axis=0)
        ratio = 0.5 if depth == 0 else np.sin(a) / (bins * np.sin(a / bins))
        close(actual, score * ratio)
        if depth == 0:
            close(predictions[2], 1)  # The two sides of the cut average to zero radians.
        elif depth == 1:
            assert np.all(actual > final)
    assert np.all(abs(actual - final) < 1e-6)
    return final[0]


def joint(n, w):
    # Every estimate uses the fourth roots of unity. Keep the global
    # fourfold redundancy of the construction and the extra dark row.
    d = len(w)
    phases = digits(4, n)
    theta = phases - np.roll(phases, -1, axis=1)
    light = 1j ** ((theta @ w.T) % 4) / sqrt(len(phases))
    light[:, (0, -1)] /= sqrt(2)
    dark = np.zeros(d)
    dark[[0, -1]] = [1 / sqrt(2), -1 / sqrt(2)]
    rows = np.vstack((light, dark))
    close(rows.conj().T @ rows, np.eye(d))
    close((light.conj().T @ light)[0, -1], 1 / 2)

    # For the score, each station exponent has magnitude at most 3.
    # Four-point quadrature therefore integrates this Laurent polynomial
    # exactly. A common shift cancels, so fix the first true phase at zero.
    alpha = phases[phases[:, 0] == 0]
    count = w + 1 - np.roll(w, 1, axis=1)
    states = (-1j) ** ((alpha @ count.T) % 4) / sqrt(d)
    truth = alpha - np.roll(alpha, -1, axis=1)
    probabilities = abs(states @ rows.T) ** 2
    close(probabilities[:, -1], 0)
    close(probabilities.sum(axis=1), 1)
    # Sum probabilities before averaging over the true phases.
    estimates = 1j ** (theta % 4)
    score = ((probabilities[:, :-1] @ estimates) * (-1j) ** (truth % 4)).real.mean(axis=0)
    close(score, 0.5 + (sqrt(2) - 1) * 2 ** (1 - n))
    if n == 4:
        limit = full_record(probabilities[:, :-1], estimates, truth, score)
        print(f"Infinite record, N=4  depths=0..8  full-record score={limit:.9f}")
    return score


def sender(n, site):
    # Columns carry the two labeled signal bits and ALL auxiliary slots.
    # At the predecessor of the hub every auxiliary slot is unused.
    cols = digits(2, n)
    mask = cols[:, 2:].copy()
    if site < n - 1:
        mask[:, site - 1] ^= cols[:, 0]
    sign = (-1) ** ((digits(2, 2) @ cols[:, :2].T) % 2)
    match = np.equal.outer(np.arange(2 ** (n - 2)), index(mask))
    matrix = (sign[:, None] * match[None] / 2).reshape(len(cols), len(cols))
    close(matrix.T @ matrix, np.eye(len(cols)))
    return matrix


def concentrate(n, w):
    # Hub 0 keeps bits 0 and n-1. Other outgoing bits travel on n-2
    # independent Bell pairs. All possible Bell basis terms occur below.
    aux = digits(2, n - 2)
    d, b = len(w), len(aux)
    sites = []
    for i in range(1, n):
        matrix = sender(n, i)
        slots = np.zeros((b, n - 2), dtype=int)
        if i != n - 1:
            slots[:, i - 1] = aux[:, i - 1]
        signals = 2 * w[:, i] + w[:, i - 1]
        code = signals[:, None] * b + index(slots)
        # Every omitted row is identically zero on the entire input code.
        selected = matrix[:, code]
        viable = np.flatnonzero(np.any(selected, axis=(1, 2)))
        assert len(viable) == (8 if i < n - 1 else 4)
        sites.append((selected[viable], viable))
    records = np.array(list(product(*(range(len(ix)) for _, ix in sites))))
    branch = 1 / sqrt(len(records))
    for start in range(0, len(records), 64):
        block = records[start:start + 64]
        # Decode each hub basis vector using only the announced outcomes.
        # The correction is computed on that decoded vector, even on words
        # that have zero amplitude for the current Bell index.
        amp = np.full((len(block), d, b), 1 / sqrt(b))
        sign = np.ones((len(block), d))
        shift = np.zeros(len(block), dtype=int)
        for j, (table, ids) in enumerate(sites):
            rec = block[:, j]
            amp *= table[rec]
            phase, flip = np.divmod(ids[rec], b)
            shift ^= flip
            sign *= (-1) ** ((phase[:, None] // 2 * w[:, j + 1]
                              + phase[:, None] % 2 * w[:, j]) % 2)
        anchor = 2 ** (n - 1) * w[:, 0] + w[:, -1]
        decoded = anchor[None, :, None] + 2 * (np.arange(b) ^ shift[:, None, None])
        k = np.arange(len(block))[:, None, None]
        operators = np.zeros((len(block), d, d))
        np.add.at(operators, (k, decoded, np.arange(d)[None, :, None]), amp * sign[k, decoded])
        close(operators, np.broadcast_to(branch * np.eye(d), operators.shape))
    close(len(records) * branch**2, 1)
    return len(records)


def cutoff(score):
    # An independent retry succeeds with probability 1/3 and then runs
    # the receiver. At the cutoff, an independent sign gives zero mean.
    partial = np.zeros_like(score)
    mass = 0.0
    for depth in range(21):
        close(mass, 1 - (2 / 3) ** depth)
        close(partial, mass * score)
        assert np.all(abs(score - partial) <= 1 - mass + 1e-14)
        partial = score / 3 + (2 / 3) * partial
        mass = 1 / 3 + (2 / 3) * mass


if __name__ == "__main__":
    for n in range(3, 7):
        words = digits(2, n)
        scores = joint(n, words)
        count = concentrate(n, words)
        cutoff(scores)
        print(f"N={n}  extra pairs={n-2}  joint rows={4**n+1}  "
              f"live sender records={count}  every edge={scores[0]:.9f}")
    print("Passed frame, dark outcome, phase average, coherent transfer and cutoff tests.")
