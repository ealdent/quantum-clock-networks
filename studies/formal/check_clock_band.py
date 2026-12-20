"""Independent Born-rule check for the two-port Fourier-band measurement.

Work on the matched basis |j,j> of each preparation. Each conclusive
effect is zero outside its tensor square. The complement fills the
unused space. The common starting time is a nuisance parameter.
"""

from math import cos, pi

import numpy as np

SIGNS = (1, -1)
TOL = 3e-11


def close(actual, expected):
    np.testing.assert_allclose(actual, expected, rtol=0, atol=TOL)


def weights(d, r):
    """Collect all ternary paths reaching the same offset."""
    assert 0 < 4 * r <= d
    result = np.array([1.0])
    for k in range(r):
        c = cos(2 * pi * k / d)
        result = np.convolve(result, np.array([1, 2 * c, 1]) / (2 * (1 + c)))
    assert min(result) >= 0
    close(result.sum(), 1)
    close(result @ (-1.) ** np.arange(len(result)), 0)
    return result


def formula(d, r):
    """Group the ordered input-mode pairs by absolute difference."""
    p = weights(d, r)
    ratios = np.exp(2j * pi * np.arange(r) / d)
    close(np.polynomial.polynomial.polyval(-ratios, p), 0)
    gains = abs(np.polynomial.polynomial.polyval(ratios, p)) ** 2
    multiplicity = np.array([r] + [2 * (r - k) for k in range(1, r)])
    assert multiplicity.sum() == r ** 2
    edge = (1 - 2 * r / d) ** 2
    rate = edge * (multiplicity @ gains) / r ** 2
    assert rate + TOL >= edge * max(1 / r, cos(2 * pi * r / d) ** (2 * r))
    assert rate + TOL >= 1 - 4 * r / d - 4 * pi ** 2 * r ** 3 / d ** 2
    return rate


def effects(n, p):
    """Return effects for every answer in a block of n pairs of equal sum."""
    result = []
    for sign in SIGNS:
        row = p * np.exp(-1j * sign * pi / 2 * np.arange(len(p)))
        rows = np.zeros((max(0, n - len(p) + 1), n), complex)
        for start in range(len(rows)):
            rows[start, start:start + len(p)] = row
        result.append(rows.conj().T @ rows)
    result.append(np.eye(n) - sum(result))
    for effect in result:
        close(effect, effect.conj().T)
        assert np.linalg.eigvalsh(effect)[0] >= -TOL
    return np.array(result)


def run(d, r):
    p = weights(d, r)
    j = np.arange(d)
    modes = np.exp(2j * pi / d * np.outer(j, np.arange(r))) / np.sqrt(d)
    close(modes.conj().T @ modes, np.eye(r))
    rho = modes @ modes.conj().T / r
    close(np.diag(rho), 1 / d)
    assert np.linalg.matrix_rank(rho, tol=TOL) == r

    # Build the actual density matrices in the energy basis. No modes
    # are supplied to the detector. The last setting deliberately
    # violates the common-time promise via a shared quadratic rephasing.
    settings = [(0., 0.), (.3726, 0.), (-2.211, 0.), (.3726, .173)]
    trials = np.zeros((len(settings), 2, 3))
    blocks = {n: effects(n, p) for n in range(1, d + 1)}
    for t_index, (t, curve) in enumerate(settings):
        def shifted(angle):
            phase = np.exp(1j * (angle * j + curve * j**2))
            return phase[:, None] * rho * phase[None, :].conj()

        first = shifted(t)
        for e, sign in enumerate(SIGNS):
            second = shifted(t + sign * pi / 2)
            for total in range(2 * d - 1):
                y = np.arange(max(0, total + 1 - d), min(total + 1, d))
                x = total - y
                block = first[np.ix_(x, x)] * second[np.ix_(y, y)]
                prob = np.einsum("oij,ji->o", blocks[len(y)], block)
                close(prob.imag, 0.)
                trials[t_index, e] += prob.real

    rate = formula(d, r)
    close(trials.sum(axis=2), 1.)
    for trial in trials[:-1]:
        close(trial, [[rate, 0, 1 - rate], [0, rate, 1 - rate]])
    wrong = (trials[-1, 0, 1] + trials[-1, 1, 0]) / 2
    assert wrong > 1e-6
    print(f"d={d:3}, rank={r:2}, correct={rate:.9f}, abstain={1-rate:.9f}, "
          f"wrong with distortion={wrong:.9f}")


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this experiment")
    print("Independent preparations, one quarter-turn, three common times")
    print("All wrong probabilities below 3e-11 before distortion")
    for d, r in ((4, 1), (8, 2), (12, 3), (48, 3), (64, 7), (100, 10)):
        run(d, r)
    print("Quadratic ladders, evaluated from the exact formula")
    for r in (2, 3, 10, 50, 100):
        d = 10 * r ** 2
        rate = formula(d, r)
        assert 1 - 1/r < rate < 1
        print(f"d={d:6}, rank={r:3}, correct={rate:.9f}, phase threshold={r+1}")


if __name__ == "__main__":
    main()
