"""Three different trends in disjoint subsets of one distribution.

Numerical illustration on the five occupied levels. The exact existence
proof for arbitrary finite patterns uses the full 28-level marker.
"""
import numpy as np
from scipy.optimize import brentq

from check_clock_conceal import adjoint, close, projector, twins
from check_clock_sampling import frame, half_periods


TARGETS = np.array([[1, 3, 5, 7, 9], [9, 7, 5, 3, 1], [5, 9, 1, 7, 3]])/10


def crossings(E, w, requested):
    # Pick all times before defining the measurement. The bracket search
    # only produces a witness, and gives no bound on first hitting times.
    result = []
    start = 20.
    for goal in requested:
        def delta(t):
            return abs(np.exp(-1j*t*E)@w)**2-goal
        grid = start+.02*np.arange(5001)
        diff = abs(np.exp(-1j*np.outer(grid, E))@w)**2-goal
        i = np.flatnonzero(diff[1:]*diff[:-1] < 0)[0]
        t = brentq(delta, grid[i], grid[i+1], xtol=1e-13)
        assert abs(delta(t)) < 1e-11
        result.append(t)
        start = t+20
    return np.array(result)


def example():
    _, E, U, w, _, _, _ = twins()
    base, weights = half_periods(E)
    assert base[0] == 0 and base[-1] < 20
    anchors = crossings(E, w, TARGETS.T.ravel())
    times = (anchors[:, None]+base).ravel()
    prob = np.tile(weights/len(anchors), len(anchors))
    assert len(times) == 315 and np.diff(times).min() > 1e-6
    # Apply the energy projection to the entire product measurement.
    levels = (E[:, None]-E[None, :]).ravel()
    same = abs(levels[:, None]-levels[None, :]) < 1e-10
    lamp = projector(U[-1])
    tests = np.array([[np.kron(M, A)*same for M in (lamp, np.eye(5)-lamp)]
                      for A in frame(E, times, prob)])
    close(tests.sum(axis=(0, 1)), np.eye(25))
    close(tests, tests.conj().swapaxes(-1, -2))
    assert np.linalg.eigvalsh(tests).min() > -1e-11
    close(levels*tests, levels[:, None]*tests)
    Q = np.eye(25)[:, ::6]
    z = Q@U[-1]
    close(np.vdot(z, z), 1.)
    close(levels*z, 0.)
    for t, (on, off), p in zip(times, tests, prob):
        flow = np.diag(np.exp(-1j*t*E))
        close(adjoint(Q)@on@Q, p*adjoint(flow)@lamp@flow)
        close(adjoint(Q)@(on+off)@Q, p*np.eye(5))
    joint = z.conj()@tests@z
    close(joint.imag, 0.)
    close(joint.sum(axis=1), prob)
    light = joint[:, 0].real/prob
    close(light, abs(np.exp(-1j*np.outer(times, E))@w)**2)
    close(light[::len(base)].reshape(-1, 3).T, TARGETS)
    # Each translate taken in full has the same conditional light marginal.
    close(joint[:, 0].reshape(len(anchors), -1).sum(axis=1)*len(anchors), w@w)
    close(joint.sum(axis=0), [w@w, 1-w@w])
    return times, prob, light


if __name__ == "__main__":
    time, chance, on = example()
    print("One input, one conserved measurement, 315 times, 630 answers")
    for j, name in enumerate(("Rising ", "Falling", "Mixed  ")):
        selection = slice(j*21, None, 3*21)
        print(name, "times", " ".join(f"{x:.6f}" for x in time[selection]))
        print("       light", " ".join(f"{p:.1f}" for p in on[selection]))
    print(f"Each chosen time {chance[0]:.9f}   each group {chance[::63].sum():.9f}")
    print(f"All 15 chosen {chance[::21].sum():.9f}   all 315 light {on@chance:.9f}")
