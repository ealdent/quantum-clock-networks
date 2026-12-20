"""An earlier binary event as a noisy copy of a target measurement.

Work in the occupied five-energy block. Use fixed elapsed times found
by linear programming and solve the phase equations independently.
Check full system-marker matrices and the induced effect on every
encoded input. The 28-level theorem uses no numerical certificate.
"""
import numpy as np

from check_clock_conceal import adjoint, projector, twins
from check_clock_sampling import frame


# A well-conditioned positive solution for the ten gaps and normalization.
INDICES = [11, 150, 196, 269, 600, 608, 850, 855, 1271, 1327, 1526,
           1678, 1808, 1839, 2318, 2693, 3108, 3309, 3423, 3697, 3742]


def close(x, y):
    assert np.max(np.abs(x-y)) < 2e-9


def earlier_weights(energy, times, target, cancel):
    j, k = np.tril_indices(5, -1)
    V = np.exp(1j*np.outer(energy[j]-energy[k], times-target))
    A = np.vstack((np.ones(len(times)), V.real, V.imag))
    b = np.r_[1., np.full(len(j), -1/744 if cancel else 0.), np.zeros(len(j))]
    p = np.linalg.solve(A, b)
    close(A@p, b)
    assert min(p) > .001
    return p


def run():
    _, energy, U, _, phase, _, _ = twins()
    lamp = U[-1]
    u, v = lamp, phase*lamp
    ink = np.eye(25)[:, ::6]
    law = (energy[:, None]-energy[None, :]).ravel()
    close(law[:, None]*ink, 0.)
    same = abs(law[:, None]-law[None, :]) < 1e-10
    early = -2000 + .1*np.array(INDICES)
    middle = early + 500
    times = np.r_[early, middle]
    assert early.max() < -1500 <= middle.min() and middle.max() < -1000
    rng = np.random.default_rng(5711)
    comparisons = 0
    for t in (0., 3., 123., 9123.):
        q = earlier_weights(energy, early, t, True)
        p = earlier_weights(energy, middle, t, False)
        weights = np.r_[744*q/1490, p/2, 1/1490]
        labels = np.r_[times, t]
        B = frame(energy, labels, weights)
        for trial in range(9):
            if trial:
                x = rng.normal(size=5) + 1j*rng.normal(size=5)
                vector = x/np.linalg.norm(x)
            else:
                vector = lamp
            M = projector(vector)
            tests = np.array([[np.kron(A, R)*same for A in (M, np.eye(5)-M)] for R in B])
            close(tests.sum(axis=(0, 1)), np.eye(25))
            close(tests, tests.conj().swapaxes(-1, -2))
            assert np.linalg.eigvalsh(tests).min() > -1e-10
            close(tests*law, law[:, None]*tests)
            # The two earlier groups exclude every result at the target.
            accepted = tests[labels < -1500, 1].sum(axis=0)
            accepted += tests[(labels >= -1500) & (labels < -1000), 0].sum(axis=0)
            read = adjoint(ink)@accepted@ink
            target = projector(np.exp(1j*energy*t)*vector)
            close(adjoint(ink)@tests[-1, 0]@ink, target/1490)
            close(1490*read, 744*np.eye(5)+target)
            if t == 0 and not trial:
                def stats(w):
                    return ((ink@w).conj()@tests@(ink@w)).real
                a, b = stats(u), stats(v)
                close(a.sum(axis=0), b.sum(axis=0))
                close(a.sum(axis=1), weights)
                close(b.sum(axis=1), weights)
                # Double the first group and target for the smaller schedule.
                close(2*(b[:21, 0]-a[:21, 0]).sum(), 1/745)
                close(u.conj()@read@u-v.conj()@read@v, 1/1490)
            comparisons += 1
    print(f"Five energies   {len(labels)} time labels   {tests.shape[0]*2} joint outcomes")
    print("Cutoff -1000   targets 0, 3, 123, 9123   earlier contrasts 1/745 and 1/1490")
    print(f"PASS: {comparisons} matrix identities for the earlier binary event")


if __name__ == "__main__":
    run()
