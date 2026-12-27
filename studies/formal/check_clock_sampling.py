"""One time-and-light measurement on the five occupied energies.

Use all 1024 half-period choices, then only 21 selected branches. Test
the full POVM on the 25-dimensional product, not just on the code.
The last check uses all 28 levels for the general bounds.
"""
import numpy as np

from check_clock_conceal import adjoint, close, projector, twins
from check_clock_offset import ALLOWED
from check_clock_spectrum import flag_block


# A linear program selected these masks. Solve for the weights independently.
MASKS = [0, 2, 26, 72, 81, 107, 129, 148, 385, 456, 495, 512, 541, 663,
         705, 794, 885, 892, 895, 951, 1015]


def half_periods(E):
    x, y = np.tril_indices(len(E), -1)
    gap = E[x]-E[y]
    flip = np.arange(2**len(gap))[:, None] >> np.arange(len(gap)) & 1
    time = flip@(np.pi/gap)
    V = np.exp(1j*np.outer(time, E))
    close(adjoint(V)@V/len(time), np.eye(len(E)))
    t = time[MASKS]
    F = np.exp(1j*np.outer(gap, t))
    A = np.vstack((np.ones(len(t)), F.real, F.imag))
    p = np.linalg.solve(A, np.eye(len(t))[0])
    close(A@p, np.eye(len(t))[0])
    assert min(p) > .001 and max(p) <= 1/len(E)
    order = np.argsort(t)
    return t[order], p[order]


def frame(E, times, p):
    vectors = np.exp(1j*np.outer(times, E))
    effects = [v*projector(x) for x, v in zip(vectors, p)]
    close(sum(effects), np.eye(len(E)))
    return effects


def records():
    _, E, U, w, phase, _, _ = twins()
    # Work in the physical block energy basis, so J is diagonal.
    t, p = half_periods(E)
    lamp = projector(U[-1])
    identity = np.eye(5)
    levels = (E[:, None]-E[None, :]).ravel()
    equal = abs(levels[:, None]-levels[None, :]) < 1e-10
    tests = np.array([[np.kron(M, T)*equal for M in [lamp, identity-lamp]]
                      for T in frame(E, t, p)])
    close(tests.sum(axis=(0, 1)), np.eye(25))
    close(tests, tests.conj().swapaxes(-1, -2))
    assert np.linalg.eigvalsh(tests).min() > -1e-11
    close(levels*tests, levels[:, None]*tests)
    Q = np.eye(25)[:, ::6]
    for s, test, prob in zip(t, tests, p):
        flow = np.diag(np.exp(-1j*E*s))
        close(adjoint(Q)@test[0]@Q, prob*adjoint(flow)@lamp@flow)
        close(adjoint(Q)@(test[0]+test[1])@Q, prob*identity)
    def distribution(x):
        z = Q@(x*U[-1])
        row = (z.conj()@tests@z).real
        close(row.sum(axis=1), p)
        close(row[:, 0]/p, abs(np.exp(-1j*np.outer(t, E))@(x*w))**2)
        close(row.sum(axis=0), [w@w, 1-w@w])
        return row
    left = distribution(np.ones(5))
    right = distribution(phase)
    close(left[0], [p[0], 0.])
    close(right[0], [0., p[0]])
    simple = (left[0, 0]+right[0, 1]+left[1:, 1].sum()+right[1:, 0].sum())/2
    close(simple, .5+p[0])
    best = np.maximum(left, right).sum()/2
    assert best >= simple
    print(f"Five occupied energies   1024 masks   {len(t)} readings   {2*len(p)} answers")
    print(f"Span {t[-1]:.6f}   common lamp marginal {w@w:.7f}")
    print(f"Time alone 0.5   light alone 0.5   compare {simple:.7f}   best decoding {best:.7f}")
    return t, p, left[:, 0]/p, right[:, 0]/p


def full_spectrum():
    roots = []
    for word in ("000", "001", "010", "011", "110", "111"):
        K = flag_block(*map(int, word))[np.ix_(ALLOWED, ALLOWED)]
        roots.extend(np.linalg.eigvalsh(K))
    E = np.unique([round(x) if abs(x-round(x)) < 1e-10 else x for x in roots])
    assert len(E) == 28
    x, y = np.tril_indices(len(E), -1)
    gap = np.unique(E[x]-E[y])
    assert len(gap) == 372
    # The average of exp(i*omega*t) over all masks factorizes.
    for a in [1., -.75, .001]:
        periods = np.pi/(abs(a)*gap)
        moments = ((1+np.exp(1j*np.outer(a*gap, periods)))/2).prod(axis=1)
        close(moments, 0.)
        assert abs(a)*sum(periods) < 2498.09845588
    bound = 4*np.pi/(gap[0]+gap[1])
    assert bound > 788.6606865
    print(f"Full marker   {len(gap)} frequencies   at most {2*len(gap)+1} labels")
    print(f"At unit coupling   two-gap bound {bound:.6f}   construction {np.pi*sum(1/gap):.6f}")


if __name__ == "__main__":
    records()
    full_spectrum()
    print("PASS: one stationary measurement with two uninformative marginals")
