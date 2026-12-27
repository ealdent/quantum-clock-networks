"""Earlier readings of a stationary hidden bit and a rare-event counterexample.

Use the occupied five-level block for the grid. Check the complete
25-dimensional product POVM and reconstruction off the sample lattice.
The proof for all 28 energies is independent of this floating-point test.
"""
import numpy as np

from check_clock_conceal import adjoint, close, projector, twins
from check_clock_sampling import frame, half_periods


def earlier():
    _, E, U, w, phase, _, _ = twins()
    j, k = np.tril_indices(len(E), -1)
    nu = np.r_[0., E[j]-E[k], E[k]-E[j]]
    assert len(nu) == 21 and np.diff(np.sort(nu)).min() > 1e-6
    past = -300+10.46*np.arange(len(nu))
    assert past[-1] < -90
    # A mixture of translates protects all 22 prescribed readings.
    # No support compression is needed for the numerical illustration.
    base, weights = half_periods(E)
    times = np.add.outer(np.r_[past, 0.], base).ravel()
    p = np.tile(weights/22, 22)
    assert len(times) == 462 and np.diff(np.sort(times)).min() > 1e-8
    close(times[::len(base)], np.r_[past, 0.])
    assert min(p[::len(base)]) >= 1/555770
    levels = (E[:, None]-E[None, :]).ravel()
    keep = abs(levels[:, None]-levels[None, :]) < 1e-10
    M = projector(U[-1])
    tests = np.array([[np.kron(P, B)*keep for P in (M, np.eye(5)-M)]
                      for B in frame(E, times, p)])
    close(tests.sum(axis=(0, 1)), np.eye(25))
    close(tests, adjoint_batch(tests))
    assert np.linalg.eigvalsh(tests).min() > -1e-11
    close(tests*levels, levels[:, None]*tests)
    # Opposite answers at zero, identical local density matrices.
    hide = np.eye(25)[:, ::6]
    u, v = hide@U[-1], hide@(phase*U[-1])
    for axis in (0, 1):
        def reduced(z):
            matrix = z.reshape(5, 5)
            if axis:
                matrix = matrix.T
            return matrix@adjoint(matrix)
        close(reduced(u), reduced(v))
    results = []
    for z in (u, v):
        close(z*levels, 0.)
        law = z.conj()@tests@z
        close(law.imag, 0.)
        close(law.sum(axis=1), p)
        results.append(law.real)
    close(results[0].sum(axis=0), results[1].sum(axis=0))
    data = (results[0]-results[1])[:, 0]/p
    anchor = data[::len(base)]
    close(anchor[-1], 1.)
    assert max(abs(anchor[:-1])) > .5
    def basis(t):
        return np.exp(-1j*np.outer(t, nu))
    V = basis(past)
    assert np.linalg.cond(V) < 6
    coeff = np.linalg.solve(V, anchor[:-1])
    trial = np.r_[times, np.linspace(-1000, 1000, 4097)]
    Z = np.exp(-1j*np.outer(trial, E))
    expected = abs(Z@w)**2-abs(Z@(phase*w))**2
    close(expected[:len(data)], data)
    np.testing.assert_allclose(basis(trial)@coeff, expected, rtol=0, atol=3e-10)
    for h in (10.46, .5):
        grid = -300 + h*np.arange(len(nu))
        print(f"step {h:g}   log10 condition {np.log10(np.linalg.cond(basis(grid))):.3f}")
    print(f"{len(times)} labels   {2*len(times)} outcomes   earlier contrast"
          f" {max(abs(anchor[:-1])):.8f}   {len(trial)} reconstruction checks")


def adjoint_batch(tests):
    return tests.conj().swapaxes(-1, -2)


def rare():
    # One qubit. Each setting returns a yes, a selected no, or a rejection.
    times = np.linspace(-np.pi, 0., 401)
    psi = np.stack([np.ones(len(times)), np.exp(1j*times)], axis=1)/np.sqrt(2)
    I = np.eye(2)
    dark = projector(np.array([1., -1.])/np.sqrt(2))/2
    for n in range(13):
        rate = 1/2**(n+1)
        select = rate*I+dark
        answers = []
        for yes in (0*I, rate*I):
            effects = np.array([yes, select-yes, I-select])
            close(effects.sum(axis=0), I)
            assert np.linalg.eigvalsh(effects).min() > -1e-13
            law = np.einsum("ti,mij,tj->tm", psi.conj(), effects, psi)
            close(law.imag, 0.)
            mass = law[:, :2].real.sum(axis=1)
            close(mass, rate+(1-np.cos(times))/4)
            answers.append(law[:, 0].real/mass)
        delta = answers[1]-answers[0]
        close(delta, rate/(rate+(1-np.cos(times))/4))
        close(delta[-1], 1.)
        assert max(delta[:201]) <= 4*rate
    print("13 selection rates, 401 phases, two qubit measurements at each rate")


if __name__ == "__main__":
    earlier()
    rare()
