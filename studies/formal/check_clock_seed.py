"""Classical coordination. Verify the shifted states, local detector, sweep rank and error bound."""
import itertools

import numpy as np

from check_clock_pairing import dm, same


def exact_common(energies):
    # Sequential independent half-turns. Enumerate only this small example.
    gaps = np.unique(np.abs(np.subtract.outer(energies, energies)))
    shifts = list(itertools.product((0., 1.), repeat=len(gaps)-1))
    times = np.array(shifts) @ (np.pi/gaps[1:])
    phases = np.exp(1j*np.outer(energies, times))
    same(phases @ phases.conj().T/len(times), np.equal.outer(energies, energies))


def ladder(m, dense):
    r = 2*m-1
    a, b = np.indices((m, m)).reshape(2, -1)
    law = a-b
    times = np.arange(r)*np.pi/r
    # Work in the span of |a a b b>. Use opposite meter energies.
    local = np.exp(2j*np.outer(times, np.arange(m)))/np.sqrt(m)
    ket = np.einsum("ra,rb->rab", local, local.conj()).reshape(r, m*m)
    mask = np.equal.outer(law, law)
    state = np.einsum("ra,rb->ab", ket, ket.conj())/r
    same(state, mask/m**2)
    # The matrix whose rows are clock index pairs has rank 2m-1.
    rearranged = state.reshape((m,)*4).transpose(0, 2, 1, 3).reshape(state.shape)
    assert np.linalg.matrix_rank(rearranged, tol=1e-10) == r
    # Joint effects restricted to that span, including both single clicks.
    v = (a == b).astype(float)
    yy = dm(v/m)
    first = np.diag(v/m)
    effects = np.array([yy, first-yy, first-yy, np.eye(m*m)-2*first+yy])
    # Compute every answer for all independent settings, without conditioning
    # on either detector result. Both initial switch records are uniform.
    labels = np.arange(2*r)
    x = np.exp(1j*np.pi*np.outer(labels, np.arange(m))/r)
    theory = np.abs(x @ x.T)**2/m**4
    expected = np.stack([theory, 1/m**2-theory, 1/m**2-theory, 1-2/m**2+theory])
    for source in (state, np.full_like(state, 1/m**2)):
        compressed = (effects*source.T).reshape(4, m, m, m, m).sum(axis=(2, 4))
        phases = x[:, None, :]*x[None, :, :]
        born = np.einsum("ija,oab,ijb->oij", phases.conj(), compressed, phases)
        same(born, expected)
    if dense:
        # Also check the measurement on the entire physical Hilbert space.
        phi = np.eye(m).ravel()/np.sqrt(m)
        test = dm(phi)
        none = np.eye(m*m)-test
        for n, (p, q) in enumerate(itertools.product((test, none), repeat=2)):
            idx = (a*m+b)*m*m + (a*m+b)
            same(np.kron(p, q)[np.ix_(idx, idx)], effects[n])
    diag = np.diag(theory)
    shifts = r + np.subtract.outer(np.arange(r), np.arange(r))
    table = diag[shifts]
    same(np.linalg.eigvalsh(table).min(), r/m**4)
    assert np.linalg.matrix_rank(table) == r
    margin = 2*np.diag(table)-table.sum(axis=1)
    same(margin, np.full(r, 1/m**3))
    return diag, margin.min()/r


if __name__ == "__main__":
    exact_common(np.array([0., 1., np.sqrt(2.), 1.+np.sqrt(2.)]))
    for size in range(2, 13):
        hits, margin = ladder(size, size <= 5)
        if size in (2, 3, 6):
            print(f"{size} levels, {len(hits)} settings each, minimum shared values {2*size-1}.")
            print(f"  Peak {max(hits):.8f}. Lean lower bound on a missed rate {margin:.8f}.")
    print("Agreed on all settings and four answers for 2 through 12 levels.")
    print("Exact common shift check on a nonuniform spectrum including a sqrt(2) gap.")
