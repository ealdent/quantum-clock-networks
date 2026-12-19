"""Synchronization of a pair of rings with a mixed winding.

Use the microscopic shapes and the two full prepared waves to get the
measurement probabilities. Independently compare arbitrary second readers
on the three-dimensional support, including uneven spacings on the orbit.
"""
import numpy as np

from check_clock_memory import close
from check_clock_resonance import physical, eigenstates


def clock(modes, z, weights):
    # Complete on the complement by I/n. For the two-mode part, verify
    # positivity by checking the three by three block separately.
    g, f, r = modes.T
    h = weights[0]*f + weights[1]*r
    transition = np.outer(g, h.conj())
    E = np.array([(np.eye(len(g)) + a*transition + a.conjugate()*transition.conj().T)
                  / len(z) for a in z])
    close(E.sum(axis=0), np.eye(len(g)))
    close(E.swapaxes(1, 2).conj(), E)
    block = modes.conj().T @ E @ modes
    assert np.linalg.eigvalsh(block).min() > -2e-12
    return E, block


def random_reader(rng, n):
    # Isometry into a larger direct sum. Its n blocks give a POVM.
    W = rng.normal(size=(2, 3*n, 3))
    U = np.linalg.qr(W[0]+1j*W[1])[0].reshape(n, 3, 3)
    E = U.swapaxes(1, 2).conj() @ U
    close(E.sum(axis=0), np.eye(3))
    return E


def post(modes, psi, E):
    # Multiply the full states by E, then project the second ring.
    return np.array([len(E)*((modes.conj().T @ w.T) @ E.swapaxes(1, 2) @
                            (w.conj() @ modes)) for w in (psi, psi.conj())])


def responses(psi, modes, phase, loc, V, delta, H):
    g, forward, reverse = modes.T
    # Copy the first basis coordinate and discard the copy. For product
    # term |x> ⊗ row_x the first H can leave x as well as act diagonally.
    errors = []
    H2 = np.asarray(H.power(2).sum(axis=0)).ravel()
    for wave in (psi, psi.conj()):
        outside = (abs(wave)**2).sum(axis=1) @ (H2-H.diagonal()**2)
        same = (H @ wave.T).T + (H.diagonal()-2-delta)[:, None]*wave
        errors.append(outside+np.linalg.norm(same)**2)
    close(errors[0], errors[1])
    for h, theta in ((forward, phase), (reverse, phase.conj())):
        scores = []
        for w in (psi, psi.conj()):
            a, b = w @ g.conj(), w @ h.conj()
            scores.append(2*(a*(theta[loc]*b).conj()).real.sum())
        for p in (0, .27, .5, .9, 1):
            score = p*scores[0]+(1-p)*scores[1]
            close(score, V*(p if h is forward else 1-p))
            assert (delta*score/2)**2 < p*errors[0]+(1-p)*errors[1]


def trial(n, q, rng):
    h, loc, _ = physical(n, q)
    modes, psi, phase, delta, V = eigenstates(n, q, h, loc)
    responses(psi, modes, phase, loc, V, delta, h)
    # Each wall answer is registered. Sum the exact physical joint table.
    register = np.eye(n)[loc]
    wall = np.trace(register.T @ abs(psi)**2 @ register)
    close(wall, (1+V*V)/n)
    if n == 6:
        assert wall >= 1/4+1/588
    print(f"n={n} wall agreement={wall:.9f} fair orbit optimum at equal weights={1.5/n:.9f}")

    # Polygon and a pair of irregular triangles for n=6.
    angles = [phase]
    if n == 6:
        angles.append(np.r_[phase[::2], phase[::2]*np.exp(.53j)])
    for z in angles:
        close(z.sum(), 0)
        assert len(np.unique(z.round(10))) == n
        for w in ((1, 0), (0, 1), (1/np.sqrt(2),)*2, (.4j, np.sqrt(.84))):
            E, P = clock(modes, z, w)
            conditional = post(modes, psi, E)
            first = z.conj() @ P[:, 0, 1:]
            close(first, np.conj(w))
            close(np.linalg.norm(first), 1)
            for p in (0, .27, .5, .9, 1):
                prior = np.array([p, 1-p])
                rho = p*conditional[0]+(1-p)*conditional[1]
                close(np.trace(rho, axis1=1, axis2=2), 1)
                assert np.linalg.eigvalsh(rho).min() >= -1e-10
                times = np.angle(z)/delta
                U = np.exp(-1j*np.outer(times, [1, 1+delta, 1+delta]))
                close(U[:, :, None]*rho[0]*U[:, None, :].conj(), rho)
                upper = (1+max(prior))/n
                for Q in (P, *(random_reader(rng, n) for _ in range(12))):
                    joint = np.einsum("tij,rji->tr", rho, Q)/n
                    close(joint.imag, 0)
                    close(joint.sum(axis=1), 1/n)
                    assert joint.real.min() >= -1e-12
                    success = np.trace(joint).real
                    other = z.conj() @ Q[:, 0, 1:]
                    assert np.linalg.norm(other) <= 1+1e-12
                    close(n*success, 1+prior @ (first*other.conj()).real)
                    assert success <= upper+1e-12
                    if Q is P:
                        gain = prior @ abs(first)**2
                        close(joint, (1+gain*np.outer(z, z.conj()).real)/n**2)
                        if p == .5 or (p > .5 and w[0] == 1) or (p < .5 and w[1] == 1):
                            close(success, upper)


def main():
    rng = np.random.default_rng(1705)
    for n, q in ((3, 2), (4, 3), (5, 2), (6, 4)):
        trial(n, q, rng)
    print("PASS: mixed signals, phase budgets, orbit identities, 1,200 random decoders, sharp scores")


if __name__ == "__main__":
    main()
