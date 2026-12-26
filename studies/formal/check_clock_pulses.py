"""Direct density-matrix checks of two coupled local switches, with no record."""
import numpy as np

from check_clock_pairing import (distance, energy, independent, match, pair,
                                 pinch, same, settings, state, table)


def phases(energies, setting):
    return np.exp(.5j*np.pi*energies*setting)


def twist(rho, factors):
    return rho * np.outer(factors, factors.conj())


def random_density(n, rng):
    u = rng.normal(size=(n, 7)) + 1j*rng.normal(size=(n, 7))
    r = u @ u.conj().T
    return r/np.trace(r)


def readout(rho, tau, v, n):
    # The first factor contains the two clocks. The machine acts only on
    # the two links together with the independent resource, then loses n modes.
    extended = np.kron(np.eye(4), v)
    x = extended @ np.kron(rho, tau) @ extended.conj().T
    return np.trace(x.reshape(16,n,16,n), axis1=1, axis2=3)


def random_machines():
    rng = np.random.default_rng(314159)
    for t in range(16):
        # Degeneracies, fractional levels, negative offsets. Binary fractions
        # are exact here, including the clock energy gaps in the total.
        x = np.array([0., -.25, 1.])
        y = np.array([0., 1., 1., 2.25])
        levels = np.add.outer(x, y).ravel()
        h = np.add.outer(energy, levels).ravel()
        n = len(levels)
        rho = pinch(random_density(4*n, rng), h)
        state(rho)
        tau = random_density(4, rng)
        state(tau)
        w = rng.normal(size=(4*n, 4*n))+1j*rng.normal(size=(4*n, 4*n))
        v = np.linalg.qr(w)[0]  # even a symmetry-breaking second machine
        same(v.conj().T @ v, np.eye(4*n))
        base = readout(rho, tau, v, n)
        for a, b in settings:
            links = np.kron(phases(x, a), phases(y, b))
            clocks = np.kron(phases(np.arange(2), a), phases(np.arange(2), b))
            total = np.kron(clocks, links)
            moved = twist(rho, total)
            manual = twist(rho, np.kron(np.ones(4), links))
            after = twist(readout(manual, tau, v, n), np.kron(clocks, np.ones(4)))
            same(after, readout(moved, tau, v, n))
            if a == b:
                same(moved, rho)
                same(after, base)
            if (a,b) == (0,1):
                assert np.linalg.norm(after-base) > 1e-6
    print("16 mixed stationary inputs, 64 interleaved gates, both equal settings give identical states")


def same_hardware():
    # A stationary source uses the links themselves as meters. With no
    # intervention on them the two local clock settings cannot expose this.
    goal = np.kron(pair(1), pair(1))
    hidden = pinch(goal)
    state(hidden)
    same(table(goal), table(hidden))
    answered = []
    for a,b in settings:
        k = np.kron([1,1j**a], [1,1j**b])
        moved = twist(hidden, np.kron(np.ones(4), k))
        answered.append(match(table(moved))[a,b])
    # Both local counters are invariant under a joint shift of their inputs.
    same(answered, [.75]*4)
    same(match(table(goal)).ravel(), [.75, .5, .5, .25])
    base = table(np.eye(16)/16)
    error = abs(base-table(goal)).sum(axis=(-1,-2))/2
    same(error.max(), .25)
    same(error.mean(), .125)
    print("Direct delivery gives 75, 50, 50, 25 percent. A meter stored in each turned link gives 75 throughout")
    print("Optimal stationary errors 0.25 worst setting, 0.125 mean")
    # Place the meters outside the turned set. Mixtures interpolate to
    # exactly the required amount of correlation for each allowed error.
    washed = independent(hidden)
    for i in range(101):
        t = i/100
        linked = t*hidden+(1-t)*washed
        state(linked)
        same(pinch(linked), linked)
        cost = distance(linked, independent(linked))
        error = abs(table(goal)-table(linked)).sum(axis=(-1,-2))/2
        same(cost, t/4)
        same(cost + error.max(), .25)
        same(cost + 2*error.mean(), .25)
    print("With an unturned correlated system, all 101 samples saturate the correlation and error bounds")


if __name__ == "__main__":
    random_machines()
    same_hardware()
