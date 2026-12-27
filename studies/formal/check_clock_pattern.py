"""One clock and one meter per site. Test the full four-outcome law,
the finite zero criterion, and the necessity of a complete rotated orbit.
"""
from itertools import product
import numpy as np

from check_clock_pairing import dm, pinch, same


def response(m):
    pair = np.eye(m)/np.sqrt(m)
    projector = dm(pair.ravel())
    energy = np.subtract.outer(np.arange(m), np.arange(m)).ravel()
    same(pinch(projector, energy), projector)
    same(projector @ projector, projector)
    tests = [np.eye(m*m)-projector, projector]
    count = 0
    local = np.exp(1j*np.pi*np.outer(np.arange(2*m), np.arange(m))/m)
    for a, b in product(range(2*m), repeat=2):
        clocks = (local[a, :, None] * pair) * local[b, None, :]
        labs = np.einsum("ab,cd->acbd", clocks, pair).reshape(m*m, m*m)
        joint = np.array([[np.linalg.norm(x @ labs @ y.T)**2 for y in tests] for x in tests])
        same(joint.sum(), 1)
        same(joint[1].sum(), 1/m**2)
        same(joint[:, 1].sum(), 1/m**2)
        same(joint[1, 1], abs((local[a]*local[b]).sum())**2/m**4)
        if a == b:
            same(joint[1, 1], 0 if a % m else 1/m**2)
        count += 1
    return count


def orbit(m, raw):
    phases = np.exp(-2j*np.pi*raw/m)
    k = len(phases)
    # Search for amplitudes which vanish at all forbidden settings but not at zero.
    values = np.vander(phases, 2*k, increasing=True).T
    nulls = values[np.arange(2*k) % m != 0]
    feasible = np.linalg.matrix_rank(np.vstack((nulls, values[0])), 1.e-8) > np.linalg.matrix_rank(nulls, 1.e-8)
    constellation = any(all(any(abs(z - base*w) < 1.e-10 for z in phases)
                            for w in np.exp(2j*np.pi*np.arange(m)/m)) for base in phases)
    assert constellation == feasible
    return int(feasible)


def fewer(m):
    """Channel for the minimax error on the equal-setting joint click statistic."""
    d = m-1
    kept = d/(1 + d**2)
    outside = -2*np.arange(1, m)
    meter = -np.add.outer(np.arange(m), np.arange(m))
    dump = np.r_[0, outside]
    v = np.zeros((d, m, m, m))
    for j in range(d):
        v[j, j+1, j+1, 0] = np.sqrt(kept)
        v[j, 0, 0, j+1] = np.sqrt(1-kept)
    a, b, c, r = np.nonzero(v)
    same(outside[a], meter[b, c] + dump[r])
    same(np.einsum("ibcr,jbcr->ij", v, v), np.eye(d))
    # The same two local yes projectors as in response().
    match = np.eye(m)/np.sqrt(m)
    for n in range(2*m):
        start = np.zeros((m, m, d), complex)
        for j in range(d):
            start[j+1, j+1, j] = np.exp(2j*np.pi*(j+1)*n/m)/np.sqrt(d)
        joint = np.einsum("abj,jcer->abcer", start, v)
        same(np.linalg.norm(joint)**2, 1)
        actual = np.linalg.norm(np.einsum("abcer,ac,be->r", joint, match, match))**2
        ideal = 0 if n % m else 1/m**2
        same(abs(actual-ideal), 1/(m*m*(1+d**2)))


def main():
    print(sum(response(m) for m in range(2, 10)), "independent setting pairs. Verified all four unconditional probabilities.")
    rng = np.random.default_rng(1409)
    hits = []
    for m in range(2, 10):
        for k in range(1, 13):
            for _ in range(8):
                # Include degeneracy, complete turns and offsets on a half-step lattice.
                hits.append(orbit(m, rng.integers(-3*m, 3*m, k)/2))
            hits.append(orbit(m, np.arange(k)+.123))
    assert 0 < sum(hits) < len(hits)
    print(len(hits), "spectra checked by complex matrix ranks.", sum(hits), "contain the required phases.")
    for m in range(2, 10):
        fewer(m)
    print("A stationary channel with one fewer level reaches the centered error bound for m=2 to 9.")
    for m in (2, 3, 4, 8):
        delta = 1/(m*m*(1+(m-1)*(2**(m-1)-1)**2))
        central = 1/(m*m*(1+(m-1)**2))
        print(f"{m} levels. Peak {1/m**2:.6f}, initial bound {delta:.6g}, sharp centered bound {central:.6g}.")


if __name__ == "__main__":
    main()
