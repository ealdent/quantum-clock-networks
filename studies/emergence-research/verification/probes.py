"""Independent finite ladder and exact parameter checks for BUDGETS.md."""
from fractions import Fraction as Q
from math import ceil, pi, sqrt
import numpy as np
from numpy.linalg import norm

rng = np.random.default_rng(20261229)


def state(rows, rank, levels, h, q, budget):
    # Rank at most rank. Include an exactly quiet reserve on |00>.
    coeff = rng.normal(size=(rows, rank-1, 4))
    factors = [coeff[:, :, 0]+1j*coeff[:, :, 1], coeff[:, :, 2]+1j*coeff[:, :, 3]]
    p = factors[0] @ factors[1].T
    p[0, 0] = 0.
    p /= norm(p)
    energy = (h*levels)**q
    cost = np.sum(np.abs(p)**2*(energy[:, None]+energy[None, :]))
    weight = min(1., budget/cost)
    p *= sqrt(weight)
    p[0, 0] = sqrt(1-weight)
    assert abs(norm(p)-1) < 5e-14
    assert np.linalg.matrix_rank(p, tol=1e-11) <= rank
    return p


def parts(nmax, h, levels, p):
    # Directly add amplitudes at every sum of occupied levels. In particular
    # do not omit upper-edge sums involving levels near the physical ceiling.
    sums = levels[:, None]+levels[None, :]
    unique, idx = np.unique(sums.ravel(), return_inverse=True)
    leg = (levels[:, None] == 0) | (levels[None, :] == 0)
    weights = np.where(levels == 0, 1., h)
    nu = np.where(sums == 0, 1.,
                  np.where(sums <= nmax, h*(2+(sums-1)*h), h*h*(2*nmax+1-sums)))
    v = np.sqrt(np.outer(weights, weights)/nu)*p
    out = np.zeros((2, len(unique)), dtype=complex)
    np.add.at(out, (leg.ravel().astype(int), idx), v.ravel())
    return out[1], out[0]


def ladder(n, D, m, rank, q, F):
    # The common step is 1/(n*m). Use exact integer slot arithmetic.
    h = 1/(n*m)
    lo = 1+m*(n+np.arange(n+1))
    hi = 1+m*(4*n+(D-4)*np.arange(n+1))
    N = 4*(1+m*D*n)
    other = np.r_[0, 1, N, N-1, N-lo[-1], rng.integers(0, N+1, size=12)]
    levels = np.unique(np.r_[lo, hi, other])
    size = len(levels)
    l, u = np.searchsorted(levels, lo), np.searchsorted(levels, hi)
    sel = np.r_[l, u]
    assert len(np.unique(sel)) == 2*n+2
    tr = np.eye(size)
    tr[sel] = 0.
    tr[l[1:], l[:-1]] = 1.
    tr[u[1:], u[:-1]] = 1.
    tr[l[0], [l[-1], u[-1]]] = 1/sqrt(2)
    tr[u[0], [l[-1], u[-1]]] = np.array([1., -1.])/sqrt(2)
    assert norm(tr.T@tr-np.eye(size)) < 5e-15
    phase = np.exp(-1j*pi/3*(levels*h))
    moved = tr.T@(phase*tr[:, l[-1]])
    assert abs(abs(moved[u[-1]])-1) < 5e-14
    assert abs(moved[l[-1]]) < 5e-14
    assert (levels[l[-1]]*h)**q <= 5**q
    assert sum((levels*h)**q * np.abs(tr[:, l[-1]])**2) <= 5**q+1e-11

    # Check product polarizations for a short list of generic vectors
    # as well as tests constrained by the given moment.
    errors = []
    leg_errors = []
    length = len(sel)*h
    for _ in range(8):
        p = state(size, rank, levels, h, q, F)
        y = tr@p@tr.T
        a, b = parts(N, h, levels, p)
        c, d = parts(N, h, levels, y)
        z = p[0]+p[:, 0]
        assert abs(z[u[-1]])**2 * D**q <= 2*F+2e-13
        k = 1/(2+(levels-1)*h)
        delta = np.sum(k*(abs(tr@z)**2-abs(z)**2))
        leg_errors.append(abs(norm(c)**2-norm(a)**2-delta))
        assert abs(delta) <= 2*D/n+abs(z[u[-1]])+3e-13
        assert norm(d-b)**2 <= 4*length+3e-13
        assert abs(np.vdot(c-a, b))**2 <= 4*rank*length+3e-13
        errors.append(abs(norm(c+d)**2-norm(a+b)**2))
        assert errors[-1] <= 2*D/n+sqrt(2*F/D**q)+10*sqrt(rank*length)+2e-12
        assert max(norm(c+d), norm(a+b)) <= 1+2e-12
    for _ in range(2):
        def vector():
            return rng.normal(size=size)+1j*rng.normal(size=size)
        v, w = vector(), vector()

        def value(x, y):
            p = np.outer(x, y)
            a, b = parts(N, h, levels, p)
            c, d = parts(N, h, levels, tr@p@tr.T)
            return norm(a+b)**2-norm(c+d)**2

        om = np.exp(2j*pi/3)
        lhs = np.mean([value(v+o*w, v+o*w) for o in (1, om, om**2)])
        rhs = value(v, v)+value(w, w)+4*value(v, w)
        assert abs(lhs-rhs) <= 1e-9*(1+abs(rhs))
    return max(leg_errors), abs(moved[l[-1]])


def certificate(eps, F, rank):
    # DistantLimit.Small, q=1. No rounding of huge dimensions to floats.
    t = eps/13
    D = max(5, ceil(2*F/t**2))
    n = ceil(D/t)
    m = ceil(4*rank/t**2)
    h = Q(1, m*n)
    N = 4*(1+m*D*n)
    assert 2*F <= D*t**2 and Q(D, n) <= t
    assert rank*(2*n+2)*h <= t*t and 4 <= N*h
    weights = [Q(1, 2+j) for j in (1, 2, 4)]
    assert weights[0]+weights[2] == 2*weights[1]
    assert (2+h) <= 5 and (1+h+4+h)/2 <= 5
    return D, n, m, N+1


def test_rates():
    # Exact phase and leg changes of the two families; the interior error
    # is controlled by the freedom to reduce the spectral width.
    for p in (.5, 1., 2., 5.):
        for q in (.5, 1., 2.):
            eps = 2.**(-np.arange(20, 66, dtype=float))
            shift = 2.
            B = (20*shift/eps)**(1/(q+2))
            leg = 2*shift/((2+B)*(2+shift+B)*B**q)
            assert (leg <= eps/4).all()
            w = np.minimum(.5, (B+1)**(-p))
            value = 2*np.sqrt(w*(1-w))
            slope = np.polyfit(np.log(eps[-12:]), np.log(value[-12:]), 1)[0]
            assert abs(slope-p/(2*(q+2))) < .002
    print("12 weighted exchange families agree with the predicted exponent")


def run():
    checks = [ladder(n, D, m, rank, q, F)
              for n, D, m in ((2, 7, 9), (9, 15, 32), (19, 26, 81), (50, 50, 300))
              for rank in (2, 5, 8) for q, F in ((1., 4.), (1.7, 2.))]
    print(8*len(checks), "calibration tests, max leg error and prediction overlap",
          np.max(checks, axis=0))
    for denom in (10, 100, 1000, 10000):
        D, n, m, levels = certificate(Q(1, denom), 4, 8)
        print(f"tolerance {1/denom:.4g} F=4 rank=8: D={D}, n={n}, m={m}, levels={levels}")
    test_rates()


if __name__ == "__main__":
    run()

