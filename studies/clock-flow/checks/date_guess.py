"""Whole-system date discrimination from orbit Grams. No Monte Carlo sampling."""
import numpy as np
from scipy.linalg import toeplitz


def moment(b, n):
    """Digit-symmetric characteristic function. Bound the omitted tail by pi*n/b**j."""
    n = np.asarray(n)
    digits = np.delete(np.arange(b), b//2)
    out = np.ones(n.shape, complex)
    power = 1
    while np.pi*np.max(abs(n))/power > 5e-14:
        power *= b
        t = (n % power)/power if power <= np.max(abs(n)) else n/float(power)
        out *= np.exp(-2j*np.pi*t[..., None]*digits).mean(axis=-1)
    return out


def bounds(column):
    # X = sqrt(Gram). The standard basis is a feasible measurement for X[:, j].
    # max_j X[j,j] X dominates each state projector by Cauchy-Schwarz.
    w, U = np.linalg.eigh(toeplitz(column))
    assert min(w) > -1e-10
    diag = abs(U)**2 @ np.sqrt(w.clip(0))
    lo, hi = np.mean(diag**2), np.max(diag)*np.mean(diag)
    assert lo <= hi+1e-10 and hi <= 1+1e-10
    return lo, hi


def finite_windows():
    # One atom with mass .4 and a uniform component of mass .6.
    for size in (9, 81, 243):
        p = np.full(size, .4)
        p[0] = 1.
        lo, hi = bounds(p)
        exact = ((np.sqrt(.6+.4*size)+(size-1)*np.sqrt(.6))/size)**2
        assert abs(lo-exact)+abs(hi-exact) < 1e-10 and lo > .6
    # Independent copies at the same date take pointwise powers of the Gram.
    for d in (1, 2):
        last = 1
        for k in (2, 3, 4, 5):
            n = 3**k
            lo, hi = bounds(moment(3, np.arange(n))**d)
            assert lo >= (2/3)**k-1e-10
            assert hi < last
            last = lo
    # Two copies can be excellent on finite windows despite their zero limit.
    col = moment(11, np.arange(729))
    lo, hi = bounds(col)
    assert .837 < lo <= hi < .888
    lo, hi = bounds(col**2)
    assert .9996 < lo <= hi < .9998


def finite_filter(b, d):
    # E|1 - sum z**offset/(k*c**d)|² for the actual infinite digit law.
    c = moment(b, 1)**d
    assert abs(c) > 1e-9
    for k in (2, 5, 10):
        shifts = b**np.arange(k)
        diff = shifts[:, None]-shifts[None, :]
        h = moment(b, diff)**d
        assert np.max(abs(moment(b, shifts)**d-c)) < 2e-10
        err = h.mean().real/abs(c)**2-1
        assert 0 < err <= (1+8*np.pi*d/(b-1))/(k*abs(c)**2)


if __name__ == "__main__":
    finite_windows()
    for base in (3, 5, 11):
        values = moment(base, np.arange(1, 2001))
        assert np.max(abs(values)) <= 1/(base-1)+1e-12
        for copies in (1, 2, 3):
            finite_filter(base, copies)
    print("13 date windows with feasible and dual bounds, 6000 digit moments, 27 filters")
