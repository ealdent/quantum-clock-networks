"""Direct two-list inversion for TRIANGLES.md. Needs NumPy. No search over spectra."""
from math import pi
import numpy as np


def sample(f):
    n = len(f)-1
    j = np.arange(n//2+1)
    return f[j]**2*f[2*j].conj(), f[j]*f[n-j]*f[n].conj()


def solve(n, diag, ends, s):
    """Each row is x[i] = offset[i] + coeff[i] * x[next[i]]."""
    m = n//2
    x = np.zeros(n+1)
    if s == 1:
        x[n] = ends[0]/2
    idx = np.arange(1, m+1)
    double = 2*idx
    upper = double > m
    child = np.zeros(m+1, dtype=int)
    child[idx] = np.where(upper, n-double, double)
    minus = np.zeros(m+1)
    minus[idx] = np.where(upper, s/2, -s/2)
    off = diag/2
    high = idx[upper]
    off[high] -= s/2*(ends[child[high]]-s*x[n])
    # Mark a new path, stop on an old node or close and solve a cycle.
    visited = np.zeros(m+1, dtype=int)
    visited[0] = -1
    for start in range(1, m+1):
        if visited[start] != 0:
            continue
        path, j = [], start
        while visited[j] == 0:
            path.append(j)
            visited[j] = start
            j = child[j]
        if visited[j] == start:
            b, c, k = off[j], minus[j], child[j]
            while k != j:
                b += c*off[k]
                c *= minus[k]
                k = child[k]
            assert abs(c) <= .5
            x[j] = b/(1-c)
        for k in reversed(path):
            x[k] = off[k]+minus[k]*x[child[k]]
    j = np.arange(m+1, n)
    x[j] = ends[n-j]-s*x[n]-x[n-j]
    return x


def reconstruct(n, diag, ends):
    if (len(diag) != n//2+1 or len(ends) != len(diag) or n <= 0
            or diag[0] != 1 or ends[0].imag != 0 or ends[0].real <= 0
            or (n % 2 == 0 and diag[-1] != ends[-1])):
        raise ValueError("Invalid list shape, endpoint or repeated input")
    if min(abs(diag).min(), abs(ends).min()) == 0:
        raise ValueError("missing phase")
    sizes = solve(n, np.log(abs(diag)), np.log(abs(ends)), 1)
    angles = solve(n, np.unwrap(np.angle(diag)), np.unwrap(np.angle(ends)), -1)
    return np.exp(np.minimum(sizes, 0)+1j*angles)


def checks():
    rng = np.random.default_rng(85910)
    maxerror, factor, count, qualified = 0., 0., 0, 0
    for n in [*range(1, 70), 103, 231, 256, 1001, 2200, 8191, 65536]:
        x = np.arange(n+1)/n
        w = rng.random(5)
        w /= w.sum()
        for f in [1/(1-1j*x), (2+np.exp(1j*x))/3,
                  sum(p*np.exp(1j*t*x) for t, p in zip(rng.uniform(0, 1.9, len(w)), w))]:
            assert np.min(abs(f)) > .5
            # Remove a known linear ramp just for checking the endpoint convention.
            expected = f*np.exp(-1j*np.unwrap(np.angle(f))[-1]*x)
            # The input ramp winds as often as we please.
            f = f*np.exp(1j*np.arange(n+1)*rng.uniform(-3., 3.))
            f[0] = 1.
            d, e = sample(f)
            d[0], e[0] = 1., abs(f[-1])**2
            if not n % 2:
                d[-1] = e[-1]
            a = min(min(abs(d)), min(abs(e)))/2
            fitted = reconstruct(n, d, e)
            err = max(abs(fitted-expected))
            maxerror = max(err, maxerror)
            assert err < 2e-10
            for delta in [2e-7, 3e-5, 1e-3]:
                da, ea = [arr + delta*a*np.exp(2j*pi*rng.random(len(d))) for arr in (d, e)]
                da[0], ea[0] = 1., ea[0].real
                if n % 2 == 0:
                    da[-1] = ea[-1]
                pred = reconstruct(n, da, ea)
                ferror = max(abs(pred-expected))/delta
                assert ferror <= 4+3*pi
                factor = max(factor, ferror)
                count += 1
                qualified += int(2-2*abs(f[1])+8*delta <= (a/16)**2)
    print(f"{count} perturbations ({qualified} within sufficient mesh bound),"
          f" max ratio {factor:.5f}, max noiseless error {maxerror:.4g}")


def limitations():
    f = np.full(7, .06+0j)
    f[0] = 1
    g = f.copy()
    g[3] *= -1
    np.testing.assert_array_equal(sample(f), sample(g))
    d, e = sample(g)
    d[1] = 0
    try:
        reconstruct(6, d, e)
    except ValueError as failure:
        assert "missing phase" in str(failure)
    else:
        raise AssertionError("accepted missing phase")
    for n in [16, 64, 256, 1024, 4096, 16384]:
        x = np.linspace(0, pi, n+1)
        f = (2+np.exp(1j*x))/3
        g = np.exp(1j*x)*f.conj()

        def first_row(f):
            return f[1]*f[:-1]*f[1:].conj()
        diff = max(abs(first_row(f)-first_row(g)))
        end = abs(sample(f)[0][-1]-sample(g)[0][-1])
        assert diff < 4*pi/n
        np.testing.assert_allclose(end, 8/27)
        print(f"N={n:5d} first-gap row {diff:.6f}, middle {end:.6f}")


if __name__ == "__main__":
    checks()
    limitations()
