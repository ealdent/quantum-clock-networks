"""Change the phase of one common eigenvector of static input data."""
import numpy as np
from phase_labs import panel, change


def inspect(a, b, u, rng, aligned):
    n = a*b
    p = panel(u, a, b)
    w = (abs(p)**2).reshape(n, n, n, n)
    total = 0.
    for i in range(n):
        lam = np.linalg.svd(u[:, i].reshape(a, b), compute_uv=False)**2
        h, k = lam @ lam, lam @ lam**2
        assert abs(w[i, :, i, :].sum()-a*h/n**2) < 2e-12
        assert abs(w[i, :, :, i].sum()-1/n**2) < 2e-12
        unique = w[i].copy()
        unique[i, :, :] = unique[:, i, :] = unique[:, :, i] = 0
        c = 2*((a-1)*(b-1)+2*(1-h)**2)/n**2
        total += c
        assert 2*unique.sum() >= c-2e-12
        for t in (np.pi, .2, 1.7, .0001):
            z = np.ones(n, complex)
            z[i] = np.exp(1j*t)
            q = abs(z[i]-1)**2
            d = np.linalg.norm(change(p, z)-p)**2/2
            direct = (2*q*(n+1-(a+b)*h)-q*q*(1-2*k+h*h))/n**2
            assert abs(d/q-direct/q) < 1e-10
            assert d/q >= c-1e-10
            if aligned:
                assert abs(d/q-c) < 1e-10
            else:
                assert d/q > 2*(a-1)*(b-1)/n**2
        # Two noncommuting positive terms with the same one-dimensional kernel.
        terms = []
        for _ in range(2):
            x = rng.normal(size=(n, n)) + 1j*rng.normal(size=(n, n))
            x[:, i] = 0
            y = x.conj().T @ x
            assert np.linalg.matrix_rank(y) == n-1
            assert np.array_equal(z[:, None]*y*z.conj(), y)
            terms.append(y)
        assert np.linalg.norm(terms[0]@terms[1]-terms[1]@terms[0]) > .1
    assert total >= .5-2e-12


if __name__ == "__main__":
    rng = np.random.default_rng(129127)
    count = 0
    for a, b in [(2, 2), (2, 3), (3, 2), (2, 4), (3, 3), (3, 4)]:
        n = a*b
        inspect(a, b, np.eye(n), rng, True)
        for _ in range(3):
            u = np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]
            inspect(a, b, u, rng, False)
        count += 4*n
    print(f"{count} common rays, {count*4} phase comparisons, {count} pairs of positive terms")
