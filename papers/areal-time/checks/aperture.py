"""Aperture tests using synthetic Fourier kernels and real wave packets.

Periodic quadrature checks the cancellation in both spatial and mode
coordinates. None of the tests below assume a hard cutoff on the detector.
"""
from __future__ import annotations

import numpy as np
import mpmath as mp


def smooth(x):
    result = np.zeros_like(x)
    sel = x > 0.
    result[sel] = np.exp(-1./x[sel])
    return result


def nodes(count):
    x = np.arange(count, dtype=float)*(2*np.pi/count)
    x[count//2+1:] -= 2*np.pi
    return x


def cosine(values):
    return 2*np.fft.rfft(values).real/len(values)


def correction(a, low, count):
    x = nodes(count)
    left = smooth(a*abs(x)-1.)
    mask = left/(left+smooth(2.-a*abs(x)))
    raw = np.zeros_like(x)
    raw[1:] = -np.log(2.*a*abs(np.sin(x[1:]/2.)))
    res = mask*raw
    assert np.max(abs(res[abs(x) <= 1./a])) == 0.
    block = slice(1, low+1)
    cols = [mask*(np.cos(i*x)-1.) for i in range(1, low+1)]
    u = np.linalg.solve(np.column_stack([cosine(v)[block] for v in cols]),
                        -cosine(res)[block])
    assert max(abs(u)) < 2
    for c, col in zip(u, cols, strict=True):
        res += c*col
    spec = cosine(res)
    assert max(abs(spec[block])) < 5.e-14
    assert max(abs(res[abs(x) <= 1./a])) == 0.
    spec[block] = 0.
    return spec[1:count//4+1], u


def window(a, count):
    x = nodes(count)
    w = smooth((1.-(2*a*x)**2)/5.)
    w /= np.sqrt(np.mean(w*w))
    return x, w


def packet(a, j, count):
    x, w = window(a, count)
    k = np.arange(1, count//4+1, dtype=float)
    y = w*np.sin(j*x)
    h = -np.fft.rfft(y).imag[1:len(k)+1] * np.sqrt(2)/count*(k/j)**2
    h /= np.linalg.norm(h)
    return h


def match():
    # Products in the measured coordinates. Instantaneous reference.
    count, a, low = 2**18, 64, 5
    c, u = correction(a, low, count)
    other, _ = correction(a, low, count//2)
    np.testing.assert_allclose(c[:len(other)], other, atol=2.e-14, rtol=2.e-11)
    k = np.arange(1, len(c)+1, dtype=float)
    v0, d, cutoff = 2., .24, 2048
    rho0 = np.sqrt(1.+(v0/(2*k))**2)
    mat = []
    changes = []
    energy = []
    for off in (-d, d):
        v = v0+off
        rho = np.sqrt(1.+(v/(2*k))**2)
        p = 1./(k*rho0)
        r = -v0*p/2-off*c/2
        q = (1.+r*r)/p
        comp = np.stack([p, q, r])
        true = np.stack([1./(k*rho), k*rho+v**2/(4*k*rho), -v/(2*k*rho)])
        assert np.min(p*q-r*r) > 1.-1.e-12
        # Transform from measured mode back to the two scaled quadratures.
        e = rho*k*p + (q+v*r+v*v*p/4)/(k*rho)-2.
        expected = ((rho-rho0)**2+off**2*(1/k-rho0*c)**2/4)/(rho0*rho)
        np.testing.assert_allclose(e, expected, atol=2.e-14)
        energy.append(expected[:cutoff] @ k[:cutoff])
        mat.append(comp)
        changes.append(np.where(k > cutoff, true-comp, 0.))
    np.testing.assert_allclose((mat[0]-mat[1])[1], -v0*(mat[0]-mat[1])[2],
                               atol=2.e-11)
    largest = 0.
    for j in (11, 110, 550, 1500, 2100, 3100, 6000):
        h = packet(a, j, count)
        np.testing.assert_allclose(c @ (h*h), 0., atol=2.e-13)
        err = np.max(abs((mat[0]-mat[1]) @ (h*h)))
        largest = max(largest, err)
        assert err < 1.e-11
        m_1, m1, m2 = (k**s @ (h*h) for s in (-1, 1, 2))
        for z, change in zip(mat, changes, strict=True):
            p, q, r = z @ (h*h)
            dp, dq, dr = change @ (h*h)
            assert abs(dp/p)+abs(dq/q) < 4*d/cutoff**2
            assert abs(dr) < 2*d/cutoff
            assert p*q-r*r >= 1.-1.e-10
            assert m1*m_1 >= 1.-1.e-10 and m2 >= m1**2-1.e-7
    print(f"PASS hidden kernel on length {1/a:.6f}, five low coefficients removed. "
          f"Largest packet covariance difference {largest:.2g}")
    print(f"     cutoff {cutoff}, v=1.76 and 2.24, occupation costs "
          f"{energy[0]:.7f}, {energy[1]:.7f}, max correction {abs(u).max():.5f}")


def mask_scaling():
    for a in (16, 64, 256):
        c, _ = correction(a, 5, 2**18)
        k = np.arange(1, len(c)+1, dtype=float)
        price = np.cumsum(k*(1./k-c)**2)
        err = price-np.maximum(0., np.log(k/a))
        assert max(abs(err)) < 7.
        np.testing.assert_allclose(price[-1]-price[-1-len(price)//2], np.log(2.), atol=.0001)
        assert max(k*abs(c)) < 12.
        print(f"PASS a={a}, price increment on last octave {price[-1]-price[-1-len(price)//2]:.7f}")


def arrays():
    # Work with the actual squared sine coefficients. For carriers beyond
    # the truncated envelope support, evaluate the powers by convolution.
    n = 2**16
    for a in (1, 8, 32):
        _, w = window(a, 2**17)
        A = np.fft.rfft(w).real / len(w)
        radius = 320*a
        assert 2*np.sum(A[radius+1:]**2) < 1.e-21
        A = A[:radius+1]
        start = int(np.ceil(a*np.log(n/a)))
        k = np.arange(1, n+radius+1, dtype=float)
        # Two-sided extension with A[-j] = A[j]. Use the reflected term
        # where it matters. The remaining convolution starts at radius+1.
        support = np.arange(-radius, radius+1)
        mass = A[abs(support)]**2
        m0, m2, m4 = (mass @ (support.astype(float)**i) for i in (0, 2, 4))
        weights = np.zeros(n+1)
        grid = np.arange(radius+1, n+1, dtype=float)
        weights[radius+1:] = 1./(grid**4*m0+6*grid**2*m2+m4)
        # Direct convolution can be costly for the widest envelope.
        # Use blocks with nearly constant carrier size so that rounding
        # at low frequencies cannot swamp the high-frequency columns.
        col = np.zeros_like(k)
        lo = radius+1
        while lo <= n:
            hi = min(n+1, 2*lo)
            vals = weights[lo:hi]
            length = 1 << (len(vals)+len(mass)-2).bit_length()
            conv = np.fft.irfft(np.fft.rfft(vals, length)*np.fft.rfft(mass, length), length)
            idx = slice(lo-radius-1, hi+radius-1)
            col[idx] += conv[:hi-lo+2*radius]*k[idx]**4
            lo = hi
        # Low part uses a compact Toeplitz difference on the envelope.
        # Retain only significant terms, and check its omitted fourth moment.
        drop = 240*a
        assert np.sum((support[abs(support)>drop]/a)**4*mass[abs(support)>drop]) < 1.e-8
        A[drop+1:] = 0.
        for j in range(start, radius+1):
            first = max(1, j-drop)
            last = j+drop
            wave = np.arange(first, last+1)
            plus = np.minimum(j+wave, radius)
            p = (wave.astype(float)**2*(A[abs(j-wave)]-A[plus]))**2
            col[first-1:last] += p/np.sum(p)
        W = col @ (1/k)
        coeff = col**2 @ (1/k)
        reference = col @ (1/k/np.sqrt(1+(1/k)**2))  # v=2
        np.testing.assert_allclose(col.sum(), n-start+1, atol=1.e-6, rtol=2.e-10)
        # The column estimate is asymptotic. Keep the lower edge correction
        # visible, and test the weighted square independently of that peak.
        assert (col.max()-1)*start/a < 2.
        assert abs(W-np.log(n/start)) < .45 and abs(coeff/W-1) < .01
        assert abs(2*reference/W-2.) < .005
        print(f"PASS envelope a={a:2d}, max column {col.max():.6f}, "
              f"W={W:.6f}, squared-column factor {coeff/W:.6f}")


def heat():
    rng = np.random.default_rng(772)
    k = np.arange(1, 97)
    eye = np.eye(len(k))
    for _ in range(80):
        v = rng.uniform(.5, 3.)
        # Raw field quadratures in the common-gain frame.
        h = rng.normal(size=len(k))
        h /= np.linalg.norm(h)
        W = k**2+v**2/2
        x = np.diag(rng.uniform(.25, 2., len(k))/k)
        c = np.diag(rng.uniform(-.1, .1, len(k)))
        y = np.diag((.25+np.diag(c)**2)/np.diag(x) + rng.uniform(0., 1., len(k))*k)
        s = rng.uniform(0., 1.)
        def full(t):
            A = eye + np.expm1(-t)*np.outer(h, h)
            B = eye + np.expm1(t)*np.outer(h, h)
            return .5*(W @ np.diag(A @ x @ A.T) + np.trace(B @ y @ B.T)
                       + v*np.trace(A @ c @ B.T))
        P, Q, M = h @ x @ h, h @ y @ h, h @ (W[:, None]*x) @ h
        U = W @ h**2
        diff = (full(s)+full(-s))/2-full(0)
        pred = np.sinh(s)**2*(Q+U*P)+2*np.sinh(s/2)**2*(M-U*P)
        np.testing.assert_allclose(diff, pred, atol=8.e-11)
        assert diff+1.e-10 >= np.sinh(s)**2*(Q+U*P/2)
    print("PASS 80 full-field heating checks for nonmonochromatic packets")



def test_graph_norm():
    """Near-pure and very mixed auxiliary purifications, via Gaussian integrals."""
    def parameters(n, weights, v):
        # A common covariance below n. Above n restore an instantaneous product.
        P = Q = R = mp.mpf(0)
        for k, w in weights:
            z = v if k > n else 2
            p = 1/mp.sqrt(k*k+(z/2)**2)
            r = -z*p/2
            P += w*p
            R += w*r
            Q += w*(1+r*r)/p
        return mp.sqrt(P), R, mp.sqrt(max(P*Q-R*R-1, 0))

    def gaussian(pars, broad):
        r, cross, z = pars
        s = z/r if broad else 1
        mat = mp.matrix([[(1-1j*cross)/r**2, -1j*z/(r*s)],
                         [-1j*z/(r*s), 1/s**2]])
        return r*s, mat

    def overlaps(u, v):
        x, A = u
        y, B = v
        M = A.conjugate()+B
        inv = M**-1
        l, r = A.conjugate()[0, :], B[0, :]
        val = 2/mp.sqrt(x*y*mp.det(M))
        left = (l*inv)[0, 0]
        right = (r*inv)[0, 0]
        prod = inv[0, 0]*(l*inv*r.T)[0, 0]+2*left*right
        return val, val*(prod-(left+right)/2+mp.mpf(".25"))

    peak = 0.
    d = mp.mpf("0.2")
    for n in (8, 64, 512, 4096):
        for pair in ((1, n+1), (n-1, n+1), (n+1, n**4), (1, n**4)):
            for t in (mp.mpf(0), mp.mpf(n)**-5, mp.mpf(".25"), mp.mpf(1)):
                weights = [(mp.mpf(pair[0]), 1-t), (mp.mpf(pair[1]), t)]
                inv, m1, m2 = [sum(w*k**s for k, w in weights) for s in (-1, 1, 2)]
                size, heat = mp.sqrt(inv*m1), m1+inv*m2
                X, Y = [gaussian(parameters(n, weights, 2+i*d), size > 8)
                        for i in (-1, 1)]
                _, a = overlaps(X, X)
                _, b = overlaps(Y, Y)
                overlap, cross = overlaps(X, Y)
                diff = mp.sqrt(max(0, 2-2*mp.re(overlap)))
                diff_D = mp.sqrt(max(0, mp.re(a+b-2*cross)))
                ratio = float(max(diff*n, (size*diff+diff_D)*mp.sqrt(n**3/heat))/d)
                peak = max(peak, ratio)
    assert peak < 8.
    print(f"PASS 64 Gaussian purification checks through frequency 4096^4, "
          f"max scaled difference {peak:.5f}")


if __name__ == "__main__":
    match()
    mask_scaling()
    arrays()
    heat()
    with mp.workdps(72):
        test_graph_norm()
