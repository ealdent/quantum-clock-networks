"""Local two-reading limit. Numerical checks, not interval enclosures.

Number price from the translated parity operator. Independently evaluate
the overlap, the small-coherence coefficient, and low-frequency trials.
Only the overlap check uses the Gowdy Bessel transfer.
"""
from __future__ import annotations

import mpmath as mp
import numpy as np

from spread import pair


def parity(d, m):
    # P = W(d) (-1)^N. Generate its first m columns using P b* = (d-b*) P.
    a = mp.matrix(m)
    a[0, 0] = mp.exp(-d*d/2)
    for n in range(1, m):
        a[n, 0] = a[n-1, 0]*d/mp.sqrt(n)
    for j in range(m-1):
        for n in range(m):
            a[n, j+1] = (d*a[n, j] - (mp.sqrt(n)*a[n-1, j] if n else 0))/mp.sqrt(j+1)
    assert mp.norm(a-a.T) < mp.mpf("1e-67")
    return np.array(a.tolist(), dtype=float)


def trial(op, r):
    m = op.shape[0]
    n = np.arange(m)
    h = np.diag(n)
    lo, hi = 0., 1.

    def solve(x):
        ev, vec = np.linalg.eigh(h-x*op)
        v = vec[:, 0]
        return v @ op @ v, v, ev

    while solve(hi)[0] < r:
        hi *= 2
        assert hi < 100
    for _ in range(62):
        mid = (hi+lo)/2
        if solve(mid)[0] < r:
            lo = mid
        else:
            hi = mid
    rat, v, ev = solve(hi)
    assert abs(rat-r) < 1e-13
    # For the parity-even operator, the complement has energy >= m-hi.
    # The cross term is bounded below by -hi^2/tau on the retained
    # sector and -tau on the complement. Apply the Temple inequality.
    z = (m-hi-ev[1])/2
    tau = z+np.hypot(z, hi)
    level2 = min(ev[1]-hi**2/tau, m-hi-tau)
    assert level2 > ev[0]
    var = hi**2*max(0., 1-np.sum((op@v)**2))
    lower = ev[0]+hi*r-var/(level2-ev[0])
    upper = v@(n*v)
    assert abs(upper-lower) < 2e-12
    return upper, hi, lower


def number(d):
    c = float(mp.exp(-d*d/2))
    h = float(c*c*mp.quad(lambda x: mp.expm1(d*d*x)/x, [0, 1]))
    print(f"d = {float(d):g}, c = {c:.10g}, H = {h:.10g}")
    small, large = parity(d, 36), parity(d, 64)
    for r in (c+1e-5, .7, .85, .95, .99):
        if r <= c:
            continue
        upper, eta, lower = trial(large, r)
        coarse, *_ = trial(small, r)
        assert abs(coarse-upper) < 3e-13
        mixture = float(r*r*d*d/4)
        coherent = (float(d)-np.sqrt(-2*np.log(r)))**2/4
        assert lower < coherent < mixture
        if r < c+2e-5:
            assert abs(4*h*upper/(r-c)**2-1) < 2e-4
        print(f"r = {r:.9g}, eta = {eta:.8g}, B = {upper:.10g}, "
              f"coherent = {coherent:.9g}, mixture = {mixture:.9g}")


def overlap():
    # Finite product cut at y=6. Compare with the same limiting integral.
    gap = mp.sqrt(32/mp.pi)
    c6 = mp.exp(-mp.quad(lambda y: (gap/(2+8*y*y))**2, [0, 6])/2)
    err = []
    for w in (16, 64, 256):
        log = mp.mpf(0)
        for j in range(1, 6*w+1):
            d, *_ = pair(mp.mpf(j)/w, gap/mp.sqrt(w))
            log -= mp.log1p(d/4)/2
        err.append(abs(mp.exp(log)-c6))
        print(f"w={w}, ground overlap to y=6: {float(mp.exp(log)):.9g}, "
              f"limit {float(c6):.9g}")
    assert err[0] > err[1] > err[2] and err[2] < .05


def low_frequency():
    # Coherent states for powers >= 1. The log coordinate resolves the
    # soft scale and the fixed scale of the Gowdy profile independently.
    b = 8/mp.pi
    c = mp.exp(-mp.mpf(".5"))
    for p in (1, mp.mpf("1.5"), 2, mp.mpf("2.8")):
        # lambda = eps^p. Compute the actual increase in overlap and
        # compare the trial cost with the onset law evaluated there.
        eps = mp.mpf("1e-24")
        lam = eps**p
        def integral(which):
            def integrand(t):
                y = mp.exp(t)
                x = (y/eps)**p
                z = (1+2*x) if which == "decrease" else x
                return y*b*z/((1+4*y*y)**2*(1+x)**2)
            return mp.quad(integrand, [-mp.inf, mp.log(eps), 0, mp.inf])
        s = c*mp.expm1(integral("decrease")/2)
        objective = lam*integral("expense")
        if p == 1:
            leading = s*s/(c*c*b*mp.log(1/s))
            assert abs(objective/leading-1) < .12
        else:
            ip = mp.pi/(p*mp.sin(mp.pi/p))
            ell = (2*p/((p+1)*c*b*ip))**p
            leading = 2*ell*s**(p+1)/((p+1)*c)
            assert abs(objective/leading-1) < 2e-10
        print(f"p = {float(p):g}, s = {float(s):.6g}, "
              f"trial / onset {float(objective/leading):.11g}")


def pure():
    # Fix lambda through its frequency scale R0. Directly integrate
    # the coherent price (or the saving) and infer R from the measured
    # overlap, using the beta form of C_p only in the prediction.
    r0 = mp.mpf("1e24")
    b = 1/(2*mp.pi)
    for p in map(mp.mpf, ["1", "1.5", "1.8", "2.5", "3", "4", "6"]):
        def integral(which):
            def integrand(t):
                y = mp.exp(t)
                x = (y/r0)**p
                if which == "gap":
                    w = x*x
                elif p < 3:
                    w = y**p*x*(2+x)
                else:
                    w = y**p
                return y*16*b*w/((1+4*y*y)**2*(1+x)**2)
            return mp.quad(integrand, [-mp.inf, 0, mp.log(r0), mp.inf])
        small = integral("gap")
        exact = integral("price")
        if p == 1:
            target = mp.sqrt(small)
        elif p == mp.mpf("1.5"):
            target = 2*mp.sqrt(-small*b*mp.log(small)/3)
        else:
            cp = mp.beta(2-3/p, 3/p)/p
            r = mp.root(b*cp/small, 3)
            target = b*mp.log(r) if p == 3 else 3*r**p*small/abs(3-p)
        ratio = exact/target
        print(f"p = {float(p):g}, coherent term / purity prediction {float(ratio):.10g}")
        assert abs(ratio-1) < (.06 if p in (mp.mpf("1.5"), 3) else 1e-6)


if __name__ == "__main__":
    mp.mp.dps = 110
    pure()
    number(mp.mpf(1))
    number(mp.mpf("1.7"))
    overlap()
    mp.mp.dps = 60
    low_frequency()
    print("PASS local overlap, displaced parity and soft-frequency response")
