"""The rare-event envelope, including a direct high-precision matrix test."""
from mpmath import mp
import numpy as np


def configure(energy):
    q = mp.mpf(energy)-1
    s = mp.findroot(lambda v: v/(1+mp.exp(-v))-q, q)
    t = mp.exp(-s)
    h = (1+t)**2/(4*t)
    return s, t, h


def predicted(energy):
    return (mp.exp(energy-1)+energy+1)/2


def example(energy, direct=False):
    with mp.workdps({6: 100, 8: 250, 10: 1100}.get(energy, 175)):
        s, t, h = configure(energy)
        u = mp.sqrt(t)
        a = mp.exp(-h)
        r = (t*(1-t+2*t*a)**2 + (1-t-2*a)**2)/(1+t)**3
        log_ratio = 2*h+mp.log(r)
        v = (energy+2)/mp.exp(mp.mpf(energy-1)/2)
        assert abs(log_ratio-predicted(energy)) < 2000*(energy+2)*v
        assert abs(log_ratio-predicted(energy)) < 12*(1+energy**2)*t
        if direct:
            n, x = mp.matrix([u, 1]), mp.matrix([1, u])
            nn = n*n.T/(n.T*n)[0]
            P, Q = h*nn, mp.diag([s, 0])
            A, B = mp.expm(-P), mp.expm(-Q)
            assert abs((x.T*(P+Q)*x)[0]/mp.norm(x)**2-energy) < mp.mpf("1e-50")

            def prob(w, y):
                return mp.norm(w*y)**2/mp.norm(y)**2

            forward, reverse = prob(A*B, x), prob(B*A, x)
            assert abs(mp.log(reverse/forward)-log_ratio) < mp.mpf("1e-30")
            assert abs(mp.log(forward)-mp.log(t)+2*h) < mp.mpf("1e-30")
            # In the same apparatus rotate the input by 10^-12 radians.
            rotated = x+mp.mpf("1e-12")*mp.matrix([-u, 1])
            assert prob(A*B, rotated) > 10**5*forward
            assert abs(prob(B*A, rotated)/reverse-1) < mp.mpf("1e-8")
            # The observed instability is in a tiny denominator.
            assert forward < mp.mpf("1e-30") and reverse > mp.mpf("1e-5")
        return float(abs(log_ratio-predicted(energy)))


def general():
    rng = np.random.default_rng(9203)
    for n in [2, 4, 8, 20]:
        for _ in range(80):
            # Two different continuous spectra sampled in unrelated bases.
            p = 90*rng.random(n)**4
            q = 50+70*rng.random(n)
            C = np.linalg.qr(rng.normal(size=(n, n))+1j*rng.normal(size=(n, n)))[0]
            x = rng.normal(size=n)+1j*rng.normal(size=n)
            x /= np.linalg.norm(x)
            B = (C*np.exp(-q)) @ C.conj().T
            A = np.diag(np.exp(-p))
            y = B @ x
            r = np.linalg.norm(y)**2
            b = np.vdot(x, y).real
            e = np.dot(q, abs(C.conj().T @ x)**2)
            k, c = b/r, b*b/r
            assert 1/c <= np.exp(e)/4+(e+2)/4+(e+2)**2*np.exp(-e)/2
            reverse = np.linalg.norm(B @ A @ x)**2
            res = np.linalg.norm(x-A @ x-k*y)**2
            f = r-np.vdot(y, B @ y).real
            bound = res+(k-1)**2*r+f-2*(k-1)*np.vdot(A @ x, y).real
            assert reverse <= bound+1.e-12


def main():
    for e in [6, 8, 10]:
        example(e, direct=True)
    errors = [example(e) for e in [12, 20, 32, 48, 64, 96, 128, 180]]
    assert all(x > y for x, y in zip(errors, errors[1:]))
    assert errors[-1] < 1.e-70
    general()
    print("3 direct matrix tests up to 1100 digits, 8 scaled tests to E = 180, 320 mixed-basis trials")


if __name__ == "__main__":
    main()
