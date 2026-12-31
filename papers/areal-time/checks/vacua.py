"""Independent 110-digit checks of oscillator conventions, costs and transfer.

Uses local Taylor coefficients in x = k*t, not the u-derivative recurrence
used to prove the asymptotic theorem. All tests concern a reduced model.
"""
from __future__ import annotations

import mpmath as mp


def multiply(a, b):
    return [mp.fsum(a[j]*b[i-j] for j in range(i+1)) for i in range(min(len(a), len(b)))]


def inverse(a):
    r = [1/a[0]]
    for i in range(1, len(a)):
        r.append(-mp.fsum(r[i-j]*a[j] for j in range(1, i+1))/a[0])
    return r


def square_root(a):
    r = [mp.sqrt(a[0])]
    for i in range(1, len(a)):
        r.append((a[i] - mp.fsum(r[j]*r[i-j] for j in range(1, i)))/(2*r[0]))
    return r


def derivative(a):
    return [i*v for i, v in enumerate(a) if i]


def wkb(n, x):
    """Taylor jets at x. Two coefficients are consumed at each iteration."""
    q = [(-1)**i*(i+1)/(4*x**(i+2)) for i in range(2*n+2)]
    q[0] += 1
    f = [mp.mpf(1)] + [mp.mpf(0)]*(len(q)-1)
    for _ in range(n):
        inv = inverse(f)
        one = multiply(derivative(f), inv)
        two = multiply(derivative(derivative(f)), inv)
        # W_next^2 = q - W''/(2W) + (3/4)(W'/W)^2.
        f = square_root([a-b/2+3*c/4 for a, b, c in zip(q, two, multiply(one, one))])
    assert len(f) == 2 and f[0] > 0
    return f[0], -f[1]/(2*f[0])


def fundamental(x):
    a = mp.sqrt(mp.pi*x/2)
    u, v = a*mp.besselj(0, x), a*mp.bessely(0, x)
    M = mp.matrix([[u, v], [u/(2*x)-a*mp.besselj(1, x), v/(2*x)-a*mp.bessely(1, x)]])
    assert abs(mp.det(M)-1) < mp.mpf("1e-100")
    return M


def params(A):
    return 1/A[0, 0], A[0, 1]/A[0, 0]


def covariance(r, b):
    return mp.matrix([[1/r, b/r], [b/r, r+b*b/r]])


def gap(A, B):
    return A[0, 0]*B[1, 1]+A[1, 1]*B[0, 0]-2*A[1, 0]*B[1, 0]-2


def transported(z):
    M = fundamental(1/mp.sqrt(z))
    return params(M*M.T)


def check_slopes():
    # The shear obtained from the Wronskian determines z*G'(z)/G(z).
    for e in range(-36, 37):
        z = mp.mpf(10)**(mp.mpf(e)/3)
        r, b = transported(z)
        s, c = transported(z/4)
        assert r > s > 1 and b > 0
        analytic = (b - 2*c)/z**mp.mpf("1.5")
        ratio = lambda t: mp.log(transported(t)[0]/transported(t/4)[0])
        # A symmetric quotient checks the formula independently of the shear.
        eps = z*mp.mpf("1e-25")
        numeric = (ratio(z+eps)-ratio(z-eps))/(2*eps)
        assert analytic > 0 and abs(analytic/numeric-1) < mp.mpf("1e-46")
    assert abs((transported(mp.mpf("1e-12"))[0]-1)*10**12 - mp.mpf(1)/8) < mp.mpf("1e-12")
    print("PASS Hankel log-ratio slopes at 73 scales from 1e-12 to 1e12")


def check_orders():
    s = mp.mpf("0.7")
    errors = [mp.mpf(0)]*6
    worst = mp.mpf(0)
    for t in (mp.mpf("1.9"), s+mp.pi, s+mp.mpf("0.05")):
        for k in (1500, 9000):
            A, B = fundamental(k*s), fundamental(k*t)
            Hs, Ht = A*A.T, B*B.T
            M = B*A**-1
            assert mp.norm(M*Hs*M.T-Ht) < mp.mpf("1e-98")
            coeff = -mp.mpf(1)/8
            for n in range(6):
                d = 2*n+2
                U, V = [covariance(*wkb(n, k*z)) for z in (s, t)]
                dist = gap(M*U*M.T, V)
                assert dist > 0
                a, b = gap(Hs, U), gap(Ht, V)
                # Exact two-sided angular comparison, including nearly aligned endpoints.
                mid = a+b+a*b/2
                half = mp.sqrt(a*(4+a)*b*(4+b))/2
                assert abs(dist-mid) <= half*(1+mp.mpf("1e-11"))
                rel = abs(a*(k*s)**(2*d)/coeff**2-1)
                assert rel < mp.mpf("0.001"), (k, n, rel)
                if k == 9000:
                    errors[n] = max(errors[n], rel)
                if t == s+mp.pi:
                    floor = coeff**2 * (1/s**d-1/t**d)**2
                    ratio = dist*k**(2*d)/floor
                    assert abs(ratio-1) < mp.mpf("0.001")
                    worst = max(worst, abs(ratio-1))
                if n:
                    r = 1/U[0, 0]
                    dropped = gap(Hs, covariance(r, 0))*(k*s)**6
                    assert abs(dropped*64-1) < mp.mpf("0.0001")
                coeff *= -mp.mpf(d)*(d+1)/4
    print("PASS exact Bessel transfer, resonant and nearby endpoints, WKB n=0..5")
    print("relative errors in the six local leading coefficients at k=9000")
    print(" ".join(mp.nstr(x, 5) for x in errors))
    print("largest relative error at resonance for k >= 1500:", mp.nstr(worst, 6))


def check_costs():
    P = mp.mpf
    for r, b, s, c in [(P("1.02"), P(".1"), P("1.03"), P("-.3")),
                       (P("0.01"), P("20"), P("12"), P("314")),
                       (P(1), P(0), P(1), P(0))]:
        A, B = covariance(r, b), covariance(s, c)
        price = mp.sqrt(4+gap(A, B))-2
        center = (A+B)/(price+2)
        assert abs(mp.det(center)-1) < P("1e-99")
        for V in [A, B]:
            assert abs(gap(V, center)-price) < P("1e-99")
        assert abs(4/(4+gap(A, B))-4*r*s/((r+s)**2+(b-c)**2)) < P("1e-99")
    for p in (0, 3, 7):
        k = range(1, 30)
        log_ratios = [mp.log(mp.sqrt((1+P(9)/(4*i**2))/(1+P("0.8")/(4*i**2)))) for i in k]
        A, B = [mp.fsum(i**p*mp.exp(sign*z/2) for i, z in zip(k, log_ratios))
                for sign in (1, -1)]
        obj = lambda u: mp.fsum(2*i**p*(mp.cosh((z-u)/2)-1) for i, z in zip(k, log_ratios))
        c = mp.log(A/B)
        assert abs(obj(c) - (2*mp.sqrt(A*B)-2*sum(i**p for i in k))) < P("1e-94")
        assert obj(c) < obj(0) and abs(mp.diff(obj, c)) < P("1e-94")
    print("PASS pure shared covariance, overlaps and exact common-gain minimization")


def main():
    with mp.workdps(110):
        check_costs()
        check_orders()
        check_slopes()


if __name__ == "__main__":
    main()
