"""High precision checks for ZOOM.md and the finite two-amplitude certificate."""
from fractions import Fraction
from math import factorial
import mpmath as mp

# For each design store optimal x and the weight BEFORE multiplying by U^k at pi.
# Fractions shown here are independently tested against the dual inequalities below.
designs = {
    (2, 2, False): ([-3/4, 1/2], 7, 0),
    (2, 2, True): ([-1/2, 1/2], 5, 0),
    (3, 2, False): ([Fraction(-13, 54), Fraction(-14, 27), 1/2], Fraction(8, 9), 0),
    (3, 2, True): ([-1/4, -1/2, 1/2], 7/8, 1/128),
    (3, 3, False): ([-5/2, 4, -1/2], 124, 0),
    (3, 3, True): ([-1/2, 1/2, -1/2], 22, 0),
}


def real(x):
    if isinstance(x, Fraction):
        return mp.mpf(x.numerator)/x.denominator
    return mp.mpf(x)


def comparisons(n, full):
    return [(i, j) for i in range(n+1) for j in range(i, n-i+1)
            if (i+j) and (full or i == j or i+j == n)]


def gauss(m):
    """Positive real-line rule from the first 2k moments including degree zero."""
    k = len(m)//2
    h = mp.matrix([[m[i+j] for j in range(k)] for i in range(k)])
    shift = mp.matrix([[m[i+j+1] for j in range(k)] for i in range(k)])
    b = mp.cholesky(h)
    p = b**-1
    lam, v = mp.eigsy(p*shift*p.T)
    law = [(lam[j], m[0]*v[0, j]**2) for j in range(k)]
    for t, wanted in enumerate(m):
        assert abs(sum(w*x**t for x, w in law)-wanted) < mp.mpf("1e-80")
    return law


def triangle(f, i, j):
    return f[i]*f[j]*f[i+j].conjugate()


def test_error(f, g, full):
    return max(abs(triangle(f, i, j)-triangle(g, i, j))
               for i, j in comparisons(len(f)-1, full))


def certificate(f, b):
    """Return measured D, M4, W2. Uses no energy levels."""
    z, w = f[1], f[2]
    p, q, r, s = z.real, z.imag, w.real, w.imag
    m4 = 6-8*p+2*r
    a = -2*q+s+b*(1-r)-b*b*q
    square = m4-4*b*(2*q-s)+2*b*b*(3-2*p-r)-4*b**3*q+b**4
    return a, m4, square


def check_at(law, h, b, filtered=False):
    # The norm of the filter is at most one. The weighted mean lower
    # bound is a lower bound on the original positive mean.
    if filtered:
        law = [(y, p*(1+mp.cos(h*y))/2) for y, p in law]
    mass = sum(p for _, p in law)
    law = [(y, p/mass) for y, p in law]
    f = [sum(p*mp.exp(1j*j*h*y) for y, p in law) for j in range(3)]
    a, m4, sw = certificate(f, b)
    expected = [mp.mpf(0) for _ in range(3)]
    for y, p in law:
        t = h*y
        u = 2-2*mp.cos(t)
        w = u-2*b*mp.sin(t)+b*b
        expected[0] -= p*mp.sin(t)*w
        expected[1] += p*u**2
        expected[2] += p*w**2
    for q, w in zip((a, m4, sw), expected):
        assert abs(q-w) <= mp.mpf("1e-68")
    cost = sum(p*y for y, p in law)
    lower = (f[1].imag+2*mp.pi*max(a, 0)**4/m4/sw**2)/h
    assert lower <= cost+mp.mpf("1e-60")
    return mass*lower


def build(n, k, full, h, D, tau):
    """Construct the three positive pieces of the upper bound for X exponential."""
    r = 2*k-1
    exponent = r+1-mp.mpf(1)/r
    xs, C, w = designs[n, k, full]
    x = [mp.mpf(0)] + [real(y)*tau for y in xs]
    w, B = real(w)*tau, real(C)*tau
    tests = comparisons(n, full)
    assert abs(max(abs(x[i]+x[j]+x[i+j]) for i, j in tests)-tau) < mp.mpf("1e-80")
    # Compute the remaining even Taylor coefficients independently.
    vand = mp.matrix([[mp.mpf((-1)**l*j**(2*l))/factorial(2*l)
                       for l in range(k)] for j in range(n+1)])
    targets = mp.matrix([x[j]-(-1)**j*w-(-1)**k*B*j**(2*k)/factorial(2*k)
                         for j in range(n+1)])
    even = mp.lu_solve(vand[:k, :], targets[:k, :])
    assert mp.norm(vand*even-targets) < mp.mpf("1e-80")
    b = B/D*h**(-mp.mpf(1)/r)
    p = D/b**r
    m = [factorial(j)-p*b**j+(0 if j % 2 else even[j//2]*h**(exponent-j))
         for j in range(r+1)]
    bulk = gauss(m)
    c = bulk[-1][0]
    law = bulk+[(b, p)]
    if w:
        law.append((mp.pi/h, w*h**exponent))
    R = 2*mp.pi/h
    assert all(mass > 0 and point < R+c for point, mass in law)
    assert abs(sum(mass for _, mass in law)-1) < mp.mpf("1e-80")
    rival = [((c-z) % R, mass) for z, mass in law]
    # Test on the reflected, positive energies, not on a Taylor surrogate.
    f = [1/(1-mp.j*j*h) for j in range(n+1)]
    g = [sum(weight*mp.exp(-mp.j*j*h*y) for y, weight in rival) for j in range(n+1)]
    error = test_error(f, g, full)
    mean = sum(y*p for y, p in rival)
    limiting = gauss([mp.mpf(factorial(j))-(D if j == r else 0) for j in range(r+1)])
    base = limiting[-1][0]-1
    limit = base+2*mp.pi*D**(r+1)/B**r
    # q(x)=(x-c)+b0, b0=s+v/s, for k=2.
    lower = None
    if k == 2:
        b0 = h*(base+1/base)
        lower = check_at(rival, h, b0)
        if n == 3 and full:
            # At this optimum 1/8 of the fourth-order error is at pi.
            # The unfiltered two-frequency certificate must lose that part.
            old_limit = base+(limit-base)*(mp.mpf(7)/8)**3
            assert abs(lower-old_limit) < 500*h**(mp.mpf(1)/3)
            lower = check_at(rival, h, b0, filtered=True)
    return error/h**exponent, mean, limit, lower


def main():
    with mp.workdps(375):
        s = mp.findroot(lambda x: 3*x**3-2*x**2+5*x-4, mp.mpf(".76"))
        D = 2-s+1/s
        t = (2*mp.pi*D**4/(1-s))**(mp.mpf(1)/3)
        print("three-date thresholds", mp.nstr(t/7, 16), mp.nstr(t/5, 16))
        for n, k, full in designs:
            C = real(designs[n, k, full][1])
            tau = t/C if k == 2 else mp.mpf(2)
            # For k=3 a fixed trial penalty is sufficient to test the construction.
            penalty = D if k == 2 else mp.mpf(4)
            results = []
            for power in (12, 24, 48):
                h = mp.mpf(10)**(-power)
                ratio, mean, limit, lower = build(n, k, full, h, penalty, tau)
                if k == 2:
                    assert abs(limit-1) < mp.mpf("1e-80")
                    assert abs(lower-limit) < 500*h**(mp.mpf(1)/3)
                results.append(max(abs(ratio/tau-1), abs(mean-limit)))
            assert results[-1] < mp.mpf("1e-7") and results[-1] < results[0]
            print(f"N={n}, k={k}, full={full}, C={mp.nstr(C, 6)}, "
                  f"worst error over ratio and cost at last h {mp.nstr(results[-1], 6)}")
        # Stay strictly under the true preparation budget with slightly more error.
        for full in (False, True):
            tau = t/(5 if full else 7)
            ratio, mean, _, lower = build(2, 2, full, mp.mpf("1e-18"), D, tau*mp.mpf("1.005"))
            assert lower <= mean < 1 and ratio < tau*mp.mpf("1.01")
            print("budget test", full, "relative error to threshold", mp.nstr(ratio/tau, 10),
                  "mean", mp.nstr(mean, 10), "lower", mp.nstr(lower, 10))


if __name__ == "__main__":
    main()
