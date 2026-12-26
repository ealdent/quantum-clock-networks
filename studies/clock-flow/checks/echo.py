"""Independent checks of the recurring family, echo costs and two time scales."""
import mpmath as m

m.mp.dps = 65


def upper(a):
    return m.matrix([[1, a], [0, 1]])


def lower(c, b):
    return m.matrix([[1, 0], [c*b, 1]])


def factor(a, b, c):
    r = c*a*b
    k = 1+r+r*r
    return lower(c, -b*r/k) * m.diag([k, 1/k]) * upper(a*r/k)


def gaussian(n, c, a, b, p, ell):
    x = n/p
    y = ell/(p*m.sqrt(c))
    z = x-1j*y
    j = z-1j*a
    v = 1+1j*b*c*z
    A = z-1j*a*v
    B = 1+1j*b*c*j
    # Integrate the two transported radial Gaussians, then check the polynomial.
    den = j.conjugate()*v+B.conjugate()*A
    r = a*b*c
    delta = r*r*x-1j*(r*r*y+a*r+b*c*r*(x*x+y*y)+2*r*y)
    assert m.almosteq(den, 2*x+delta, rel_eps=m.mpf("1e-55"))
    return (2*x/den)**(2*n)


def optimum(d, s):
    # Bisection of the log derivative. Also check both excluded ranges.
    a = s*m.sqrt(d)
    lo, hi = m.pi/2, +m.pi
    for _ in range(110):
        z = (lo+hi)/2
        if z*m.cot(z/2) > z*z/(a*a+z*z):
            lo = z
        else:
            hi = z
    x = z/s
    R = (1-m.cos(z))/(2*m.sqrt(d+x*x))
    for i in range(-500, 501):
        y = i*m.pi/(90*s)
        assert 1-m.cos(s*y) <= 2*R*m.sqrt(d+y*y)
    return x, R


for i in range(1, 81):
    a, b, c = m.mpf(i)/7, m.mpf(3)/(i+1), m.mpf(1)/(i+2)
    u, v = upper(a), lower(c, b)
    assert m.norm(upper(-a)*lower(c, -b)*u*v-factor(a, b, c)) < m.mpf("1e-59")
    gaussian(3+i, c, a, b, +m.pi, -b)

for d in map(m.mpf, ("0.1", "1", "3")):
    for tau in map(m.mpf, ("0.3", "1.0", "2.4")):
        s = 2*tau*tau
        x, R = optimum(d, s)
        p = m.sqrt(d+x*x)
        for ratio in map(m.mpf, ("0.1", "0.72", "1", "1.4")):
            E = ratio/R
            target = max(0, 1-ratio)
            for n in (10**4, 10**8, 10**14):
                c = d/(n*(n-1))
                t = tau/c**m.mpf("0.25")
                # Use two flags for the two packets and a third for the vacuum.
                g = sum(gaussian(n, c, t, t, p, ell) for ell in (-x, x))/2
                w = min(E/(2*p+c*n/p), 1/(2*p*R))
                assert 0 <= w <= 1 and w*(2*p+c*n/p) <= E+m.mpf("1e-60")
                amp = 1-w+w*g
                err = 2*m.sqrt(2*c*t**3*E)
                assert abs(amp)+err >= target
            assert abs(amp-target) < m.mpf("2e-5")

        # Fixed, unmodulated packet in p, tested through the exact matrix factor.
        for n in (100, 10**4, 10**7):
            c = d/(n*(n-1))
            t = tau/m.root(c, 3)
            W = factor(t, t, c)
            assert abs(W[0, 1]-tau**3) <= 2*m.root(c, 3)*tau**5
            assert abs(W[1, 0]/c+tau**3) <= 2*m.root(c, 3)*tau**5

print("80 matrix factorizations and Gaussian identities")
print("9 optimized dilation laws, 9009 price comparisons, 108 energy-capped echoes")
print("27 cubic-scale coefficient checks")
