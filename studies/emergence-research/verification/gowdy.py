"""Independent Bessel evaluation of the passive Gowdy measurement and its inverse."""
import mpmath as m


def fundamental(k, z):
    r = k*z
    j, y = m.besselj(0, r), m.bessely(0, r)
    f = m.sqrt(z)*m.matrix([[j, y], [j/(2*r)-m.besselj(1, r), y/(2*r)-m.bessely(1, r)]])
    assert m.almosteq(m.det(f)*m.pi*k/2, 1)
    return f


def transfer(k, s, t):
    mat = fundamental(k, t)*fundamental(k, s)**-1
    assert abs(m.det(mat)-1) < m.mpf(10)**(8-m.mp.dps)
    return mat


def data(k, s, t):
    mat = transfer(k, s, t)
    (a, b), (c, d) = mat.tolist()
    p = a*a+b*b
    ps = a*b/(2*k*s**2)
    pt = 2*k*(a*c+b*d)
    return p, m.exp(-1/p), ps, pt


def jet(s, t):
    x, y = 1/s, 1/t
    c2 = (x**2-y**2)/8
    c4 = (-59*x**4+10*x**3*y-5*x**2*y**2+54*y**4)/256
    c6 = (19275*x**6-1956*x**5*y+594*x**4*y**2-420*x**3*y**3
          +507*x**2*y**4-18000*y**6)/16384
    return c2, c4, c6


def collision():
    def w(r):
        return ((2-r**3)/(r**3*(2*r-1)))**m.mpf('0.25')

    def test(r):
        return (5*r**2*(r**2+1)*w(r)**2+118*r**2)*w(r)**4-108

    r = m.findroot(test, (1, m.mpf('1.1')))
    a = w(r)
    scale = 4*a**3/((1-a**4)*m.pi)

    def pair(z):
        return 2*z/(scale*(1+z**2)), 2*z/(scale*(1-z**2))

    return *pair(a), *pair(r*a)


def direction_det(s, t):
    x, y = 1/s, 1/t
    return x**2*(x-y)**2*(101*x**4+70*x**3*y+49*x**2*y**2+71*x*y**3+87*y**4)/2048


def show(*x):
    print(*(m.nstr(v, 14) for v in x))


def check():
    m.mp.dps = 95
    s, t, u, v = collision()
    assert abs(t-s-m.pi) < m.mpf("1e-85") and abs(v-u-2*m.pi) < m.mpf("1e-85")
    print("Collision with durations pi, 2pi")
    show(s, t, u, v)
    a, b, c = jet(s, t)
    i, j, l = jet(u, v)
    assert abs(a-i)+abs(b-j) < m.mpf("1e-85")
    print("C2, C4, C6, other C6, bit gap coefficient")
    show(a, b, c, l, (c-l)/m.e)
    assert abs(c-l) > m.mpf("1e-4")
    print("k, scaled power gap, scaled bit gap, scaled determinant")
    for k in (1, 2, 4, 10, 100, 1000, 10**4, 10**5, 10**6):
        p, q, ps, pt = data(k, s, t)
        r, w, _, _ = data(k, u, v)
        _, _, ds, dt = data(2*k, s, t)
        gap, bit = (p-r)*k**6, (q-w)*k**6
        det = (ps*dt-pt*ds)*k**6*(-m.mpf(16)/3)
        show(k, gap, bit, det)
    assert abs(gap/(c-l)-1) < m.mpf("2e-8")
    assert abs(bit*m.e/(c-l)-1) < m.mpf("2e-8")
    assert abs(det/direction_det(s, t)-1) < m.mpf("2e-8")
    print("Scaled determinant target")
    show(direction_det(s, t))
    for s, t in ((s,t), (t,s), (u,v), (v,u), (m.mpf(2), m.mpf(2)+37*m.pi),
                 (m.mpf("0.28"), m.mpf("5.4")), (m.mpf("3"), m.mpf("0.25"))):
        z = min(s,t)
        for k in (1, 4, 25, 100, 381, 10**5, 10**6):
            p, q, ps, pt = data(k, s, t)
            d = k**2*(p-1) - (m.cos(2*k*(t-s))/s**2-1/t**2)/8
            assert abs(d)*k <= abs(t-s)/(2*z**4)+1/(8*s**3)
            assert 0 < q < 1 and p > 0
        if abs(m.sin(t-s)) < m.mpf('1e-80'):
            a, b, c = jet(s,t)
            assert abs((p-1-a/k**2-b/k**4)*k**6/c-1) < m.mpf('2e-8')
    print("PASS independently evaluated Bessel solutions")


if __name__ == "__main__":
    check()
