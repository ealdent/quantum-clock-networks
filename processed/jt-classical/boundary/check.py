"""Exact checks in Q[sqrt(2), i]. No numerical ODE solution is used."""
from fractions import Fraction as F
from itertools import product

# real, sqrt(2), i, i*sqrt(2)
one = (F(1), F(0), F(0), F(0))
zero = (F(0),)*4


def add(*xs):
    return tuple(sum(y) for y in zip(*xs))


def scale(a, x):
    return tuple(a*t for t in x)


def mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a*e+2*b*f-c*g-2*d*h, a*f+b*e-c*h-d*g,
            a*g+2*b*h+c*e+2*d*f, a*h+b*g+c*f+d*e)


def star(x):
    a, b, c, d = x
    return (a, b, -c, -d)


def phase(a, k):
    q = one
    for u in (a, a+1, a+2):
        d = u*u+k*k
        q = mul(q, ((u*u-k*k)/d, 0, -2*u*k/d, 0))
    assert mul(q, star(q)) == one
    return q


def response(c, j, s, q):
    # Conditional state at fixed marker j and reference s = +/-1.
    a = scale(F(1,2), add(one,q))
    t = mul((0,F(1,4),0,0),add(one,scale(-1,q)))
    u = [[add(a,scale(-1,t)),scale(s,t)], [scale(s,t),add(a,t)]]
    r = [[F(1,2),(-1)**j*s*c/2], [(-1)**j*s*c/2,F(1,2)]]
    def entry(i,l):
        return add(*(scale(r[x][y],mul(u[i][x],star(u[l][y])))
                     for x,y in product(range(2),repeat=2)))
    return [entry(i,l) for i,l in product(range(2),repeat=2)]


def test(c, q0, q1):
    rows = [response(c, j, s, [q0,q1][j]) for j,s in product(range(2),[1,-1])]
    p,x,y,q = [scale(F(1,4),add(*z)) for z in zip(*rows)]
    assert x == y == zero
    assert add(p,q)==one
    assert add(p,scale(-1,q)) == scale(c*(q0[0]-q1[0])/4,one)
    return F(1,2)+(p[0]-q[0])/4


def main():
    n = 0
    for a,k,c in product([F(1),F(1081,1000),F(7,3)], [F(l,5) for l in range(1,13)],
                         [F(0),F(1,5),F(3,5)]):
        q0,q1 = phase(a,k),phase(a+4,k)
        assert test(c,q0,q1)==test(c,star(q0),star(q1))
        n += 2
    assert test(F(3,5),one,scale(-1,one)) == F(23,40)
    d = F(1,10000)
    assert 4*(16*d+d**2/2)/3 < F(11,5000)
    assert F(1,2)+F(3,5)*(2-F(8,1000))/16-F(11,10000) == F(717,1250)
    for j in range(101):
        v = F(j,100)
        a = 3*v*v-2*v**3
        assert 0 <= a <= 1
        assert 1-12*v*(1-v)/6 >= F(1,2)
    print(f'{n} exact phase and pointer comparisons, plus 101 constitutive samples.')
    print('Ideal 23/40. Certified lower-bound arithmetic 717/1250.')


if __name__=='__main__':
    main()
