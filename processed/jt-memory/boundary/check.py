"""Exact Gaussian-rational matrix checks for stationary JT brane scattering."""
from fractions import Fraction as Q
from itertools import product

def cmul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def phase(a, k, n):
    z = (Q(1), Q(0))
    for h in range(n):
        d = a+h
        z = cmul(z, ((d*d-k*k)/(d*d+k*k), -2*d*k/(d*d+k*k)))
    assert z[0]**2+z[1]**2 == 1
    return z


def flip(r):
    return [[r[i^2][j^2] for j in range(4)] for i in range(4)]


def source(b, c, old):
    z = (1, 1, -1, -1)
    m = (1, -1, 1, -1)
    D = lambda i,j: int(i == j)
    r = [[(Q(D(i,j))+(b*m[i]*D(i^2,j)+c*z[i]*D(i,j) if old else
                       b*D(i^3,j)+c*z[i]*D(i^1,j)))/4 for j in range(4)] for i in range(4)]
    assert sum(r[i][i] for i in range(4)) == 1 and b*b+c*c<1
    assert sum(r[i][i^2]*m[i] if old else r[i][i^3] for i in range(4)) == b
    assert all(sum(r[2*a+i][2*a+j] for a in range(2)) == Q(i==j,2)
               for i,j in product(range(2),repeat=2))
    d = flip(r)
    p = [[(r[i][j]+d[i][j])/2 for j in range(4)] for i in range(4)]
    return r,p


def scatter(r, z):
    def elem(i,j):
        h = cmul(z[i], (z[j][0], -z[j][1]))
        return (h[0]*r[i][j], h[1]*r[i][j])
    return [[[sum(elem(2*a+i,2*a+j)[n] for a in range(2))
              for n in range(2)] for j in range(2)] for i in range(2)]


def contrast(r, p, z):
    m, n = scatter(r,z), scatter(p,z)
    assert all(m[i][i] == n[i][i] == [Q(1,2),0] for i in range(2))
    return (m[0][1][0]-n[0][1][0])/2


def main():
    cases = 0
    for a,k in product([Q(1),Q(1081,1000),Q(6,5),Q(7)], [Q(n,10) for n in range(1,41)]):
        for b,c in [(Q(3,5),Q(3,5)), (Q(4,7),Q(1,5)), (Q(0),Q(2,3))]:
            r,p = source(b,c,False)
            for K in [k,-k]:
                z = [phase(a,K,4*j+3*l) for j,l in product(range(2),repeat=2)]
                for j in range(2):
                    assert cmul(z[2*j],phase(a+4*j,K,3)) == z[2*j+1]
                assert contrast(r,p,z) == c*(phase(a,K,3)[0]-phase(a+4,K,3)[0])/8
                old,proj = source(b,c,True)
                assert scatter(old,z) == scatter(proj,z)
                cases += 1
    a = Q(1081,1000)
    k = Q(3463,1000)
    r,p = source(Q(3,5),Q(3,5),False)
    z = [phase(a,k,4*j+3*l) for j,l in product(range(2),repeat=2)]
    assert Q(649999,1000000) < Q(1,2)+contrast(r,p,z) < Q(13,20)
    assert Q(13,20) - Q(3,5)*Q(3,10)**2/8 == Q(2573,4000)
    print(f'{cases} exact brane phase and reduced-density checks. Rational example above 64.9999%.')
    print('Finite-cut and packet lower bound arithmetic verified at 2573/4000.')


if __name__ == '__main__':
    main()
