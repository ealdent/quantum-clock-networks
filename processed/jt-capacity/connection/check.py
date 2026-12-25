"""Exact rational controls for strain coupling. No time stepping."""
from fractions import Fraction as F
from itertools import product
from math import comb


def mul(p,q):
    # Pauli transfer coordinates. Opposite control signs flip the
    # longitudinal projection of a transported X, leaving X,Y unchanged.
    a,b,c,d=p
    e,f,g,h=q
    return (a*e-b*f-c*g-d*h, a*f+b*e-c*h+d*g,
            a*g+b*h+c*e-d*f, a*h-b*g+c*f+d*e)


def orient(u):
    a,b,c,d=u
    return (a,-b,-c,d)


def X(u):
    a,b,c,d=u
    return (a*a+b*b-c*c-d*d,2*(b*c-a*d),2*(b*d+a*c))


def unit(t,w):
    d=1+t*t+w*w
    return ((1-t*t-w*w)/d,F(0),2*t/d,2*w/d)


def main():
    q=F(3,5)
    vals=[F(i,4) for i in range(-3,4)]
    n=0
    for s,t,w in product(vals, repeat=3):
        u=mul(unit(s,t),unit(w,w*w))
        assert sum(v*v for v in u)==1
        x,y,z=X(u)
        assert X(orient(u))==(x,y,-z) and x*x+y*y+z*z==1
        # Marker dephasing kills conditional c.
        for c in [F(0),q]:
            avg=tuple(sum(c*a*X(u if a>0 else orient(u))[i]/2
                          for a in (-1,1)) for i in range(3))
            assert avg==(0,0,c*z)
        # A stored sign A, reader M and reference B. Given either
        # B value the only dependence on the hypothesis is longitudinal.
        for b,l in product([-1,1],[q,F(0)]):
            avg=tuple(sum((1+l*a)*q*b*X(u if a*b>0 else orient(u))[i]/2
                          for a in (-1,1)) for i in range(3))
            assert avg==(q*b*x,q*b*y,q*l*z)
        n+=1
    print(n, 'unitary products, both control signs and two reader laws.')
    d0=F(1,10**8)
    eps=F(1,10**6)
    R=100
    for i in range(1,257):
        r=F(R*256,i)
        d=d0*R/r
        for s in [-1,1]:
            j=F(1,50)+(s-3)*d
            W=F(144,1000)**2/(4*j*j)-1+F(88,1000)/r**2+j*j/(4*r**4)
            assert W>=1
        # PSD checks: center of j-p times I, radius²=d²+d².
        assert (3*d)**2>2*d*d
        assert (F(1,50)-6*d)**2>5*d*d
        assert (F(1,50)-6*d)>0
    assert d0/(eps*R)==F(1,10000)
    assert F(1,2)+q*q*F(9999,10000)/4>F(58999,100000)
    print('256 spectral/pressure boxes and integrated error arithmetic.')
    # Stress budget for the cross-block: rank-one D=v v^t gives the
    # maximal possible cross norm at prescribed diagonal entries.
    for t in vals:
        for n in range(1,5):
            u=[t**i for i in range(1,n+1)]
            v=[F(comb(n,i),2**n) for i in range(n+1)]
            k=sum(x*x for x in u)
            l=sum(y*y for y in v)
            assert 4*sum((x*y)**2 for x in u for y in v)==4*k*l<=(k+l)**2
    print('28 cross-block controls.')
if __name__=='__main__':
    main()
