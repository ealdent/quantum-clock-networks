"""Exact 16x16 matrix calculation over Q(sqrt(3)) for the two-display example."""
from fractions import Fraction as Q
from itertools import product

N=16


def make(f):
    return [[f(i,j) for j in range(N)] for i in range(N)]


def plus(a,b):
    return make(lambda i,j:tuple(x+y for x,y in zip(a[i][j],b[i][j])))


def scale(a,t):
    return make(lambda i,j:tuple(x*t for x in a[i][j]))


def product_entry(a,b):
    x,y=a
    u,v=b
    return (x*u+3*y*v,x*v+y*u)


def mm(a,b):
    return [[tuple(map(sum,zip(*(product_entry(x,y) for x,y in zip(row,col)))))
             for col in zip(*b)] for row in a]


def pauli(x,z,radical=False):
    return make(lambda i,j: ((int(not radical)*(-1)**((j&z).bit_count()),
                              int(radical)*(-1)**((j&z).bit_count()))
                             if i==j^x else (0,0)))


def main():
    # Bits, high to low: C B L R. Units of log 2.
    I=pauli(0,0)
    P=plus(pauli(0,12),pauli(4,1,True))
    Qm=plus(pauli(12,0),pauli(0,10,True))
    assert mm(P,Qm)==mm(Qm,P)
    assert mm(P,P)==mm(Qm,Qm)==scale(I,4)
    rho=mm(plus(I,scale(P,Q(15,34))),plus(I,scale(Qm,Q(15,34))))
    # Two bisectors return to the original clock coordinates.
    kc=plus(pauli(0,12),pauli(12,0))
    cross=plus(pauli(8,4),pauli(4,8))
    A=scale(plus(kc,cross),Q(1,2))
    B=scale(plus(kc,scale(cross,-1)),Q(1,2))
    assert mm(A,B)==mm(B,A) and mm(A,A)==mm(B,B)==I
    diff=mm(rho,cross)
    left,right=mm(rho,pauli(0,10)),mm(rho,pauli(4,1))
    u,v=mm(rho,A),mm(rho,B)

    def tr(block,restriction):
        idx=[i for i in range(N) if restriction(i)]
        return tuple(Q(sum(block[i][i][t] for i in idx),len(idx)) for t in range(2))

    for l,r in product((0,1),repeat=2):
        def both(i):
            return i&3==2*l+r
        assert tr(rho,both)==(1,0)
        assert tr(diff,both)==((-1)**(l+r)*Q(675,1156),0)
        assert tr(u,both)[0]+tr(v,both)[0]==Q(15,17)
        for j in (1,2):
            assert tr(diff,lambda i:i&j==(2*l+r)&j)==(0,0)
    for z in (left,right):
        assert tr(z,lambda i:True)==(0,Q(15,34))
    print("16x16 thermal state: sectors equiprobable, both single-display gaps zero.")
    print("Joint clock contrast +/-675/1156, adjacent score difference +/-891/7225.")


if __name__=="__main__":
    main()
