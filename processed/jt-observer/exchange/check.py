"""Exact amplitudes of a reversible readout and two indistinguishable mixtures."""
from fractions import Fraction as Q
from itertools import product

I=range(4)
# Real gate multiplied by sqrt(2). The same gate acts on both parts of complex entries.
U=[[int(i//2==j%2)*(-1)**((i%2)*(j//2)) for j in I] for i in I]
def fmat(f):
    return [[f(i,j) for j in I] for i in I]

def measure(A):
    return sum(U[i][j]*A[j][k]*U[i][k] for i in (0,2) for j in I for k in I)/2

def dephase(A):
    return fmat(lambda i,j:A[i][j]*int(i//2==j//2))

def joint(A):
    return sum(A[i][i^2] for i in I)

def tr(A):
    return sum(A[i][i] for i in I)

def check():
    count=0
    for v in product(range(-3,4),repeat=4):
        if not any(v):
            continue
        m=sum(x*x for x in v)
        A=fmat(lambda i,j:Q(v[i]*v[j],m))
        D=dephase(A)
        assert tr(A)==tr(D)==1
        assert measure(A)==(1+joint(A))/2 and measure(D)==Q(1,2)
        # Equal mixture of identity and the relative sign, no pure environment.
        H=fmat(lambda i,j:A[i][j]*(1+(-1)**(i//2+j//2))/2)
        assert H==D
        # No change in any untouched memory entry.
        for i,j in product(range(2),repeat=2):
            assert A[i][j]+A[i+2][j+2]==D[i][j]+D[i+2][j+2]
        count+=1
    full=0
    for c,d in product((Q(i,10) for i in range(-10,11)),repeat=2):
        if c*c+d*d>=1:
            continue
        A=fmat(lambda i,j:(int(i==j)*(1+d*(-1)**(i//2+i%2))+c*int(i^2==j))/4)
        # The full-rank family has exactly uniform memory.
        for i,j in product(range(2),repeat=2):
            assert A[i][j]+A[i+2][j+2]==Q(int(i==j),2)
        assert measure(A)==(1+c)/2 and measure(dephase(A))==Q(1,2)
        assert (measure(A)+1-measure(dephase(A)))/2==Q(1,2)+c/4
        assert A[0][0]+A[3][3]==(1+d)/2
        full+=1
    print(count,"joint input rays, including correlations, and",full,"full-rank mixed sources.")

if __name__=="__main__":
    check()
