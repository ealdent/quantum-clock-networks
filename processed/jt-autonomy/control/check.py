"""Exact operator-control calibrations. No time coordinate or propagation step."""
from fractions import Fraction as Q
from itertools import product

def scores():
    n=0
    grid=[Q(i,10) for i in range(11)]
    for a,b,d,e in product(grid,repeat=4):
        r=max(1-a,b,1-d,e)
        diff=abs(a+b-d-e)
        assert diff <= 2*r
        if diff==2:
            assert r==1
        n+=1
    print(n,"calibration bounds for arbitrary diagonal entries of effects.")

def mixing():
    count=0
    for i,j in product(range(51),range(11)):
        c=Q(j,10); z=Q(i,50)
        u,v=(1-z*z)/(1+z*z),2*z/(1+z*z)
        assert u*u+v*v==1
        # Original marker dephased in X. Its lost part is diagonal Z.
        # Only the one-excitation subspace rotates.
        e=[1,v*v,u*u,0]
        diff=c*(e[0]+e[1]-e[2]-e[3])/4
        assert Q(1,2)+diff/2==Q(1,2)+c*v*v/4
        assert max(1-e[0],e[1],1-e[2],e[3])==v*v
        count+=1
    print(count,"coherent charge-conserving rotations at the bound.")

def phases():
    count=0
    for i,j,k in product(range(11),repeat=3):
        c=Q(i,10)
        p,q=Q(j,10), Q(k,10)
        assert c*(p+1-p-q-(1-q))==0
        count+=1
    print(count,"conditional memory basis changes with zero signal.")

if __name__=="__main__":
    scores()
    mixing()
    phases()
