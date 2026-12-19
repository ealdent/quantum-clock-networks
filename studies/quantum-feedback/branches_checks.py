"""Exact finite diagnostics for the exchangeable process argument."""
from itertools import product
from fractions import Fraction as Q
from math import factorial
def test(n):
    # Expand I+gamma sum_i s_i O_i prod_{j!=i} I_j in each copy.
    # -1 is identity. A sign survives averaging iff it is used evenly.
    # We track which labelled terms can survive, counting multiplicities.
    counts={(0,)*n:1}
    for k in range(1,2*n+1):
        nex={}
        for word,cnt in counts.items():
            for j in range(-1,n):
                v=tuple(v+(i==j)for i,v in enumerate(word))
                nex[v]=nex.get(v,0)+cnt
        counts=nex
        assert sum(counts.values())==(n+1)**k
        relevant=sum(v for w,v in counts.items() if min(w)>0 and all(x%2==0 for x in w))
        if k<2*n:assert relevant==0
        else: assert relevant==factorial(2*n)//2**n
    for powers in product(range(1,3),repeat=n):
        val=sum(__import__('math').prod(s**p for s,p in zip(sign,powers))for sign in product((-1,1),repeat=n))
        assert val==(2**n if all(v==2 for v in powers) else 0)
    g=Q(1,n)
    a=[g*int(i!=0)for i in range(n)]
    m=sum(a)/n
    var=sum((x-m)**2 for x in a)/n
    assert var*(n-1)==m*m
    print('Labs',n,'first possible signed conflict',2*n,'contributing strings',relevant,'covariance bound saturated',var)
if __name__=='__main__':
    for n in range(2,7):test(n)
