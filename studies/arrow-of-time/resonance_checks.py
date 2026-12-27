"""Exact occupancy enumeration and clock-dephased small density matrices."""
from itertools import combinations_with_replacement,product
from math import gcd
import numpy as np

def witness(freq):
    vals={}
    for x in product([0,1],repeat=len(freq)):
        e=sum(a*b for a,b in zip(freq,x))
        par=sum(x)%2
        if e in vals and vals[e]!=par:
            return True
        vals[e]=par
    return False
def relation(freq):
    return any(sum(s)%2 and not sum(a*b for a,b in zip(freq,s))
               for s in product([-1,0,1],repeat=len(freq)))
def traced(freq,sign,m=.8):
    # limiting seed of Section 8 in X basis. L = |+x><-x|.
    g=np.sqrt(1-m*m)
    rho=np.array([[1.]])
    for _ in freq:
        rho=np.kron(rho,np.array([[1-g,1j*sign*m],[-1j*sign*m,1+g]])/2)
    e=np.array(list(product([0,1],repeat=len(freq))))@np.asarray(freq)
    return np.where(e[:,None]==e[None,:],rho,0)
n=w=p=0
for d in range(1,7):
    for f in combinations_with_replacement(range(1,7),d):
        z=witness(f)
        assert z==relation(f)
        assert z==(np.max(abs(traced(f,1)-traced(f,-1)))>1.e-12)
        if z:
            assert d>=3
            assert any((k//gcd(*f))%2==0 for k in f)
        n+=1;w+=int(z)
for a,b in combinations_with_replacement(range(1,13),2):
    k=gcd(a,b); r,s=a//k,b//k
    if r%2==s%2: continue
    assert r*a==a*r and s*a==r*b and (s+r)%2==1
    # Diophantine test across counts, including all smaller fragments.
    assert all(u*a!=v*b for u in range(1,s+1) for v in range(1,r+1) if u+v<r+s)
    p+=1
print(f'{n} frequency multisets, {w} with odd resonances; direct reduced states agree with criterion.')
print(f'{p} opposite parity two-species constructions checked, including minimal size.')
for m in (.025,.1,.32,.54,.8,.99):
    plus=traced((1,1,2),1,m)
    minus=traced((1,1,2),-1,m)
    distance=sum(abs(np.linalg.eigvalsh(plus-minus)))/2
    np.testing.assert_allclose(distance,m**3/4,rtol=0,atol=1.e-12)
    np.testing.assert_allclose(plus[1,1]+plus[6,6],m*m/4,atol=1.e-12)
    for t in np.arange(64)*np.pi/32:
        for sign in (1,-1):
            z1=1j*sign*m*np.exp(1j*t)
            z2=1j*sign*m*np.exp(2j*t)
            for u,v,w,x in product([-1,1],repeat=4):
                a=z1+(u+1j*v)*m/8
                b=z2+(w+1j*x)*m/8
                assert sign*(a*a*b.conjugate()).imag>0
print('Six optimal three-cell trace distances and 12288 decision-rule corner tests passed.')
