"""Finite and exact-arithmetic regressions for pp. 3, 6, 8 and 20."""
from itertools import product
from math import lcm
from fractions import Fraction as F
from collections import Counter
import numpy as np

bits=(0,1)
def env(a,b,c):
    return (1-b)*c,(1-c)*a,(1-a)*b
def wiring(dirs,flip):
    # A and B receive x and y, respectively. A second input controls A first
    # output, B first input controls B second output. Unused outputs zero.
    w=0
    for x,y,z,t in product(bits,repeat=4):
        a,b,c,d=z^flip,0,0,y
        w+= (y==a if dirs[0]==0 else x==b) and (t==c if dirs[1]==0 else z==d)
    return F(w,4)  # two uniform source bits
def check():
    triples=list(product(bits,repeat=3))
    for a,b,c in product(list(product(bits,repeat=2)),repeat=3):
        assert sum(env(a[x],b[y],c[z])==(x,y,z) for x,y,z in triples)==1
    for flip in bits:
        results=[wiring(ds,flip) for ds in product(bits,repeat=2)]
        assert sum(results)/4==F(5-2*flip,4) and results[0]==results[-1]==1
    print("All 64 binary local settings and two repeated direction mixtures passed")
    for n in range(2,13):
        eps=F(1,n+1)
        ys=[[F(0) if i==k else n*eps/(n-1) for i in range(n)] for k in range(n)]
        assert all(sum(x)/n==eps for x in zip(*ys))
        assert sum((v-eps)**2 for row in ys for v in row)/n==n*eps**2/(n-1)
    print("Exact scalar memory saturation passed for 2 to 12 laboratories")
    # Work independently by flux set intersection, including zero cost two.
    checks=0
    for n in range(2,6):
        for gaps in product(range(1,6),repeat=n):
            fs=[{i*g for i in range(1,2*n+1)} for g in gaps]
            actual=min([2*n]+[sum(f//g for g in gaps) for f in set.intersection(*fs)])
            assert actual==min(2*n,sum(lcm(*gaps)//g for g in gaps))
            checks+=1
    print(f"Integer thresholds passed for {checks} labelled gap profiles")
    I=np.eye(2); Z=np.diag([1.,-1.]); zz=np.kron(Z,Z)
    rho0=(np.eye(16)+np.kron(I,np.kron(zz,I)))/16
    rho1=(np.eye(16)+np.kron(Z,np.kron(np.eye(4),Z)))/16
    w=np.zeros((2,16,16,2),complex)
    for b,rho in enumerate([rho0,rho1]):
        w[b,:,:,b]=np.diag(np.sqrt(np.diag(rho)))
    w=w.reshape(2,-1)
    K=np.array([[0,.5],[.5,0]])
    H=np.diag([0,1])
    psi=np.array([[1,1],[1,-1]])@w/2
    assert np.allclose(H@psi+(psi@w.T)@K@w,psi/2)
    for t in np.linspace(0,2*np.pi,51):
        v=(np.array([1,np.exp(1j*t)])@psi).reshape(16,-1)
        v/=np.linalg.norm(v)
        assert np.allclose(v@v.conj().T,np.cos(t/2)**2*rho0+np.sin(t/2)**2*rho1)
    print("Exact-direction eigenstate and 51 conditional angle marginals passed")
if __name__=="__main__": check()
