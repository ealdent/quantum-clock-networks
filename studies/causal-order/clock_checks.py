"""Finite operational witness, switch, step isometry and weighted-branch checks."""
from itertools import permutations
from math import factorial, sqrt
import numpy as np

def cut_test():
    # Complete graph: vertex events, root excluded from the lab menu.
    cases=0
    for n in range(2,7):
        paths=[p for j in range(n+1) for p in permutations(range(n),j)]
        for mask in range(1<<n):
            inside=set(i for i in range(n) if mask>>i&1)
            for p in paths:
                expected=any(x not in inside and y in inside
                             for i,x in enumerate(p) for y in p[i+1:])
                for setting in (0,1):
                    z,marks=0,[]
                    for x in p:
                        if x in inside:
                            marks.append(z)
                        else:
                            z=setting
                    assert any(marks)==(expected and setting==1)
                cases+=1
    print(f"Bit protocol realizes the predicted joint violation on {cases} (route, subset) cases")


def step():
    I=np.eye(2)
    X=np.array([[0.,1.],[1.,0.]])
    Z=np.diag([1.,-1.])
    for second,answer in [(Z,-1.),(X,1.)]:
        psi=np.array([1.,0.])
        ctl=np.r_[second@X@psi,X@second@psi]/np.sqrt(2)
        swap=np.kron(X,I)
        rho=np.outer(ctl,ctl)
        np.testing.assert_allclose(np.trace(rho@swap),answer)
        rho[:2,2:]=rho[2:,:2]=0
        assert np.trace(rho@swap)==0.
    print("Coherent route swap has expectation -1 or +1, dephased swap zero")
    n=5
    gates=(X,Z,I,(X+Z)/sqrt(2),X@Z)
    v=np.array([1.,0.])
    for q in range(n):
        words=list(permutations(range(n),q))
        children=list(permutations(range(n),q+1))
        F=np.zeros((2*len(children),2*len(words)))
        for i,p in enumerate(children):
            j=words.index(p[:-1])
            F[2*i:2*i+2,2*j:2*j+2]=gates[p[-1]]
        np.testing.assert_allclose(F.T@F,(n-q)*np.eye(2*len(words)),atol=1e-12)
        v=F@v/sqrt(n-q)
        np.testing.assert_allclose(np.sum(v.reshape(-1,2)**2,axis=1),1/len(children))
    print("All layer isometries on K6 checked with five vertex gates")


def gap():
    # One reference's radial sector, with a correct blank seed. Rayleigh
    # quotient of the centered linear test and smallest positive eigenvalue.
    for n in range(2,51):
        nu2=np.array([1.]+[1/n]*(n-1)+[1.])
        count=np.array([factorial(n)//factorial(n-q) for q in range(n+1)],dtype=float)
        w=nu2/count
        c=1/(1/w[1:]+1/w[:-1])
        tail=np.cumsum(nu2[::-1])[::-1][1:]/count[1:]
        assert np.all(tail <= 6*n*c*(1+1e-12))
        L=np.diff(np.eye(n+1),axis=0)/np.sqrt(nu2)
        H=L.T@np.diag(c*count[1:])@L
        v=np.sqrt(nu2)*(np.arange(n+1)/n-.5)
        gap=np.linalg.eigvalsh(H)[1]
        assert 1/(1+12*n*n)-1e-11<=gap<=v@H@v/(v@v)+1.e-11<=6/n**2+2.e-11
        np.testing.assert_allclose(H@np.sqrt(nu2),0.,atol=1.e-12)
    print("Weighted radial sector and descendant inequalities checked at n=2..50 (not a full gap proof)")


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without -O")
    cut_test()
    step()
    gap()
