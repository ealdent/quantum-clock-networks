"""Independent matrix and sampling checks. Uses NumPy, no numerical optimizers."""
import numpy as np
from itertools import product
from math import prod
rng=np.random.default_rng(62687)
I=np.eye(2); X=np.array([[0,1],[1,0.]])
Y=np.array([[0,-1j],[1j,0]])
Z=np.diag([1.,-1]); pauli=[X,Y,Z]
def kron(*a):
    z=1
    for t in a:z=np.kron(z,t)
    return z
def randomU(n):
    z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    return np.linalg.qr(z)[0]
def triple():
    # Nonorthogonal local axes are not supplied. Match Hermitians by
    # subtracting their actions on all occupied columns, restricting to traceless terms.
    n=3; k=0
    for _ in range(80):
        U=[randomU(2) for _ in range(n)]
        phi=kron(*[u[:,0] for u in U]) + kron(*[u[:,1] for u in U])*.7j
        local=[[kron(*(A if j==i else I for j in range(3))) for A in pauli] for i in range(n)]
        cols=np.stack([[A@phi for A in ops] for ops in local])
        mat=np.block([[cols[0].T,-cols[1].T,np.zeros_like(cols[2].T)],
                      [cols[0].T,np.zeros_like(cols[1].T),-cols[2].T]])
        val=np.linalg.svd(np.r_[mat.real,mat.imag],full_matrices=False)
        assert sum(val.S<1e-9)==1
        v=val.Vh[-1].reshape(3,3)*np.sqrt(3)
        for j in range(3):
            actual=sum(x*y for x,y in zip(v[j],pauli))
            expected=U[j]@Z@U[j].conj().T
            assert np.isclose(abs(np.trace(actual@expected)),2)
            k+=1
    print('Recovered',k,'fragment axes up to sign in 80 independently rotated coherent triples.')
def flip():
    # Algebra B = direct sum of M_b acting identically on p+m copies;
    # unitary under test belongs to the commutant of B in the full block.
    for _ in range(140):
        b=rng.integers(1,5,size=4)
        p,m=rng.integers(1,5,size=(2,4))
        W=sum(b*(p+m));fail=0.;cov=0.
        for d,a,c in zip(b,p,m):
            h=min(a,c)
            order=list(range(a+c))
            for i in range(h):order[i],order[a+i]=order[a+i],order[i]
            U=randomU(a+c)
            F=kron(I if d==2 else np.eye(d),U@np.eye(a+c)[order]@U.conj().T)
            D=kron(np.eye(d),U@np.diag([1]*a+[-1]*c)@U.conj().T)
            T=kron(randomU(d),np.eye(a+c))
            assert np.allclose(F@T,T@F)
            fail+=np.linalg.norm(D+F@D@F.conj().T,'fro')**2/4
            cov+=np.sign(a-c)*np.trace(D).real
        err=np.dot(b,abs(p-m))/W
        assert np.allclose([fail/W,cov/W],err)
    print('140 noncommuting protected-algebra examples matched the optimum and trace bias.')
def skew():
    # A quantum hidden chamber with individually invisible feedback in the mean.
    # For either sign, products of two independent parity tests expose the issue.
    axes=[randomU(2) for _ in range(3)]
    d=[a@Z@a.conj().T for a in axes]
    q=kron(*d);rho=[(np.eye(8)+s*.72*q)/8 for s in [-1,1]]
    means=[np.trace(w@q).real for w in rho]
    assert np.allclose(means,[-.72,.72])
    assert np.isclose(np.mean(means),0) and np.isclose(np.mean(np.square(means)),.72**2)
    print('Common hidden sign: first moment 0, second moment',round(np.mean(np.square(means)),5))
def typical():
    # Squared amplitudes of a Haar state, grouped by rank-r sectors.
    Q=256
    for r in [1,8,64,512,4096]:
        samples=rng.gamma(shape=r,size=(2000,Q));w=samples/samples.sum(axis=1,keepdims=True)
        tv=np.mean(abs(w-1/Q).sum(axis=1)/2)
        low=np.median(w.min(axis=1)*Q)
        high=np.median(w.max(axis=1)*Q)
        assert tv<.5*np.sqrt((Q-1)/(Q*r+1))
        print('Rank %4d   mean TV %.5f, median min and max relative probability %.4f %.4f'%(r,tv,low,high))
def mask():
    # Product-sign witnesses concealed entirely in correlations.
    # Compare exact algebraic signature with independent sums over output signs.
    for n in [2,3,4]:
        loc=list(product([-1,1],repeat=n))
        strengths=np.arange(1,n+1)/(n*(n+1))
        coefficients=np.zeros(n)
        for x in loc:
            p=[]
            for y in loc:
                port=np.array([x[i]*prod(y[:i]+y[i+1:]) for i in range(n)])
                r=(1+strengths@port)/(2**n)
                p.append(r)
                coefficients+=r*port/(2**n)
            assert np.isclose(sum(p),1)
        assert np.allclose(coefficients,strengths)
        print('Hidden joint-only signal n',n,'witness bias %.10f'%prod(coefficients))
if __name__=='__main__':triple();flip();skew();mask();typical()
