"""Direct Gibbs checks, noncollective basis vs total-spin blocks.
Includes a test of the exact entropy cost in relative-spin measurements."""
from model import spin,entropy,magnet
import numpy as np
from scipy.optimize import brentq
from scipy.linalg import eigh_tridiagonal,eigh
from scipy.special import gammaln,logsumexp
from scipy.stats import hypergeom
from functools import reduce
from math import comb

def gibbs(n,g,beta):
    all_log_weights=[]
    all_abs=[]
    for j2 in range(1,n+1,2):
        # j2 = 2J, normalized by full N
        k=np.arange(j2+1,dtype=float)
        y=(j2-2*k)/n
        d=-n*(y*y)/2
        x=-g*np.sqrt((j2-k[:-1])*(k[:-1]+1))
        vals,U=eigh_tridiagonal(d,x)
        r=(n-j2)//2
        mult=comb(n,r)-(comb(n,r-1) if r else 0)
        all_log_weights.extend(np.log(float(mult))-beta*vals)
        all_abs.extend(abs(y)@(U*U))
    lz=logsumexp(all_log_weights)
    return np.exp(all_log_weights-lz)@all_abs,lz

def dense(n,g,beta):
    x=np.array([[0,1],[1,0.]],float)
    v=np.array([1-2*i.bit_count()/n for i in range(2**n)])
    F=-np.diag(n*v**2/2)
    for i in range(n):F-=g*reduce(np.kron,[x if j==i else np.eye(2) for j in range(n)])
    e,U=eigh(F)
    lz=logsumexp(-beta*e)
    return abs(v)@(U*U)@np.exp(-beta*e-lz),lz
def order(g,b):
    if b<=1:return 0.
    s=brentq(lambda x:np.tanh(b*x)-x,1.e-8,1.)
    return np.sqrt(max(0,s*s-g*g))
for n in (3,5,7):
    for g in (.0,.2,.7,1.15):
        for b in (.5,1,1.6,2.5):
            assert np.allclose(gibbs(n,g,b),dense(n,g,b),atol=5.e-11,rtol=0)
print("48 exact finite Gibbs comparisons (floating-point arithmetic)")
for g,b in ((.3,.8),(.6,1.5),(.8,2),(.93,1.3)):
    values=[gibbs(n,g,b)[0] for n in (31,101,201,401)]
    print('g=%.2f beta=%.2f  a(31,101,201,401)='% (g,b),*[round(z,5) for z in values],
          'limit %.6f'%order(g,b))
    assert abs(values[-1]-order(g,b))<.13
for n in (3,51,201):
    for g in (.2,.55,1.,1.3):
        _,y,p,_=magnet(n,g)
        a=y@p
        mult=np.array([np.log2(float(comb(n,k))) for k in range(len(y))])
        H=1+p@mult-np.sum(p*np.log2(np.maximum(p,1.e-300)))
        assert n-H>=n*(1-entropy((1+a)/2))-1-1e-10
        for r in (1,n//3,n):
            # odd sample size, sign misidentification from a positive branch
            r-=int(r%2==0)
            error=p@hypergeom.cdf((r-1)//2,n,n-np.arange(len(y)),r)
            if r==1:np.testing.assert_allclose(error,(1-a)/2,atol=2e-12)
            if r==n:assert error==0
            assert error<=.5+1.e-10
print('12 Shannon cost checks and 36 hypergeometric observer checks passed')
