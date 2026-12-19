"""Collective magnet in the fully symmetric subspace. No fitted parameters."""
import numpy as np
from scipy.linalg import eigh_tridiagonal
from scipy.special import gammaln, xlogy

def magnet(n,g):
    """Return eigenvalue of L, ordered y-axis, probabilities, and positive amplitudes.
    Restrict to the reflection-even block so a vanishing splitting cannot spoil parity."""
    assert n % 2 and n>=3 and g>0
    h=(n+1)//2
    k=np.arange(h,dtype=float)
    y=1-2*k/n
    w=2*g*np.sqrt((n-k)*(k+1))/n
    d=y*y
    d[-1]+=w[-1]
    a,v=eigh_tridiagonal(d,w[:-1],select='i',select_range=(h-1,h-1))
    f=abs(v[:,0])
    return a[0],y,f*f,f

def spin(n,g):
    lam,y,p,f=magnet(n,g)
    return dict(a=y@p,second=(y*y)@p,x=(lam-(y*y)@p)/(2*g),center=p[-1])

def moment_limit(lam,half=1800):
    """Dirichlet finite difference approximation to the continuum critical operator."""
    u=np.linspace(-10,10,2*half+1)[1:-1]
    b=4/(u[1]-u[0])**2
    e,f=eigh_tridiagonal(2*b+(lam+u*u/2)**2,np.full(len(u)-1,-b),select='i',select_range=(0,0))
    return e[0],abs(u)@(f[:,0]**2)

def entropy(p):
    t=np.clip(p,0,1)
    return -(xlogy(t,t)+xlogy(1-t,1-t))/np.log(2)

def purepair(p):
    return entropy((1-np.sqrt(np.maximum(0,1-p*p)))/2)
