"""Exact coarse graining and the continuum modes on the same bins."""
from math import pi

import numpy as np
from numpy.polynomial.legendre import leggauss

from distance import close, path


def parameters(s,a,x):
    K = np.cosh(s)
    left = a*K*np.cosh(s*x)
    D = left+(1-a)*np.cosh(s*(1-x))
    dD = s*(a*K*np.sinh(s*x)-(1-a)*np.sinh(s*(1-x)))
    c = a*K*(1-a)*s*np.sinh(s)
    return left/D,D,dD,c


def from_cuts(m,s,a):
    """Solve for the matrix using only the cumulative-vector recurrence."""
    F,D,_,_ = parameters(s,a,np.linspace(0.,1.,m+1))
    w = np.sqrt(np.diff(np.r_[0.,F,1.]))
    V = np.triu(np.ones((m+2,m+2)))*w[:,None]
    Y = np.zeros_like(V)
    Y[:,0] = D[1]*V[:,1]/D[0]
    for i in range(1,m):
        Y[:,i] = (D[i-1]*V[:,i-1]+D[i+1]*V[:,i+1])/(2*D[i])
    Y[:,m+1] = np.cosh(s/m)*w
    Y[:,m] = Y[:,m+1] - (w-V[:,m-1])*D[m-1]/D[m]
    T = np.linalg.solve(V.T,Y.T).T
    close(T,T.T)
    close(np.triu(T,2),0.)
    assert np.min(np.diag(T,1))>0
    close(np.linalg.eigvalsh(T),np.r_[-np.cos(np.arange(m+1)*pi/m),np.cosh(s/m)])
    return T,w


def embed(s,a,m,r):
    assert m%r == 0
    w = from_cuts(m,s,a)[1]
    v = from_cuts(r,s,a)[1]
    idx = np.r_[0, 1+np.arange(m)//(m//r), r+1]
    Q = (idx[:,None]==np.arange(r+2)[None,:])*w[:,None]/v[None,:]
    close(Q.T@Q,np.eye(r+2))
    close(Q@v,w)
    return Q


def fold(T,k):
    P,V = np.eye(len(T)),T
    for _ in range(1,k):
        P,V = V,2*T@V-P
    return V


def grids():
    n = 0
    for s in (.26,1.5,3.):
        for a in (.08,.5,.81):
            for m in (12,24,36,60):
                T,w = from_cuts(m,s,a)
                ref,base = path(m+1,np.cosh(s/m),a)
                close(T,ref)
                close(w,base)
                for r in range(1,m):
                    if m%r:
                        continue
                    H,v = from_cuts(r,s,a)
                    U = embed(s,a,m,r)
                    close(fold(T,m//r)@U,U@H)
                    Q = embed(s,a,r,1)
                    close(U@Q,embed(s,a,m,1))
                    n += 1
    print(f"PASS {n} nested grids, exact folded operators and composed isometries")


def continuum():
    # All integrals include the endpoint atoms explicitly.
    x,mass = leggauss(160)
    mass = mass/2
    x = np.r_[0.,(x+1)/2,1.]
    freq = pi*np.arange(21)[:,None]
    n = 0
    for s in (.26,1.5,3.):
        for a in (.08,.5,.81):
            F,D,dD,c = parameters(s,a,x)
            rho = c/D**2
            mu = np.r_[a,mass*rho[1:-1],1-F[-1]]
            close(sum(mu),1.)
            lam = s*s+freq**2
            norm = np.where(freq>0,np.sqrt(2.),1.)/np.sqrt(c*lam)
            states = norm*(dD*np.cos(freq*x)+freq*D*np.sin(freq*x))
            deriv = norm*lam*D*np.cos(freq*x)
            close(states@mu,0.)
            close((states*mu)@states.T,np.eye(len(freq)))
            close((deriv[:,1:-1]*mu[1:-1])@deriv[:,1:-1].T,np.diag(lam[:,0]))
            close(-rho[0]*deriv[:,0],a*lam[:,0]*states[:,0])
            close(rho[-1]*deriv[:,-1],mu[-1]*lam[:,0]*states[:,-1])
            for m in (1,2,3,7,11):
                T,w = from_cuts(m,s,a)
                y = np.linspace(0.,1.,m+1)
                _,Dy,_,_ = parameters(s,a,y)
                # Integral of each normalized excited mode up to each cut.
                V = -norm*c*np.cos(freq*y)/Dy
                Z = np.diff(np.pad(V,((0,0),(1,1))),axis=1)/w
                close(Z@T,np.cos(freq/m)*Z)
                close(Z@w,0.)
                n += 1
    print(f"PASS {n} continuum grids, 21 modes each including aliases, form and atom conditions")


if __name__ == "__main__":
    grids()
    continuum()
