"""Finite Gibbs checks for Appendix F. No sampling of histories."""
import numpy as np

def thermal(K):
    eig,U=np.linalg.eigh(K)
    p=np.exp(eig-eig.max())
    return (U*(p/p.sum()))@U.conj().T

def mat_norm(A):
    return np.linalg.norm(A,2)

def block(A,r,s):
    return A[2*r:2*r+2,2*s:2*s+2]

def monitor():
    rng=np.random.default_rng(27543)
    seen=0
    for _ in range(60):
        # Two labs, a and (a,b), with an additional two-level hidden system.
        W=rng.standard_normal((8,8))+1j*rng.standard_normal((8,8))
        K=(W+W.conj().T)/10
        L=mat_norm(K); B=L+np.sqrt(8)
        # Calibrated response identity comparing a spectral expression
        # with central differences for two distinct, centered scores.
        R=thermal(K)
        p,U=np.linalg.eigh(R)
        x,y=p[:,None],p[None,:]
        logmean=np.divide(x-y,np.log(x)-np.log(y),out=np.diag(p),where=x!=y)
        for vals in [[1,1,-1,-1],[1,-1,2,-2]]:
            S=np.diag(np.repeat(vals,2))
            h=2e-5
            def score(t):
                return np.trace(S@thermal(K+np.diag(np.log1p(t*np.diag(S))))).real
            var= np.trace(R@S@S).real-score(0)**2
            gap=var-(score(h)-score(-h))/(2*h)
            theory=np.sum(abs(U.conj().T@S@U)**2*((x+y)/2-logmean))
            assert abs(gap-theory)<1e-8
            assert np.linalg.norm(R@S-S@R)**2<=6*theory+1e-12
        # Independent, nonlinear and uncalibrated control terms.
        eps=rng.uniform(.001,.15)
        ca=rng.uniform(.6,1.7)
        cb=rng.uniform(.6,1.7,size=(2,1))
        joint={}
        for i in (0,1):
            for j in (0,1):
                root=np.array([1-eps,eps]) if i else np.array([.5,.5])
                leaf=np.array([[1-eps,eps],[1-eps,eps]]) if j else np.full((2,2),.5)
                ref=(root[:,None]*leaf).ravel()
                ctl=np.repeat((ca*np.log(root[:,None])+cb*np.log(leaf)).ravel(),2)
                G=K+np.diag(ctl)
                w=thermal(G)
                p=np.diag(w).real.reshape(-1,2).sum(1)
                x=ctl[::2]-np.log(np.sum(np.exp(np.linalg.eigvalsh(G))))
                assert np.all(abs(x)*np.sqrt(p)<=B)
                joint[i,j]=(w,p,x[0]-x[3],ref)
        w,pr,d,ref=joint[1,1]
        assert abs(d-joint[1,0][2]-joint[0,1][2]+joint[0,0][2])<1e-12
        z=np.sqrt(pr[3]*pr[0])
        t=max(z/np.sqrt(joint[ix][1][a]) for ix in [(1,0),(0,1),(0,0)] for a in (0,3))
        assert abs(d)*z<=6*B*t
        jnorm=mat_norm(block(K,3,0))
        lam=np.linalg.eigvalsh(block(w,0,0))[0]
        assert lam*jnorm<=abs(d)*z+2*L*np.sqrt(1-pr[0])
        assert lam>=np.exp(-L-B/np.sqrt(pr[0]))
        low=min(np.min(v[1]/v[3]) for v in joint.values())
        high=max(np.max(v[1]/v[3]) for v in joint.values())
        if high*2*eps<=.5:
            seen+=1
            assert jnorm<=np.exp(L+np.sqrt(2)*B)*(6*B*np.sqrt(high*4/low)+2*L*np.sqrt(high*2))*np.sqrt(eps)
    assert seen>0
    print('Gibbs: 120 response scores, 60 four-setting tests,',seen,'within the F3 small-error regime.')

def leaf():
    sigma_x=np.array([[0.,1.],[1.,0.]])
    sigma_z=np.diag([1.,-1.])
    k=.8
    for j in range(101):
        pa=np.array([j+1,101-j])/102.
        t=np.array([(j-47)/8,(67-j)/9])
        r=np.hypot(k,t)
        v=np.tanh(r)/r
        H=np.kron(np.eye(2),k*sigma_x)+np.kron(np.diag(t),sigma_z)
        H+=np.diag(np.repeat(np.log(pa)-np.log(2*np.cosh(r)),2))
        R=thermal(H)
        for i in range(2):
            M=block(R,i,i)/pa[i]
            assert abs(M[0,0]-.5*(1+t[i]*v[i]))<1e-12
            assert abs(M.trace()-1)<1e-12
            assert abs(np.trace(M@sigma_x)-k*v[i])<1e-12
    print('Gibbs: 101 conditional leaf models match both readout bases.')

if __name__=='__main__':
    monitor()
    leaf()
