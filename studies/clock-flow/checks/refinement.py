"""Compare bare stationary equations, exact closure, spectral exponentials
and scalar phase diagnostics without assuming the latter imply the former."""
import numpy as np
from scipy.linalg import expm

from links import anchored
from resonance import bare, close
from wiring import block


def probe(t,p,v):
    # Use the continuous lift from x=0 near each of the two test energies.
    return np.angle(1+p*v*(t+1j)).sum()


def certificate(t,p,r):
    z = p*r
    h = t*z
    d = (1+h)**2+z**2
    q = (1-h)**2+z**2
    cap = probe(t,p,r)-probe(t,p,-r)
    assert cap < np.pi/2 and np.all(h*h + z*z <= 1)
    exact = p @ (1/d+1/q-2/(1+z*z))
    # Estimate both slopes independently by symmetric differences.
    eps = min(1.e-5, .0001*(1-np.max(abs(h))))
    deriv = sum((probe(t,p,x+eps)-probe(t,p,x-eps))/(2*eps) for x in [r,-r])
    np.testing.assert_allclose(deriv-2*p @ (1/(1+z*z)),exact,rtol=3.e-7,atol=2.e-9)
    D = p @ ((h*h+z*z)/np.minimum(d,q))
    res = p @ (z*z)
    score = 3*exact+2*res
    B = 2*r*np.sqrt(score)+4*r*np.sqrt(res)
    assert -1.e-13<exact<=6*D+1.e-12 and D<=score+1.e-12
    return D, score, B


def random_contraction(rng,n):
    a = rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))
    a = a+a.conj().T
    return a/np.linalg.norm(a,2)


def palindrome(rng,n,m,damp):
    # N=2n+1. Mirror the contacts with the opposite offset AND operator.
    # The inverse kernel remains nonsingular and the cut product is identity.
    r = .47
    N = 2*n+1
    w = rng.uniform(.45,1,n)
    p = np.r_[1.,w,w[::-1]]/(1.+2*w.sum())
    a = rng.uniform(-damp,damp,n)
    t = np.r_[0.,a,-a[::-1]]/(p*r)
    A = np.array([random_contraction(rng,m) for _ in range(n)])
    F = np.concatenate([np.zeros((1,m,m)),A,-A[::-1]])
    D, score, B = certificate(t,p,r)
    I = np.eye(m)
    U, V = I,I
    actual = []
    ideal = []
    for j in range(N):
        ideal.append(V)
        L = p[j]*r*F[j]
        X = np.linalg.solve(I+(t[j]-1j)*L,U)
        actual.append(X)
        U = (I+(t[j]+1j)*L) @ X
        V = expm(2j*L) @ V
        assert np.linalg.norm(U-V,2)<=B+1.e-12
    close(U,I)
    close(V,I)
    # Direct, simultaneous Hamiltonian solve in a nonuniform bare clock.
    H = bare(t,1.,range(N-1))/np.sqrt(np.outer(p,p))
    M = block(H,r*F)
    Y = anchored(M,m)*np.sqrt(p[0])
    close(Y,np.sqrt(p)[:,None,None]*actual)
    Q = np.sqrt(p)[:,None,None]*ideal
    diff = np.linalg.norm((Y-Q).reshape(-1,m),2)
    assert diff <= np.sqrt(D)+B+1.e-12
    assert diff**2 <= 2*score+2*B**2+1.e-12


def runaway(n):
    # Exactly two poles approach the tested energy from outside the band.
    # The input and inverse gates compensate, so a true closed solution exists.
    r = .4
    p = np.ones(n)/n
    h = 1-n**(-.75)
    t = np.zeros(n)
    t[1:3] = np.array([-h,h])*n/r
    D, _, _ = certificate(t,p,r)
    err = abs(probe(t,p,r)-r)
    # Rest of the sites are passive. For the two large terms use opposite
    # physical signs. Their raw intensity has the same value.
    rho = 1/((1-h)**2+(r/n)**2)
    prob = 2*rho/(n-2+2*rho)
    if n<=257:
        H = bare(t,1.,range(n-1))/np.sqrt(np.outer(p,p))
        V = np.zeros(n)
        V[1],V[2] = r,-r
        Y = anchored(H+np.diag(V)).ravel()
        close(np.abs(Y[1:3])**2,[rho,rho])
        close((abs(Y[1:3])**2).sum() / np.vdot(Y,Y).real,prob)
    return err,D,prob


def test_autonomous():
    # Fixed generator on forward half and exact inverse on the second half.
    F = np.array([[.3,.6j],[-.6j,-.3]])
    r = .45
    previous = np.inf
    for n in [8,16,32,64,128,256]:
        p = np.ones(2*n+1)/(2*n+1)
        D, _, B = certificate(np.zeros(len(p)),p,r)
        G = (np.eye(2)+1j*r*p[1]*F) @ np.linalg.inv(np.eye(2)-1j*r*p[1]*F)
        actual = np.linalg.matrix_power(G,n)
        target = expm(2j*r*F*p[1:n+1].sum())
        err = np.linalg.norm(actual-target,2)
        assert err < previous*.32 and err < B and D < p.max()**2
        previous = err


if __name__ == "__main__":
    seed = np.random.default_rng(54413)
    for n in [2,4,8,16]:
        for m in [2,3,5]:
            for damp in [0., .05,.35]:
                palindrome(seed,n,m,damp)
    print("PASS 36 complete stationary histories, dimensions 2/3/5, all prefixes and weighted displays")
    test_autonomous()
    bad = np.array([runaway(n) for n in [65,257,1025,4097,16385]])
    assert np.all(np.diff(bad[:,0])<0) and np.all(np.diff(bad[:,1])>0)
    assert np.all(np.diff(bad[:,2])>0) and bad[-1,2]>.99
    print("PASS 6 fixed-generator refinements, 5 two-site concentration controls")
    print("At N=16385, endpoint half-phase error %.4f, two-site mass %.4f" % (bad[-1,0],bad[-1,2]))
