"""Independent floating-point model checks. They do not prove optimality."""
from itertools import product
from math import exp, log, pi, sqrt, sin
import numpy as np
from numpy.linalg import eigh, eigvalsh, norm
from scipy.integrate import quad
from scipy.optimize import brentq
from scipy.special import entr, softmax

rng = np.random.default_rng(29122026)
X = np.array([[0.,1.],[1.,0.]])
Z = np.diag([1.,-1.])


def entropy(M):
    return entr(np.maximum(eigvalsh(M), 0)).sum()


def density(d):
    U = rng.normal(size=(d,d))+1j*rng.normal(size=(d,d))
    W = U@U.conj().T
    return W/W.trace().real


def omega(t, H):
    return np.exp(1j*np.outer(t, H))


def conjugates(z, R):
    return z[:, :, None]*R*z.conj()[:, None, :]


def pure(v):
    return np.outer(v, v.conj())


def speed2(R, E):
    # QFI/4 including rank-deficient states.
    b, V = eigh(R)
    F = V.conj().T @ np.diag(E) @ V
    k = b[:, None]+b
    dif = b[:, None]-b
    return .5*np.sum((dif**2*abs(F)**2)[k>2e-14]/k[k>2e-14])


def capacity(L):
    return entr([(1+sqrt(max(0,1-4*(L/pi)**2)))/2,
                 (1-sqrt(max(0,1-4*(L/pi)**2)))/2]).sum()


def short_clocks():
    # Reconstruct the sender and the optimal mixed-state partner.
    E = np.array([-2., 0., 2.])
    R = pure(np.sqrt([9/32, 7/16, 9/32]))
    states = conjugates(omega([0., .5, 1.], E), R)
    chi = entropy(np.einsum("i,ijk->jk", [7/16, 1/8, 7/16], states))
    assert abs(speed2(R,E)-2.25) < 1e-12
    assert 1.0002996 < chi/log(2) < 1.0002999
    assert .93546 < capacity(1.5)/log(2) < .93548
    print(f"L=1.5. Stationary maximum {capacity(1.5)/log(2):.10f} bits. "
          f"Sender trial {chi/log(2):.10f} bits")
    for L in np.linspace(.001,pi/2,43):
        p = (1+sqrt(max(0,1-4*(L/pi)**2)))/2
        R = np.kron(pure(np.sqrt([p,1-p])),density(4))
        H = np.repeat([0.,pi],4)
        S = conjugates(omega([0.,1.], H), R).mean(0)
        assert norm(np.diag(H)@S-S@np.diag(H)) < 1e-12
        assert abs(entropy(S)-entropy(R)-capacity(L)) < 1e-11
        assert abs(speed2(R,H)-L**2) < 1e-11

    # Stationarity imposed by the actual random signals, with rationally
    # unrelated energy levels allowed in different uncoupled blocks.
    short, tested, comm = 0, 0, 0.
    for n, mult in product(range(2,9), range(1,4)):
        d = n*mult
        H = np.tile(np.arange(n)*2*pi*(n-1)/n, mult)
        H += np.repeat(rng.normal(size=mult), n)
        for _ in range(12):
            R = density(d)
            R *= np.kron(np.eye(mult),np.ones((n,n)))
            R = (1-rng.random()**2)*R
            R += np.diag(R.diagonal()*(1/R.trace().real-1))
            S = conjugates(omega(np.linspace(0,1,n), H), R).mean(0)
            assert norm(S-np.diag(R.diagonal())) < 1e-12
            L = sqrt(speed2(R,H))
            score = entropy(S)-entropy(R)
            assert score < log(2)-.5+2*(L/pi)**2 + 1e-11
            assert score < log((L+sqrt(2*pi))*sqrt(exp(1)/(2*pi)))+1e-11
            if L <= pi/2:
                assert score < capacity(L)+1e-11
                short += 1
            # Compute the optimal quadratic predictor for W=sqrt(R). The
            # eigenbasis of R is also an eigenbasis of W*W.
            b, V = eigh(R)
            assert min(b) > 0
            T = V.conj().T @ np.diag(H) @ V
            K = T*(2*np.sqrt(b[:,None]*b)/(b[:,None]+b))
            B = np.diag(b)
            comm = max(comm,norm(K@B-B@K))
            assert abs(norm(T@np.diag(np.sqrt(b))-np.diag(np.sqrt(b))@K)**2-L**2) < 1e-10
            tested += 1
    assert comm > .1 and short > 30
    print(f"43 mixed optimizers and {tested} random stationary clocks ({short} short). "
          f"Largest predictor commutator norm {comm:.5f}")


def long_clocks():
    ratios = []
    for L in (3., 10., 32., 100., 320.):
        # A truncated Gaussian with an exactly stationary discrete Fourier law.
        m = int(2*L)+1
        n = 2*m+1
        E = np.arange(-m,m+1)*2*pi*(n-1)/n
        prob = lambda b: softmax(-b*E**2)
        beta = brentq(lambda b: (E**2)@prob(b)-L**2,0.,10.,xtol=1e-18)
        p = prob(beta)
        assert abs((E/L)**2 @ p-1) < 1e-11
        if L <= 32:
            X0 = np.sqrt(p)*omega(np.linspace(0,1,n),E)
            assert norm(X0.T@X0.conj()/n-np.diag(p)) < 1e-12
        diff = entr(p).sum()-log(L*sqrt(exp(1)/(2*pi)))
        assert 0 < diff <= np.log1p(sqrt(2*pi)/L)
        ratios.append(diff)
    assert all(a>b for a,b in zip(ratios,ratios[1:]))
    print(f"Five Gaussian designs through L=320. Excess at L=320 {ratios[-1]:.7f} nats")


def modular():
    trials = 0
    for n in range(2,10):
        for s in (.9,1.5,3.,8.,20.):
            g = pi*(n-1)/(n*s)
            p = softmax(-2*g*np.arange(n))
            # Use the generator extracted from the actual state average.
            z = omega(np.linspace(0,s,n),-np.log(p))
            states = conjugates(z,pure(np.sqrt(p)))
            effects = conjugates(z,np.ones((n,n))/n)
            assert norm(effects.sum(0)-np.eye(n)) < 1e-12
            assert norm(states.mean(0)-np.diag(p)) < 1e-12
            score = np.einsum("tij,tji",states,effects)/n
            assert abs(score-np.tanh(n*g/2)/np.tanh(g/2)/n) < 1e-12
            trials += 1
    # Prescribed phases of unequal multiplicity in three sectors.
    for n in range(2,9):
        for _ in range(9):
            pairs = [(k,j) for k,j in product(range(3),range(n))]
            sizes = rng.integers(0,4,len(pairs))
            index = [(k,j,i) for (k,j),r in zip(pairs,sizes) for i in range(r)]
            masses = np.array([x for r in sizes for x in sorted(rng.random(r),reverse=True)])
            masses /= sum(masses)
            phase = [(2*pi*j+.7*k)/n for k,j,i in index]
            z = omega(np.arange(n),phase)
            block = np.array([k==l and i==h for k,j,i in index for l,_,h in index])
            block = block.reshape(len(z[0]),-1)
            R = pure(np.sqrt(masses))*block
            E = block/n
            signals, reads = conjugates(z,R), conjugates(z,E)
            assert min(eigvalsh(R)) > -1e-12 and min(eigvalsh(E)) > -1e-12
            assert norm(reads.sum(0)-np.eye(len(phase))) < 1e-12
            assert norm(signals.mean(0)-np.diag(masses)) < 1e-12
            score = np.einsum("tij,tji",signals,reads)/n
            goal = sum(sum(sqrt(p) for p,(k,j,i) in zip(masses,index)
                           if k==l and i==h)**2 for l,h in product(range(3),repeat=2))/n
            assert abs(score-goal) < 1e-12
    print(f"{trials} mean-generated optimal readers and 63 uneven phase-block designs")


def grids():
    z = (-1+2j*sqrt(6))/5
    assert abs(abs((1+z*z)/2)-.2) < 1e-14 and abs(abs((1+z+z*z)/3)-.2) < 1e-14
    for n in range(2,401):
        N = 2*n*n-1
        phase = 4*pi*n*(n-1)/N
        avg = [abs(omega(np.linspace(0,1,k),[phase]).mean()) for k in (n,n+1)]
        assert n*n*avg[0]+(n*n-1)*avg[1] >= 1-1e-9
        for k, val in zip((n,n+1),avg):
            assert abs(val-sin(pi/N)/(k*sin(2*pi*(2*n-k)/N))) < 1e-13
    print(f"Midpoint constant five, adjacent sizes to 400. 2 n^2 times worst error {2*n*n*max(avg):.7f}")


def order(R,A,B,effects):
    I = np.eye(len(A))
    assert max(norm(A@A-I),norm(B@B-I),norm(sum(effects)-I)) < 1e-12
    fixed, adaptive, labels = 0., 0., 0.
    for s,t in product([1.,-1.], repeat=2):
        P, Q = (I+s*A)/2, (I+t*B)/2
        diff = Q@P@R@P@Q-P@Q@R@Q@P
        adaptive += abs(eigvalsh(diff)).sum()/4
        assert min(eigvalsh(R)) >= -1e-12
        fixed += sum(abs(np.trace(E@diff)) for E in effects)/4
        labels += abs(diff.trace())/4
    return .5+np.array([fixed,adaptive,labels])


def order_game():
    x = np.array([1.,0.,0.,1.])/sqrt(2)
    A,B = (np.kron(M,np.eye(2)) for M in (Z,X))
    c = B@A@x
    reads = [pure(c+s*sqrt(3)*v)/6 for v in (x,A@x,B@x) for s in (-1.,1.)]
    bell = order(pure(x),A,B,reads)
    goal = .5+sqrt(3)/4
    assert norm(bell-[goal,goal,.5]) < 1e-13
    for theta in np.linspace(0,pi,35):
        z = np.exp(1j*theta)
        S,T = 0.,0.
        for s,t in product([-1,1],repeat=2):
            P,Q = (np.eye(4)+s*A)/2, (np.eye(4)+t*B)/2
            v = (x+s*z*A@x+t*z.conj()*B@x+s*t*c)/2
            S += abs(v.conj()@Q@P@x)**2
            T += abs(v.conj()@P@Q@x)**2
        assert abs(S-(1+z.real)**2/4) < 1e-14
        assert abs(T-z.real**2/4) < 1e-14

    uniform = order(np.eye(2)/2,Z,X,[(np.eye(2)+s*X)/2 for s in (-1,1)])
    assert norm(uniform-[.75,.5+1/sqrt(8),.5]) < 1e-13
    eigen = order(np.diag([1.,0.]),Z,X,[(np.eye(2)+s*X)/2 for s in (-1,1)])
    assert abs(eigen[1]-(5+sqrt(5))/8) < 1e-13

    def gap(lam):
        T = 1+sqrt(1+(1-lam)**2)
        return (1-lam)*(T+1-2*lam)**2-2*T-1+lam
    lam = brentq(gap,.25,1/3,xtol=2e-16)
    T = 1+sqrt(1+(1-lam)**2)
    R = T/(T+1-2*lam)
    d = 1/sqrt(2)
    b = R*d
    a = sqrt(2*lam*b*b/(1-lam))
    x,c = np.array([0.,d,-d]), np.array([a,b,b])
    w = np.array([(1-lam)*a,-lam*b,-lam*b])/T
    A = np.eye(3)-2*pure(c)/(c@c)
    B = np.eye(3)-pure(x-w-c)
    qutrit = order(pure(x),A,B,[pure(v) for v in np.eye(3)])
    assert norm(A@x-x) < 1e-13 and norm(B@x-w-c) < 1e-13
    assert abs(qutrit[0]-(.5+(T+R)/8)) < 1e-13
    print(f"Fixed readers, both/one/neither required to preserve. "
          f"{uniform[0]:.10f}, {qutrit[0]:.10f}, {bell[0]:.10f}")

    # An isolated control with initial copy error e, conditioned on its value.
    for eps, k in product(np.linspace(0.,1.,41), range(2)):
        m = np.roll(np.sqrt([1-eps,eps]),k)
        R0 = np.kron(np.eye(2)/2,pure(m))
        A = np.kron(Z,2*pure(m)-np.eye(2))
        B = np.kron(np.eye(2),Z)
        good = np.zeros(2)
        for i,j in product(range(2),repeat=2):
            P,Q = (np.eye(4)+(-1)**i*A)/2, (np.eye(4)+(-1)**j*B)/2
            u = np.eye(4)[2*i+j]
            for l,V in enumerate([Q@P,P@Q]):
                good[l] += u@V@R0@V.conj().T@u
        assert norm(good-[1.,1-3*eps*(1-eps)]) < 1e-13
    print("35 history boundary pairs, 82 copy saturation checks")


def branches():
    # Independent adaptive quadrature, with the second-order cosine
    # difference computed by a product to prevent cancellation.
    D, h = 3.,3/8
    def f(r,j):
        n = .5*(D*r/j-j/r)
        v = sqrt(((D/(2*j))**2-1)*r*r+2.5+(j/(2*r))**2)
        return np.log1p(j/(r*(n+v)))

    def angle(R,x):
        def integrand(z):
            u = max(0.,min(1.,z/2-1))
            m = h*(1+3*u*u-2*u**3)/2
            if R is None:
                return (sqrt(D*D-4*(x+m)**2)-sqrt(D*D-4*(x+h)**2))/(2*z*z)
            return R*(f(R*z,x+h)-f(R*z,x+m))
        return 10*quad(integrand,1.,4.,points=[2.],epsabs=1e-14,epsrel=1e-11)[0]

    rows = [(16,.02723204,.02298601),(64,.02726973,.02298004),(256,.02727209,.02297966)]
    for R,u,v in rows:
        a, b = angle(R,0.),angle(R,h)
        def bias(w):
            return np.hypot(.7*(1-w)*2*sin((a+b)/2)*sin((a-b)/2),w*(sin(a)-sin(b)))/4
        assert abs(R*R*bias(0)-u) <= 5.1e-9 and abs(R*bias(.25)-v) <= 5.1e-9
    a, b = angle(None,0.),angle(None,h)
    u,v = .7*(b*b-a*a)/8,(b-a)/16
    assert abs(u-.02727225) < 5.1e-9 and abs(v-.02297963) < 5.1e-9
    print(f"Two-sign gravity construction. Scaled limits {u:.8f}, {v:.8f}")


if __name__ == "__main__":
    short_clocks()
    long_clocks()
    modular()
    grids()
    order_game()
    branches()

