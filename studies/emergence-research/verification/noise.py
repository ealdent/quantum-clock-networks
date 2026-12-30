"""Independent numerical checks of NOISE.md on a Laguerre basis, no energy cutoff."""
from math import sqrt
import numpy as np
from numpy.polynomial.laguerre import lagval
from scipy.optimize import root
from scipy.special import roots_laguerre

# e_n(x) = (-1)^n sqrt(2) exp(-x) L_n(2x).  All functions below have the
# common exponential factored out when used in Gaussian quadrature.
radii, weights = roots_laguerre(256)
t, mass = radii/2, weights/2
rng = np.random.default_rng(18019)


def wave(b):
    return sqrt(2)*lagval(radii, (-1.)**np.arange(len(b))*b)


def convolution(b, c):
    d = np.convolve(b, c)
    # On [0,t] the convolution of Laguerre polynomials is L_n-L_{n+1}.
    v = d * (-1.)**np.arange(len(d))
    return lagval(radii, np.r_[v, 0]-np.r_[0, v])


def score(first, second):
    a, b = first[0], first[1:]
    c, d = second[0], second[1:]
    u = a*wave(d)+c*wave(b)+convolution(b,d)
    return abs(a*c)**2 + mass@(abs(u)**2/(2+t))


def reject(f):
    a, b = f[0], f[1:]
    s = np.vdot(b,b).real
    d = np.convolve(b,b)
    disk = s**2-sum(abs(d)**2/np.arange(1,len(d)+1))
    leg = mass@(2*t/(2+t)*abs(a*wave(b)-convolution(b,b)/t)**2)
    r = leg+disk
    assert abs(r+score(f,f)-1)<2e-11 and min(disk,leg)>-1e-12
    return r, disk


def transform(z, b):
    # Backward shift S and (S-z)/(1-conj(z)*S).
    w = b.copy()
    for i in range(len(w)-2,-1,-1):
        w[i] += z.conjugate()*w[i+1]
    return np.r_[w[1:],0.]-z*w


def center(b):
    def target(x):
        u = np.vdot(b, transform(complex(*x), b))
        return [u.real,u.imag]
    sol = root(target, [0.,0.], tol=1e-12)
    z = complex(*sol.x)
    assert abs(z)<1 and np.linalg.norm(target(sol.x))<1e-11
    return z


def kernel_distance(f, z):
    a, b = f[0], f[1:]
    c = (1+z)/sqrt(2)
    overlap = a+c.conjugate()*np.polynomial.polynomial.polyval(z.conjugate(), b)
    return 1-abs(overlap)**2/(1+abs(c)**2/(1-abs(z)**2))


def examine(f):
    a, b = f[0], f[1:]
    alpha, s = abs(a)**2, np.vdot(b,b).real
    assert abs(s+alpha-1)<1e-12
    r, disk = reject(f)
    z = center(b)
    v = transform(z,b)
    E = np.vdot(v,v).real
    l = np.polynomial.polynomial.polyval(z.conjugate(), b)
    D, c = 1-abs(z)**2,(1+z)/sqrt(2)
    term = abs(a-D*l/c)**2/(1+D/abs(c)**2)
    assert abs(E+D*abs(l)**2-s)<1e-10
    assert abs(kernel_distance(f,z)-E-term)<1e-10
    assert s*E <= 2*disk+2e-10 and s*term <= 2*r+2e-10
    joint = s*(E+term)+alpha*E/(1+D/abs(c)**2)
    assert joint<=2*r+2e-10
    assert min(s,E+term)**2<=2*r+2e-10
    sigma = (1-z)/(1+z)
    q = alpha/(2*s)+1j*sigma.imag
    loss = kernel_distance(f,(1-q)/(1+q))
    assert s*loss<=2*(1+sqrt(2/alpha))**2*r+2e-10
    return E,disk


def vector(d):
    x = rng.normal(size=d)+1j*rng.normal(size=d)
    return x/np.linalg.norm(x)


def check():
    total, mixed = 0, 0
    for d in [1,2,4,8,16,24]:
        for alpha in [.0002,.1,.5,.95,.9998]:
            for _ in range(12):
                f = np.r_[sqrt(alpha),sqrt(1-alpha)*vector(d)]
                examine(f)
                total += 1
    # A centered first monomial in the atom-free part has three equal-sum splits.
    E,disk = examine(np.array([sqrt(.5),0.,sqrt(.5)],complex))
    assert abs(.5*E-1.5*disk)<1e-12
    # Even degrees give a centered family approaching the factor two.
    for rho in [.5,.9,.99,.9999]:
        accept = .5+(1-rho)/4+(1-rho)**2*np.arctanh(sqrt(rho))/(4*sqrt(rho))
        assert 2*rho<=rho/(1-accept)<=2+1e-12
    print(f"Centered ratio at rho={rho}: {rho/(1-accept):.9f}")
    for d in [2,4,8]:
        for _ in range(8):
            U = np.linalg.qr(rng.normal(size=(d,d))+1j*rng.normal(size=(d,d)))[0]
            lam = np.sort(rng.dirichlet(np.ones(d)))[::-1]
            s = sum(lam[i]*lam[j]*score(U[:,i],U[:,j]) for i in range(d) for j in range(d))
            assert 1-s >= (1-sum(lam**2))/2-1e-11
            assert 1-s >= lam[0]**2*reject(U[:,0])[0]-1e-11
            mixed += 1
    print(f"{total} pure two-copy tests, {mixed} independent mixed inputs")
    # Near readings, calculate the two positive terms without subtracting
    # the almost-unit total acceptance.
    for scale in [1e-2,1e-3,1e-4,1e-5]:
        # The calibrated reading here has rate 1 and ground probability approaching 2/3.
        f = np.r_[sqrt(2.),1.,scale*vector(6)]/sqrt(3+scale**2)
        examine(f)
    for s in [.5,.1,1e-2,1e-4,1e-8,1e-12]:
        L = s/(1-s)
        ratio = 8*(weights@(radii/(2+L*radii)))
        assert 1<ratio<4+1e-11
        if s==1e-12:
            print(f"Rejection / infidelity squared for the reflected example {ratio:.12f}")
    print("Atom-free centered example gives ratio 3/2.")


if __name__=="__main__":
    check()

