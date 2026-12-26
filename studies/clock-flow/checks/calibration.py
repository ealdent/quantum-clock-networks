"""Independent-transition and Fourier projection checks."""
import numpy as np
from resonance import close


def phase(x):
    return (x-1j)/(x+1j)


def qubit(x):
    p = 1/(1+np.exp(-x))
    return np.diag([p, 1-p])


def ordered(rho, a):
    return np.array([np.trace(rho @ a.T.conj() @ a), np.trace(rho @ a @ a.T.conj())])


def response(rho, a):
    probes = np.array([a+a.T.conj(), 1j*(a-a.T.conj())])
    products = probes[:, None] @ probes[None, :]
    m = np.trace(rho @ products, axis1=-2, axis2=-1)
    return m.real, np.linalg.solve(m.real, m.imag)


def independent():
    a = np.array([[0., 0.], [1., 0.]])
    for x in np.linspace(-5, 5, 21):
        rho = qubit(x)
        g, r = response(rho, a)
        c = np.sqrt(1-r[0, 1]**2)*np.eye(2)
        u = -(c-r)@(c-r)
        close(u[0, 0]+1j*u[1, 0], phase(np.sinh(x/2)))
        for s in [-2., -1., 0., np.log(2), np.log(3), (1+np.sqrt(5))/2]:
            joint = np.kron(rho, qubit(s))
            j = np.kron(a, a)
            w = ordered(joint, j)
            close(w, ordered(rho, a)*ordered(qubit(s), a))
            gs, rs = response(joint, j)
            d, t = r[0, 1], np.tanh(s/2)
            close(gs, g*(1+d*t)/2)
            close(rs[0, 1], (d+t)/(1+d*t))
            close(np.log(w[0]/w[1]), x+s)
            close(2*np.arctanh(rs[0, 1]), x+s)


def spectral(f):
    # Uniform angular grid offset by half a sample. Correct the Fourier phase.
    n = len(f)
    k = np.fft.fftfreq(n)*n
    return np.fft.fft(f)/n*np.exp(-1j*np.pi*k/n)


def circle(n):
    theta = 2*np.pi*(np.arange(n)+.5)/n
    return np.exp(1j*theta), -1/np.tan(theta/2)


def coefficients():
    z, y = circle(32768)
    close(phase(y), z)
    for b in [-10., -2., -1., 0., np.log(2), np.log(3), 8.]:
        test = phase(y+b)
        h = spectral(test)
        c = b/(b+2j)
        close(h[0], c)
        close(h[1:120], (1-c)**2*c**np.arange(119))
        close(np.linalg.norm(h[len(z)//2:]), 0)
        for m in [1, 4, 20, 100]:
            close(np.sum(np.abs(h[m+1:])**2), abs(1-c)**4*abs(c)**(2*m)/(1-abs(c)**2))
    # A warp that survives one chosen shift.
    x = y/2
    for _ in range(11):
        x = x-(2*x+np.sin(x)-y)/(2+np.cos(x))
    close(2*x+np.sin(x), y)
    full = spectral(phase(2*(x+2*np.pi)+np.sin(x+2*np.pi)))
    half = spectral(phase(2*(x+np.pi/2)+np.sin(x+np.pi/2)))
    close(np.linalg.norm(full[len(z)//2:]), 0.)
    assert np.linalg.norm(half[len(z)//2:]) > 0.02
    # Algebraic filter, computed independently by real hyperbolic composition.
    def algebraic(s):
        test = phase(np.sinh(np.arcsinh(y)+s/2))
        return spectral(test)
    e = 1.e-4
    slope = (algebraic(e)[-1]-algebraic(-e)[-1])/(2*e)
    assert abs(slope+2j/(15*np.pi)) < 2.e-9
    for s in [.005, .04, .07, .2, np.log(2), np.log(3), 3.]:
        h = algebraic(s)
        assert abs(h[-1]) > 2*s/(15*np.pi)-s*s/2
        assert np.linalg.norm(h[len(z)//2:]) > 1.e-5
        close(algebraic(-s), np.conj(h))


if __name__ == "__main__":
    independent()
    coefficients()
    print("126 product states, exact forward expansion, a periodic warp and forbidden coefficients")
