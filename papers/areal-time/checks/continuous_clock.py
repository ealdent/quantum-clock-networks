"""Continuous dating and the cost of following a common field history.

The endpoint speed is checked against a finite-volume eigenproblem.
The readout check is a Fourier experiment on the limiting amplitudes.
These calculations do not replace the propagation or limit proofs.
"""
from math import acos, cos, pi, sin, sqrt, tan
import numpy as np

from long_grid import formula, turning


def well(b):
    if b == 0:
        return 0., 0., 2.
    if b >= pi/2:
        return pi/2, 1., 0.
    h = 1+1/(b*tan(b))
    z = b/sqrt(h)
    return z, (1+sin(b)*cos(b)/b)/h, 2*z*(cos(b)/b)**2


def angle(z):
    lo, hi = 0., pi/2
    for _ in range(60):
        b = (lo+hi)*.5
        if well(b)[0] < z:
            lo = b
        else:
            hi = b
    return (lo+hi)*.5


def profiles():
    b = np.linspace(0., pi/2, 2001)
    z, prob, slope = np.array([well(t) for t in b]).T
    assert np.min(np.diff(z)) > 0.
    assert np.min(np.diff(prob)) > 0.
    assert np.max(np.diff(slope)) < 0.
    for e in (1., 2., 4., 6., 2*pi, 4*pi/sqrt(3), 10., 4*pi):
        v, success, s = well(angle(e/8))
        assert abs(v-e/8) < 1e-13
        assert np.min(success+s*(z-v)-prob) >= -1.e-13
        print(f"e={e:.7f}  half-step success={success:.10f}")
    assert abs(well(angle(pi/4))[1]-.888125237030412) < 1.e-12


def independent_well():
    # Maximize time in [-1,1] less t times mean kinetic energy.
    # A uniform finite-difference grid with Dirichlet ends at about
    # +/- 12 contains all but a negligible part of the selected states.
    for b in (.86, 1.02, 1.35):
        a = b*tan(b)
        t = (cos(b)/b)**2
        z, p, _ = well(b)
        for n in (10, 20):
            dx = 1./n
            x = (np.arange(-12*n, 12*n)+.5)*dx
            inside = (np.abs(x) < 1.).astype(float)
            diag = inside-2*t/dx**2
            off = np.full(len(x)-1, t/dx**2)
            eig, u = np.linalg.eigh(np.diag(diag)+np.diag(off, 1)+np.diag(off, -1))
            amp = u[:, -1]
            measured = np.dot(amp**2, inside)
            energy = np.linalg.norm(np.diff(amp, prepend=0., append=0.)/dx)
            assert abs(eig[-1]-a*a*t) < .35*dx**2
            assert abs(measured-p) < .35*dx**2
            assert abs(energy-z) < 1.1*dx**2
            if n == 10:
                err = abs(eig[-1]-a*a*t)
            else:
                assert abs(eig[-1]-a*a*t) < .28*err
        print(f"well b={b:.3f}  eigenvalue={eig[-1]:.8f}  exact={a*a*t:.8f}")


def spectrum(phi, b):
    # Fourier integral of cosine inside and exponential outside.
    near = np.sinc((phi-b)/pi)+np.sinc((phi+b)/pi)
    if b == pi/2:
        return near/sqrt(2*pi)
    a = b*tan(b)
    far = 2*cos(b)*(a*np.cos(phi)-phi*np.sin(phi))/(a*a+phi**2)
    return (near+far)/sqrt(2*pi*(1+1/a))


def propagation():
    n = 2**17
    size = 128.
    dx = size/n
    phi = (2*pi/size)*np.fft.fftfreq(n, d=1/n)
    y = np.arange(-n//2, n//2)*dx
    for b in (.6, angle(pi/4), 1.24, pi/2):
        z, p, _ = well(b)
        amp = spectrum(phi, b)
        amp /= np.linalg.norm(amp)
        rms = np.linalg.norm(amp*phi)
        assert abs(rms-z) < (2e-4 if b == pi/2 else 2e-8)
        for ratio in (0., .25, .67, 1.):
            # Large absolute time, bounded residual displacement, split
            # between input and field phases. Unit tolerance here.
            x, center = 34000.3, 33998.
            low = np.exp(-1j*x*phi*ratio)
            field = np.exp(-1j*x*phi*(1-ratio))
            corrected = amp*low*field*np.exp(1j*center*phi)
            read = np.fft.fftshift(np.fft.ifft(corrected, norm="ortho"))
            success = np.sum(np.abs(read[np.abs(y-(x-center)) < 1])**2)
            assert abs(success-p) < 3.e-6
            assert abs(ratio*rms+(1-ratio)*rms-z) < 2.e-4
        print(f"Fourier b={b:.6f}  success={success:.9f}  target={p:.9f}")

def geodesic():
    for k in (.1, .8, 1., 1.3, 1.9, 2.1, 5., 20., 100.):
        end = turning(k)
        alpha = (np.arange(32768)+.5)*end/32768
        mass = (1+k*np.cos(alpha))*end/(pi*len(alpha))
        mass /= mass.sum()
        r, var = formula(k)
        t = acos(r)
        c = np.cos(alpha)
        assert abs(mass @ c-r) < 3e-9
        price = 2*sqrt(var)+2*(k*np.sin(alpha))**2/sqrt(var)
        assert abs(mass @ price-4*sqrt(var)) < 2.e-8
        assert (c-r) @ (mass*price) <= 1.e-9
        for y in np.linspace(0., 1., 11):
            p = (sin((1-y)*t)+sin(y*t)*np.exp(-1j*alpha))/sin(t)
            derivative = t*(-cos((1-y)*t)+cos(y*t)*np.exp(-1j*alpha))/sin(t)
            assert abs(mass @ np.abs(p)**2-1.) < 3.e-9
            assert abs(mass @ np.abs(derivative)**2-t*t) < 4.e-9
            assert abs(np.dot(mass, (p.conj()*derivative).real)) < 3.e-9
            assert np.dot(mass*price, np.abs(p)**2) <= 4*sqrt(var)+3.e-8
    print("Parallel arcs and their interior price passed")


def offsets():
    rng = np.random.default_rng(1665)
    last = 0.
    for p in (1, 2, 3, 4, 8, 16, 32, 64, 128):
        x = (np.arange(16384)+.5)*(2*pi/16384)-pi
        closest = 4*p*p*np.mean(np.sin(x/(2*p))**2)
        assert abs(closest-2*p*p*(1-np.sinc(1/p))) < 3.e-8
        assert last < closest < pi*pi/3
        last = closest
        roots = (x+2*pi*rng.integers(p, size=len(x)))/p
        assert np.mean((2*p*np.sin(roots/2))**2) >= closest-1.e-10
    assert pi*pi/3-last < 1.1e-4
    print("Uniform-offset bound and nearest-root optimum passed")


if __name__ == "__main__":
    profiles()
    independent_well()
    propagation()
    geodesic()
    offsets()
