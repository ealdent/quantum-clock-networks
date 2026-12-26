"""Free massive packets in scaled variables. Check both quadratures,
the commutant region and the energy cost of localized one-particle directions."""
import numpy as np


def pulse(x):
    y = np.zeros_like(x)
    mask = abs(x) < 1
    y[mask] = np.exp(-1/(1-x[mask]**2))
    return y/np.linalg.norm(y)


def cutoff(x):
    # C^2, supporting this finite check of the H^1 tail.
    y = np.clip(2-2*abs(x), 0., 1.)
    return y**3*(10+y*(-15+6*y))


def sample(beta):
    # m=1, k=beta/4, spatial Fourier duals s=p/k and u=k*z.
    N, ds = 2**15, 1/512
    s = np.fft.fftfreq(N)*N*ds
    u = 2*np.pi*np.fft.fftfreq(N, d=ds)
    k = beta/4
    omega = np.hypot(1, k*s)
    w = np.sqrt(omega)
    x = pulse(s)
    outside = pulse(s-8/np.sqrt(1-(2*beta)**2))
    assert np.max(abs(k*s[x != 0]/omega[x != 0])) < beta/4
    assert np.min(abs(k*s[outside != 0]/omega[outside != 0])) > 1.5*beta

    def position(y):
        return np.fft.ifft(y, norm="ortho")

    def frequency(y):
        return np.fft.fft(y, norm="ortho")

    def prepare(z, window):
        a = frequency(position(z*w).real*window)/w
        b = frequency(position(z/w).imag*window)*w
        return a+1j*b

    # The radius scales as 1/k. Test both local approximations in
    # the norm entering the mean energy of a Weyl excitation.
    for h in [x, 1j*x]:
        small = prepare(h, cutoff(u/18))
        large = prepare(h, cutoff(u/180))
        assert np.linalg.norm(w*(h-large)) < 5.e-6
        assert np.linalg.norm(w*(h-large)) < np.linalg.norm(w*(h-small))/100
        assert np.linalg.norm(w*large) < 1.01
        for scaled_time in [8, 23, 58]:
            # Remove the common rest phase stably on a long interval.
            phase = np.exp(-1j*scaled_time*s*s/(omega+1))
            pos = u/(4*scaled_time)
            inside = cutoff(pos)
            # Zero for |pos|<=1.05, one for |pos|>=1.40.
            beyond = 1-cutoff((np.maximum(abs(pos)-.7, 0))/.7)
            assert not np.any(inside*beyond)
            y = h*phase
            fast = outside*phase*(1+1j)/np.sqrt(2)
            errors = [np.linalg.norm(prepare(y, inside)-y),
                      np.linalg.norm(prepare(fast, beyond)-fast),
                      np.linalg.norm(prepare(fast, inside))]
            assert max(errors) < {8: .12, 23: .011, 58: .001}[scaled_time]
    # Radius-times-energy price has a uniform upper estimate after
    # multiplying by the aperture. This is a packet estimate only.
    assert 720 <= beta*(180/k)*np.vdot(x, omega*x).real < 725


if __name__ == "__main__":
    for aperture in [.25, .125, .0625, .02, .001]:
        sample(aperture)
    print("5 apertures, both writer quadratures, 30 propagated packets and their exterior controls")
