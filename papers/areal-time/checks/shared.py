"""Checks for the fixed-bandwidth, shared-preparation experiment.

All quadratures use synthetic Gaussian states. The posterior check
uses the continuum spectral law, not a finite matrix for the field.
"""
from __future__ import annotations

import numpy as np


def close(x, y, tol=3e-11):
    np.testing.assert_allclose(x, y, rtol=tol, atol=tol)


def cost(a, b, w):
    return np.sum(w*(2*np.sinh((a-b)/2))**2, axis=-1)


def price(a, b, w):
    return np.sum(w*(2*np.sinh((a-b)/4))**2, axis=-1)


def interval(rng):
    pairs = 0
    for p in (0, 1, 3, 5):
        for n in (1, 3, 11, 32):
            j = np.arange(1, n+1, dtype=float)
            w = j**p
            for lo, hi in ((0.08, 0.75), (0.5, 4.0), (8.0, 60.0)):
                d = (hi-lo)*rng.uniform(.05, .95)

                def xi(v):
                    return np.arcsinh(v/np.sqrt((2*j)**2+v**2))

                def at(gap):
                    return price(xi(hi), xi(hi-gap), w)

                grad = (2*j)**2/(((2*j)**2+(hi-d)**2)*np.sqrt((2*j)**2+2*(hi-d)**2))
                E = at(d)
                deriv = np.sum(w*np.sinh((xi(hi)-xi(hi-d))/2)*grad)
                step = d*1e-5
                close(deriv, (at(d+step)-at(d-step))/(2*step), 4e-7)
                slope = d/(2*deriv)
                risk = (d/2)**2
                assert 0 < slope*E <= risk
                x0 = xi(hi-d)
                x1 = xi(hi)
                common = (x0+x1)/2
                close(cost(x0, common, w), E)
                close(cost(x1, common, w), E)
                a, b = rng.uniform(lo, hi, (2, 512, 1))
                observed = xi(a)+(xi(b)-xi(a))*rng.normal(0, 1, (512, n))
                ca, cb = cost(xi(a), observed, w), cost(xi(b), observed, w)
                P = price(xi(a), xi(b), w)
                bound = np.sqrt(risk+slope*(P-E))
                assert np.all(abs(a-b).ravel() <= 2*bound+1e-10)
                assert np.all(2*bound <= np.sqrt(risk+slope*(ca-E))+
                              np.sqrt(risk+slope*(cb-E))+1e-10)
                # Construct the interval rule directly on a grid including the hard pair.
                V = np.unique(np.r_[np.linspace(lo, hi, 129), hi-d])
                C = cost(xi(V[:, None, None]), np.vstack([common, observed[:40]]), w)
                width = np.sqrt(risk+slope*(C-E))
                rule = np.maximum(lo, (V[:, None]-width).max(axis=0))
                close(rule[0], hi-d/2)
                assert np.all(rule <= (V[:, None]+width).min(axis=0)+1e-10)
                # For the same pair alone a flag shared by all copies can be rare.
                for q in (.01, .25, .83):
                    U = np.vstack([x0, x1, common])
                    radii = (d/2)*np.sqrt(cost(np.vstack([x0, x1])[:, None, :], U, w)/E)
                    binary = np.maximum(hi-d-radii[0], hi-radii[1])
                    close(binary, [hi-d, hi, hi-d/2])
                    close(q*E, q*cost(x0, common, w))
                    close(q*(binary[2]-hi)**2, q*d*d/4)
                pairs += len(a)
    print(f"{pairs} label pairs passed the price, support and interval checks")


def convolution(a, b):
    size = len(a)+len(b)-1
    return np.fft.irfft(np.fft.rfft(a, size)*np.fft.rfft(b, size), size)


def readout():
    # Spectral value x of -D in a J(b) doublet. Its characteristic
    # function is 1/(cosh(t)-i*b*sinh(t)), including the phase sign.
    step = 1/32
    x = np.arange(-4096, 4097)*step
    b = np.array([-2.3, .12, .8, 3.5])
    mix = np.array([.025, .68, .28, .015])
    angle = np.arctan(b)
    densities = np.exp(np.outer(angle, x))*np.cos(angle)[:, None]/(2*np.cosh(np.pi*x/2))
    pdf = step*densities
    close(pdf.sum(axis=1), 1)
    close(pdf@x, b)
    for t in (.08, -.23, .72):
        close(pdf@np.exp(1j*t*x), 1/(np.cosh(t)-1j*b*np.sinh(t)))
    px = mix@pdf
    chi = .33
    width = np.hypot(1, chi)
    F = lambda u: 2*(width*np.hypot(1, u)-1-chi*u)
    before = mix@F(b)
    # Normalized cos^2 momentum wavefunction on [-1,1], continuously
    # differentiable at the ends. Its Fourier amplitude is a sum of sincs.
    p = np.linspace(-1, 1, 2049)
    momentum = (4/3)*np.cos(np.pi*p/2)**4
    close(np.trapezoid(momentum, p), 1)
    noise = np.arange(-8192, 8193)*step
    y = x[0]+noise[0]+np.arange(len(noise)+len(x)-1)*step
    for strength in (.08, .18, .37, .69):
        t = strength*noise/np.pi
        amp = np.sinc(t)+.5*(np.sinc(t-1)+np.sinc(t+1))
        pn = (4/3)*step*strength*amp**2/(2*np.pi)
        close(pn.sum(), 1, 2e-6)
        pn /= pn.sum()
        close((pn@noise**2)*strength**2, np.pi**2/3, .002)
        py = convolution(px, pn)
        keep = py > 2e-15
        conditional = convolution(px*x, pn)[keep]/py[keep]
        close(py[keep]@conditional, mix@b, 1e-8)
        charged = 4*width*(mix@np.hypot(1, b))*np.trapezoid(
            momentum*np.sinh(strength*p)**2, p)
        posterior = py[keep]@F(conditional)
        measured = py[keep]@F(y[keep])
        # Coarsening the latent mixture can decrease the inferred cost.
        assert F(mix@b) <= posterior <= before+charged
        assert posterior < measured <= posterior+2*width*(pn@noise**2)
        print(f"coupling {strength:.2f}   prior {before:.6f}   posterior bound "
              f"{posterior:.6f} <= post cost {before+charged:.6f}")


if __name__ == "__main__":
    interval(np.random.default_rng(72471))
    readout()
