"""Section 22. Tests of the limiting costs and of the phase comparison.

These are synthetic finite experiments. The one-sided uniqueness and the
passage from the Gowdy field to a matrix of measures are analytic arguments.
"""
from math import pi, sqrt, sin, cos
import mpmath as mp
import numpy as np


def finite_phases():
    # In the angular representation a single shell cancels an unknown
    # common phase. The optimal mean without that restriction has the
    # same angular density but a nonconstant spectral label.
    n = 20000
    j = np.arange(1, 7)
    phi = (2*np.arange(n)+1-n)*pi/n
    chars = np.exp(-1j*phi[:, None]*j)
    a = 2*pi/sqrt(3)
    energy = a+4*phi**2/a
    assert abs(energy.mean()-4*pi/sqrt(3)) < 5.e-8
    assert abs(energy.var()-16*pi**2/15) < 4.e-7
    slopes = (1j*energy @ chars)/n
    assert np.max(abs(slopes-8j*(-1.)**j/(a*j**2))) < 2.e-8
    for beta in (0., .000001, .001, .1, .25, 1., 100.):
        cross = np.exp(1j*beta*energy) @ chars/n
        shell = np.exp(1j*beta*4*pi)*chars.mean(axis=0)
        assert np.max(abs(shell)) < 1.e-14
        if 0 < beta <= .1:
            assert abs(cross[0]) > 1.8*beta
            assert max(abs(cross-beta*slopes)) <= beta**2*energy.dot(energy)/(2*n)
    assert energy.max() > 4*pi


def angular_optimum():
    # Direct search over input angles at fixed maximal displacement.
    phi = np.linspace(-pi, pi, 1536, endpoint=False)+pi/1536
    trial = np.linspace(-1, 1, 2049)
    for b in (0., .1, pi/3, 2., .99*pi, pi):
        brute = np.max(np.cos(phi[:, None]+b*trial), axis=1)
        alpha = np.sign(phi)*np.maximum(abs(phi)-b, 0.)
        assert max(abs(brute-np.cos(alpha))) < 1.3e-6
        assert abs(np.mean(np.exp(1j*alpha))-(b+sin(b))/pi) < 4.e-7
    rng = np.random.default_rng(2971)
    for _ in range(100):
        bounds = rng.uniform(0, pi, 20)
        weights = rng.dirichlet(np.ones(20))
        assert np.sin(bounds) @ weights <= sin(bounds @ weights)
    # Independent inversion of the cosine law at decreasing speeds.
    with mp.workdps(60):
        for k in (1, 2, 4, 6, 12):
            speed = mp.mpf(10)**(-k)
            root = mp.findroot(lambda x: (x+mp.sin(x))/mp.pi-mp.cos(speed),
                               mp.pi-2*speed**(mp.mpf(2)/3))
            pred = (3*mp.pi*speed**2)**(mp.mpf(1)/3)
            assert abs((mp.pi-root)/pred-1) < pred**2/50
    print(f"Price for neighbor modulus 0.5 = {4*float(mp.findroot(lambda x: x+mp.sin(x)-mp.pi/2, .8)):.8f}")


def separated_caps():
    # q=2. For a law with density 1+a cos(phi)+b sin(phi), the first
    # moment fixes a. The atom at pi must be received on an arc of radius d.
    # Bound its mass above using a >= 1-3*eps-2*d.
    for eps in (1.e-4, 1.e-6, 1.e-8):
        d = sqrt(eps)
        upper = (d-(1-3*eps-2*d)*sin(d))/pi
        assert upper < eps and d > pi*eps


def coherent_multiplier():
    # Check the conditional second moment against the actual characteristic
    # function of a sum of gamma variables with different scales.
    for n in (0, 10, 10000, 2000000):
        j = np.arange(1., 8.)
        occ = np.array([n, 0, n//5, 0, 3, 0, 0])
        scale = 2*j/1000000
        mean = scale @ occ
        second = (2*scale.sum())**2+(scale**2) @ (occ+2)
        for beta in (.05, 2., 100., 1000.):
            inner = np.prod((1-1j*beta*scale)**(-occ-2))*np.exp(-1j*beta*mean)
            assert -2.e-14 <= 2*(1-inner.real) <= beta**2*second+5.e-14


if __name__ == "__main__":
    finite_phases()
    angular_optimum()
    separated_caps()
    coherent_multiplier()
    print("phase costs, small-speed power, distinct ceilings and gamma multiplier OK")
