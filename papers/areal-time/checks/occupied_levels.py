"""Sections 25 and 26. Profile restrictions, rotations and the radial pilot.

These checks concern individual geometric estimates and a finite truncation
of the pilot state. They do not simulate the field limit or its minimax error.
"""
from math import pi, sqrt
import numpy as np


def profiles():
    rng = np.random.default_rng(70029)
    h = np.arange(1., 8.)[:, None]
    t = np.linspace(0., pi, 4097)[:, None, None]
    for _ in range(12):
        base = rng.normal(size=(len(h), 2))+1j*rng.normal(size=(len(h), 2))
        base = base/h**1.2
        z = base*np.exp(-1j*t*h)
        x, y = (z.imag**2).sum(axis=2), (z.real**2).sum(axis=2)
        zp = (z.imag*z.real).sum(axis=2)
        size = (x+y) @ h[:, 0]
        u = x @ (1/h[:, 0])
        speed = -2*zp.sum(axis=1)
        acc = 2*(y-x) @ h[:, 0]
        dt = pi/(len(t)-1)
        assert np.max(abs(size-size[0])) < 2.e-13
        assert np.max(speed**2+(acc/2)**2-size**2) < 2.e-12
        assert np.max(abs(np.diff(np.arcsin(speed/size)))) < 2*dt+1.e-13
        err = (u[2:]-u[:-2])/(2*dt)-speed[1:-1]
        assert max(abs(err)) < 40*dt**2*size[0]


def few_levels():
    rng = np.random.default_rng(3589)
    for k in (1, 2, 4, 6):
        levels = rng.integers(0, 10**7, size=k)*2
        d = np.exp(-1j*levels*.0324)
        v = rng.normal(size=k)+1j*rng.normal(size=k)
        v /= np.linalg.norm(v)
        b = rng.normal(size=(k, k))+1j*rng.normal(size=(k, k))
        b = b.conj().T @ b
        b /= np.linalg.eigvalsh(b)[-1]
        states = v*d**np.arange(3*k*k+2)[:, None]
        values = np.sum(states.conj()*(states @ b.T), axis=1)
        # Annihilator with all pairwise frequencies can be applied as
        # first-order differences without reconstructing coefficients.
        residual = values
        for root in (d[:, None]*d.conj()).ravel():
            residual = residual[1:]-root*residual[:-1]
        assert max(abs(residual)) < 1.e-9


def crossing():
    rng = np.random.default_rng(3088)
    t = np.linspace(0., pi, 32768, endpoint=False)
    for _ in range(50):
        q, p = rng.normal(size=(2, 2))
        v = np.cos(t)[:, None]*p-np.sin(t)[:, None]*q
        y = np.cos(t)[:, None]*q+np.sin(t)[:, None]*p
        x, z = (v*v).sum(axis=1), (v*y).sum(axis=1)
        a, b = np.sort(rng.uniform(0., 1., 2))
        target = rng.uniform(min(x), max(x))
        event = (abs(x-target) < a) & (abs(z) > b)
        assert event.mean() <= 2*a/(pi*b)+8/len(t)


def radial_pilot():
    # The projected coherent state in circular occupation basis |k,k>.
    # Subtract a constant in log amplitudes before normalizing.
    angles = np.array([0., .11, .39, 1.3, 2.2])
    harmonic, xi = 5, .9
    theta = xi-harmonic*angles
    targets = 2*np.sin(theta)**2
    assert np.min(np.diff(np.sort(targets))) > .01
    previous = float("inf")
    for r in (4, 8, 16, 32, 64):
        k = np.arange(int(r*r/2+12*r+40))
        logabs = np.r_[0., np.cumsum(np.log(r*r/(2*k[1:])))]
        amp = np.exp(logabs-logabs.max())
        amp /= np.linalg.norm(amp)
        assert amp[-1] < 1.e-30
        assert 2*k @ (amp**2) <= r*r
        states = amp[:, None]*np.exp(2j*k[:, None]*theta)
        lower, raise_ = np.zeros_like(states), np.zeros_like(states)
        lower[:-1] = k[1:, None]*states[1:]
        raise_[1:] = k[1:, None]*states[:-1]
        p2 = (2*k[:, None]+1)*states-lower-raise_
        dilation = (lower-raise_)/1j
        # Test the normalized measured dilation at increasing chi.
        observed = (p2-dilation/(10*r))/(r*r)
        err = np.max(np.linalg.norm(observed-targets*states, axis=0))
        assert err < 2.25/r and err < previous
        previous = err
    print(f"pilot displacement R={r}  max RMS error={previous:.7f}")


if __name__ == "__main__":
    profiles()
    few_levels()
    crossing()
    radial_pilot()
    print("profile geometry, level recurrence, crossing and pilot observables OK")
