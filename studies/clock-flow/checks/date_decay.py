"""Independent finite Fourier checks for late blank errors tending to zero."""
import numpy as np
from scipy.linalg import toeplitz


def model(a, d):
    m = len(a)
    q = a**d
    n = 2*5**m  # larger than twice the maximal degree of either product
    shifts = 5**np.arange(m)
    x = np.arange(n)/n
    waves = np.cos(2*np.pi*x[:, None]*shifts)
    one = np.prod(1+2*a*waves, axis=1)
    density = np.prod(1+2*q*waves, axis=1)
    coeff = np.fft.fft(density)/n
    assert np.max(abs(coeff-(np.fft.fft(one)/n)**d)) < 1e-11
    assert abs(coeff[0]-1) < 1e-12
    assert abs(max(abs(coeff[1:]))-max(q)) < 1e-12
    assert abs(min(density)-np.prod(1-2*q)) < 1e-12
    assert abs(np.mean(density**2)-np.prod(1+2*q*q)) < 1e-12
    test = np.prod(1-waves, axis=1)
    assert abs(test.mean()-1) < 1e-12
    assert abs(np.mean(test*density)-np.prod(1-q)) < 1e-12
    # Joint law for the initial date and the selected later dates.
    days = np.r_[0, shifts]
    gram = coeff[days[:, None]-days[None, :]]
    centered = gram[1:, 1:]-np.outer(q, q)
    assert np.linalg.norm(centered-np.diag(1-q*q)) < 1e-11
    W = q@q
    weights = np.r_[1., -q/W]
    err = (weights @ gram @ weights).real
    assert abs(err*W - (1-(q**2)@(q**2)/W)) < 1e-10
    # A sufficient row bound can be much weaker than the spectral floor.
    r = np.prod(1+2*q)-1
    floor = np.prod(1-2*q)
    assert r+floor >= 1-1e-12
    matrix = toeplitz(coeff[:60])
    assert np.linalg.eigvalsh(matrix).min() > floor-1e-10


if __name__ == "__main__":
    for length in (4, 5, 6):
        j = np.arange(length)
        for a in (.32/np.log(j+3), .45/(1+j)**.4, .2/(1+j)**1.5):
            for d in (1, 2, 3):
                model(a, d)
    print("27 finite products, convolution powers, spectral floors, filters and Gram bounds")
