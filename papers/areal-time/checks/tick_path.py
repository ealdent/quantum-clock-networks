"""Whole-step price and motion tests for announced discrete readings.

These checks use an inhomogeneous complex path for the lower reduction,
then independently compute costs from the explicit small-speed trial.
All units and the angles here refer to the limiting experiment.
"""
from math import cos, pi, sin, sqrt

import numpy as np

from angular_law import modes, price_matrix
from tick_cubic import fourth_matrix


def folded_blocks():
    rng = np.random.default_rng(531719)
    for n in (1, 2, 7, 19):
        blocks, length, count = 5, 11, 2*n+3
        marks = rng.normal(size=(n*blocks+1, length, 2)) @ np.array([1., 1j])
        marks /= np.linalg.norm(marks, axis=1)[:, None]
        for j in range(1, len(marks)):
            marks[j] *= np.exp(-1j*np.angle(marks[j-1].conj() @ marks[j]))
        left, right = marks[:-1], marks[1:]
        angle = np.arccos((left.conj()*right).sum(axis=1).real)[:, None]
        prices = np.exp(rng.normal(size=length))

        def turn(v):
            cells = v.reshape(blocks, n, length)
            return np.fft.ifft(cells, n=count, axis=1)*sqrt(count/(n*blocks))

        def check(v):
            out = turn(v)
            for scale in (prices, np.ones(length)):
                a = (abs(v)**2 @ scale).mean()
                b = (abs(out)**2 @ scale).sum()
                assert abs(a-b) < 2.e-13

        for t in np.linspace(0, 1, 17):
            value = (np.sin((1-t)*angle)*left+np.sin(t*angle)*right)/np.sin(angle)
            velocity = angle*(np.cos(t*angle)*right-np.cos((1-t)*angle)*left)/np.sin(angle)
            assert np.max(abs(np.linalg.norm(value, axis=1)-1)) < 2.e-15
            assert np.max(abs(np.linalg.norm(velocity, axis=1)-angle[:, 0])) < 3.e-15
            check(value)
            check(velocity)
        alpha = np.arange(count)*2*pi/count
        mismatch = turn(right)-turn(left)*np.exp(-1j*alpha)[None, :, None]
        assert abs(np.linalg.norm(mismatch)**2-2/n) < 2.e-14
    print("Passed inhomogeneous block, derivative, price and endpoint tests")


def discrete_response(variance):
    # Compute the norm of the mean functional in a piecewise linear
    # Dirichlet space by solving its finite stiffness equations.
    for n in (4, 16, 64, 160):
        band = np.diag(-np.ones(n-2), 1)
        laplace = n*(2*np.eye(n-1)+band+band.T)
        rhs = np.ones(n-1)/n
        vector = np.linalg.solve(laplace, rhs)
        assert abs(vector @ rhs-(1.-1./n**2)/12.) < 3.e-14
        slope = sqrt(1+4*variance*rhs @ vector)
        assert abs(slope-sqrt(1+variance/3)) <= variance/n**2


def trial(phi, prob, radius, s, t, wt):
    # Integrate the exact normalized curve. The velocity includes the
    # derivative of the normalization and the phase motion.
    phase = s*phi/radius
    cost0 = radius/2+phi**2/(2*radius)
    centered = cost0-radius
    cost = radius/2+(phi-phase)**2/(2*radius)
    a = 1-s*np.outer(t*(1-t), centered)
    da = -s*np.outer(1-2*t, centered)
    norm = np.sqrt(a**2 @ prob)
    dnorm = (da*a) @ prob/norm
    a /= norm[:, None]
    da = (da-a*dnorm[:, None])/norm[:, None]
    z = np.exp(-1j*np.outer(t, phase))
    f = a*z
    df = (da-1j*a*phase)*z
    assert np.max(abs(abs(f)**2 @ prob-1)) < 3.e-14
    # Both halves of the angular law are present, so the imaginary
    # part of the inner product cancels under reflection.
    assert np.max(abs((f.conj()*df).real @ prob)) < 3.e-14
    speed = sqrt(wt @ (abs(df)**2 @ prob))
    mean = wt @ (abs(f)**2 @ (prob*cost))
    return speed, mean, cost @ prob


def motion():
    x, weights = np.polynomial.legendre.leggauss(150)
    phi = (x+1)*pi/2
    t, w = np.polynomial.legendre.leggauss(32)
    for q in (1, 2, 3, 7, 15):
        val, vectors = np.linalg.eigh(price_matrix(q))
        radius = sqrt(val[0])
        axis = vectors[:, 0]
        prob = weights*abs(modes(q, phi) @ axis)**2/2
        assert abs(prob.sum()-1) < 2.e-13
        prob /= prob.sum()
        fourth = axis @ fourth_matrix(q) @ axis
        variance = (fourth/radius**2-radius**2)/4
        predicted = sqrt(1+variance/3)
        assert abs(variance-prob @ ((phi**2-radius**2)/(2*radius))**2) < 4.e-12
        if q == 1:
            assert abs(predicted-sqrt(1+pi*pi/45)) < 1.e-14
        discrete_response(variance)
        errors = []
        for scale in (.02, .01, .005, .0025, .00125):
            s = scale*radius
            speed, mean, mark = trial(phi, prob, radius, s, (t+1)/2, w/2)
            gain = (radius-mean)/speed
            assert mean < mark and (radius-mark)/speed < 1.
            errors.append(abs(gain-predicted))
        assert max(np.array(errors[1:])/errors[:-1]) < .55
        assert errors[-1] < .002
        # Cancel the leading finite-s term with two successive trials.
        speed2, mean2, _ = trial(phi, prob, radius, 2*s, (t+1)/2, w/2)
        extrapolated = 2*gain-(radius-mean2)/speed2
        assert abs(extrapolated-predicted) < 1.e-5
        print(f"q={q:2}  slope={predicted:.9f}  extrapolated={extrapolated:.9f}")


if __name__ == "__main__":
    folded_blocks()
    motion()
