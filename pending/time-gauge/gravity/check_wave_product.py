"""Deterministic spot checks for WaveProduct.md, with no third-party packages.

Run with python3 check_wave_product.py. The analytical bounds in the note
do not depend on finite tests. All tolerances below are absolute.
"""

import cmath
from math import ceil, cos, exp, expm1, floor, fsum, pi, sin, sqrt


def transfer(lam, B0, t):
    """Return M11+i M12 and M21+i M22, including the shear case."""
    if not lam:
        return 1 - 2j * B0 * expm1(-3 * t) / 3, 1j
    theta = -lam * expm1(-t)
    C = cos(theta) * (1 + 1j / lam) + 1j * sin(theta)
    D = -sin(theta) * (1 + 1j / lam) + 1j * cos(theta)
    return exp(-t) * C - D / lam, exp(t) * D


def integrate(A0, B0, t):
    """Independent fourth-order integration of the canonical system."""
    def rate(v, f, g):
        return 2 * B0 * exp(-3 * v) * g, -2 * A0 * exp(v) * f

    steps = 2048
    dt = t / steps
    f, g = 1, 1j
    for j in range(steps):
        v, h = dt * j, dt / 2
        a, b = rate(v, f, g)
        c, d = rate(v + h, f + h * a, g + h * b)
        e, q = rate(v + h, f + h * c, g + h * d)
        u, w = rate(v + dt, f + dt * e, g + dt * q)
        f += dt * (a + 2 * c + 2 * e + u) / 6
        g += dt * (b + 2 * d + 2 * q + w) / 6
    return f, g


def husimi_moments(f, g):
    """Integrate the coherent overlap directly, without a covariance formula."""
    z = 1 - 1j * g / f
    step = 0.20
    factor = step**2 / (pi * abs(f) * abs(z))
    mass = qq = qp = pp = 0.0
    for j in range(-85, 86):
        Q = step * j
        for k in range(-85, 86):
            P = step * k
            p = factor * exp(-Q**2 + ((Q - 1j * P) ** 2 / z).real)
            mass += p
            qq += p * Q * Q
            qp += p * Q * P
            pp += p * P * P
    return mass, qq, qp, pp


def check(kappa, s, K, rho, t):
    width = exp(s) * sqrt(K / 2) if K else rho
    A0 = kappa * exp(s) * K**2 / (4 * width**2)
    B0 = kappa * exp(-3 * s) * width**2
    lam = kappa * K * exp(-s)
    f, g = transfer(lam, B0, t)
    fr, gr = integrate(A0, B0, t)
    flow = max(abs(f - fr), abs(g - gr), abs((f.conjugate() * g).imag - 1))

    # Differentiate with a local continuous square root to test both phases.
    def relative(v, y):
        fv, gv = transfer(lam, B0, v)
        phase = (A0 * expm1(v) - B0 * expm1(-3 * v) / 3) / 2
        return cmath.exp(0.5j * (gv / fv) * y**2 - 1j * phase) / cmath.sqrt(fv / f)

    A, B, Z = A0 * exp(t), B0 * exp(-3 * t), g / f
    dt = 1e-6
    schrodinger = 0.0
    for y in (0, 0.73, -1.21):
        lhs = 1j * (relative(t + dt, y) - relative(t - dt, y)) / (2 * dt)
        rhs = ((A + B * Z**2) * y**2 - 1j * B * Z + (A + B) / 2) * relative(t, y)
        schrodinger = max(schrodinger, abs(lhs - rhs))

    mass, qq, qp, pp = husimi_moments(f, g)
    noise = max(abs(mass - 1), abs(qq - (1 + abs(f)**2) / 2),
                abs(qp - (f.conjugate() * g).real / 2), abs(pp - (1 + abs(g)**2) / 2))
    if K:
        theta = -lam * expm1(-t)
        v = (1 + exp(2 * t) * (1 - sin(2 * theta) / lam + (sin(theta) / lam)**2)) / 2
        noise = max(noise, abs(pp - v))
    return flow, schrodinger, noise


def check_calibration(alpha, a, n):
    """Check the signed calibration and its derivative on the stated box."""
    eta = min(1 / 16, pi / (256 * (1 + alpha * expm1(a))))
    transverse = range(ceil(n / 16), floor(n / 8) + 1)
    frequencies = [alpha * sqrt(i*i + j*j + k*k)
                   for i in range(ceil(n * eta), floor(2 * n * eta) + 1)
                   for j in transverse for k in transverse]

    def mean(t):
        d = -expm1(-t)
        total = fsum(1 - sin(2*x*d) / x + (sin(x*d) / x)**2 for x in frequencies)
        return (1 + exp(2*t) * total / len(frequencies)) / 2

    def derivative(t):
        d = -expm1(-t)
        total = fsum(1 - exp(-t) * cos(2*x*d) - (2-exp(-t)) * sin(2*x*d) / (2*x)
                     + (sin(x*d) / x)**2 for x in frequencies)
        return exp(2*t) * total / len(frequencies)

    if not mean(-a) < mean(0) == 1 < mean(a):
        raise AssertionError("sign at endpoints")
    if any(derivative(t) <= 0 for i in range(-60, 61) if i
           for t in (i*a/60, i/(100*n))):
        raise AssertionError("sampled monotonicity")
    dt = 1e-6
    return max(abs(derivative(t) - (mean(t + dt) - mean(t - dt)) / (2 * dt))
               for t in (-a, -0.001, 0, 0.001, a))


def main():
    errors = [check(kappa, 0.31, K, 0.84, t)
              for kappa in (-1.7, 1.7) for K in (0, 1, sqrt(29), 13)
              for t in (-0.46, -0.08, 0, 0.13, 0.47)]
    for name, values, tol in zip(("flow and determinant", "Schrodinger phase", "Husimi moments"),
                                 zip(*errors), (1e-9, 1e-7, 1e-9)):
        error = max(values)
        print(f"{name} across {len(errors)} cases, max absolute error {error:.3g}")
        if not error < tol:
            raise AssertionError(name)

    boxes = ((1.2, 0.65, 192), (3.0, 0.25, 256), (0.5, 0.6, 320), (0.75, 1.25, 256))
    error = max(check_calibration(*args) for args in boxes)
    print(f"calibration on {len(boxes)} boxes, max derivative error {error:.3g}")
    if not error < 1e-6:
        raise AssertionError("calibration derivative")


if __name__ == "__main__":
    main()
