"""Independent finite checks in the original k measure. No extra packages."""

import cmath
import math


def integral(f, a, b, steps):
    """Composite Simpson rule, even step count."""
    h = (b - a) / steps
    odd = sum(f(a + i * h) for i in range(1, steps, 2))
    even = sum(f(a + i * h) for i in range(2, steps, 2))
    return h / 3 * (f(a) + f(b) + 4 * odd + 2 * even)


def H(k):
    return -2 * math.expm1(-k / 2)


def phase(z):
    return cmath.exp(-1j * z)


def check_bands(n, steps):
    carriers = [(n + j) / (2 * n) for j in range(n)]
    bands = [(-2 * math.log(r), -2 * math.log(r * (1 - 1 / (2 * n))), r)
             for r in carriers]
    assert all(0 < a < b <= 2 * math.log(4) for a, b, _ in bands)
    assert all(bands[j+1][1] < bands[j][0] for j in range(n-1))

    def expect(f):
        return sum(integral(lambda k: math.exp(-k / 2) * f(k) / r, a, b, steps)
                   for a, b, r in bands)

    tau = 4 * math.pi * n ** 2
    err = max(abs(expect(lambda k: phase(m * tau * H(k))) - int(m == 0))
              for m in (-2, -1, 0, 1, 3))
    tests = [-0.2 * tau, 0, 0.23 * tau, 0.52 * tau, 0.918 * tau, tau]
    rank = max(abs(expect(lambda k: phase(tau * H(k) - s * k))) ** 2 for s in tests)

    def click(s):
        def at(x):
            ks = [-2 * math.log(r * (1 - x / (2 * n))) for r in carriers]
            return abs(sum(phase(tau * H(k) - s * k) for k in ks) / n) ** 2
        return integral(at, 0, 1, steps)

    defect = max(abs(click(s) - 1 / n) for s in tests)
    assert err < 1e-9 and rank < 1 / n + 1e-9 and defect < 1e-9
    print(f"N={n:2}, steps={steps}, max overlap error={err:.2e}, "
          f"max sampled rank probability={rank:.8f}, max fiber error={defect:.2e}")


def check_flat(a, w, scale, steps):
    b = a + w
    t = scale * math.exp(a / 2) / w**2
    s = t * math.exp(-(a+b)/4)
    f = abs(integral(lambda k: phase(t * H(k) - s * k), a, b, steps) / w)**2
    assert 1 - f <= scale**2 / 1280 + 1e-9
    assert f <= 64 * math.exp(w/2) / scale + 1e-9
    print(f"a={a}, w={w}, scaled time={scale}, steps={steps}, midpoint fidelity={f:.10f}")


if __name__ == "__main__":
    for count in (2048, 4096):
        for bands in (2, 4, 8):
            check_bands(bands, count)
        for value in (1, 1000):
            check_flat(0.4, 0.15, value, count)
