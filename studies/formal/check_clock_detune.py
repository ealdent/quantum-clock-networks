"""Cross-check the quadratic-phase lab against the windowed amplitudes.

The direct calculation evaluates the two independent r-mode input ensembles.
The scalar calculation uses only the separation between filter coefficients.
Actual detuning and an extra static phase are separate controls.
"""
from math import ceil, cos, floor, pi, sin, sqrt

import numpy as np

from check_clock_band import close, formula, weights


def wave(n, x):
    """Squared modulus of the mean of n phases with step 2x."""
    a = x - pi * round(x / pi)
    return 1.0 if a == 0 else (sin(n * a) / (n * sin(a))) ** 2


def separated(d, r, beta):
    p = weights(d, r)
    n = d - 2 * r
    out = np.zeros(2)
    for k in range(2 * r + 1):
        c = sum(p[j] * p[j - k] * cos(2 * beta * k * (2 * j - k - 2 * r))
                for j in range(k, 2 * r + 1))
        mass = c * wave(r, pi * k / d) * wave(n, beta * k)
        out += (1 if k == 0 else 2) * mass * np.array([1, (-1) ** k])
    return out * (n / d) ** 2


def windows(d, r, beta=0., *, eps=0., t=0.):
    """Both true signs, both answers, no postselection. Omit only a global
    phase per window from the nominal t rotation, which cancels exactly."""
    i = np.arange(d)
    shape = i * (d - 1 - i)
    error = eps * shape / shape.max()
    assert error[0] == error[-1] == 0 and max(abs(error)) <= eps + 1e-14
    assert np.all(np.diff(i + error) > 0)
    modes = np.exp(2j * pi / d * np.outer(np.arange(r), i))
    first = modes * np.exp(1j * (error * t + beta * i**2))
    j = np.arange(2 * r + 1)
    positions = np.add.outer(np.arange(d - 2 * r), j)
    left = first[:, positions[:, ::-1]].reshape(-1, len(j))
    p = weights(d, r)
    result = []
    for f in (1, -1):
        second = first * np.exp(1j * f * pi / 2 * (i + error))
        right = second[:, positions].reshape(-1, len(j))
        probs = []
        for report in (f, -f):
            amplitudes = (left * (p * np.exp(-1j * report * pi / 2 * j))) @ right.T
            probs.append((abs(amplitudes)**2).sum() / (d * r)**2)
        result.append(probs)
    result = np.array(result)
    assert result.min() >= 0 and result.sum(axis=1).max() <= 1 + 1e-12
    return result


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for this experiment")
    print("Shared quadratic phase, beta = 0.173, two preparations")
    for d, r in ((4, 1), (8, 2), (12, 3), (48, 3), (64, 7), (100, 10)):
        close(separated(d, r, 0), [formula(d, r), 0])
        for beta in (.001, .031, .173):
            right, wrong = separated(d, r, beta)
            close(windows(d, r, beta), [[right, wrong]] * 2)
        print(f"d={d:3}, r={r:2}, right={right:.9f}, silent={1-right-wrong:.9f}, "
              f"wrong={wrong:.9f}")
    print("Quadratic energy shift with both endpoints fixed, d=48, r=3")
    d, r, horizon = 48, 3, 10
    rate = formula(d, r)
    static = separated(d, r, -.173)
    for eps in (.01, .001, .0001):
        delta = eps * (2 * horizon + pi / 2)
        low = max(0., sqrt(rate)*cos(delta) - sqrt(1-rate)*sin(delta))**2
        high = sin(delta)**2
        for t in np.linspace(-horizon, horizon, 21):
            probs = windows(d, r, eps=eps, t=t)
            assert probs[:, 0].min() >= low - 1e-12
            assert probs[:, 1].max() <= high + 1e-12
        # At this origin the phase from the detuning agrees with the static
        # test up to a linear phase. Only the second port's delay differs.
        late = .173 * ((d-1)**2 // 4) / eps
        later = windows(d, r, eps=eps, t=late)
        assert np.max(abs(later - static)) <= sin(eps * pi/2) + 1e-12
        assert later[:, 1].min() > .16
        print(f"eps={eps:.4f}, |t|<=10: right >= {floor(low*1e8)/1e8:.8f}, "
              f"wrong <= {ceil(high*1e8)/1e8:.8f}; "
              f"t={late:.1f}: wrong = {later[0, 1]:.8f}, {later[1, 1]:.8f}")


if __name__ == "__main__":
    main()
